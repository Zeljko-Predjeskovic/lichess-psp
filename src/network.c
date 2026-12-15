#include "app.h"
#include "version.h"
#include <ctype.h>
#include <curl/curl.h>
#include <mbedtls/ssl.h>
#include <mbedtls/x509_crt.h>
#include <pspnet.h>
#include <pspnet_apctl.h>
#include <pspnet_inet.h>
#include <pspnet_resolver.h>
#include <psprtc.h>
#include <pspsdk.h>
#include <psputility.h>
#include <psputility_netparam.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>

AppState app;
volatile int running = 1;
char access_token[1024];
int wifi_profile = 1;
int diagnostics;
static SceUID mutex;
static Command queued;
static struct curl_slist *headers;
static unsigned int cooldown, retry_at, pending_at;
static int network_initialized, move_ply, retry_delay = 2;
/* A board action got HTTP 400; the next gameFull decides whether it was applied. */
static int pending_rejected;
static int common_loaded, inet_loaded;
static CURL *stream;
static CURL *request_session;
static CURL *active_request;
static volatile int cancelled;
static int deadline_reached;
static unsigned int request_started_at;
static CURLM *multi;
static int want_stream;
static char game_id[16];
static char stream_line[32768];
static size_t stream_used;
static long stream_http;
static unsigned int game_activity;
static unsigned int game_started;
static uint32_t last_verify_flags;
/* Socket of the last request connection and the result of making its close abortive. */
static int last_socket = -1, last_linger = 1;
static void close_stream(void);
static void stop_search(void);
static int connect_wifi(void);
extern time_t __real_time(time_t *out); /* Diagnostic-only access to the unwrapped libc clock. */

static unsigned int now(void) {
    return (unsigned int)(sceKernelGetSystemTimeWide() / 1000);
}
/* Millisecond deadlines keep working across the 32-bit wrap. */
static int due(unsigned int deadline) {
    return !deadline || (int)(now() - deadline) >= 0;
}
void state_lock(void) {
    sceKernelWaitSema(mutex, 1, NULL);
}
void state_unlock(void) {
    sceKernelSignalSema(mutex, 1);
}
static void message(const char *s) {
    state_lock();
    snprintf(app.message, sizeof(app.message), "%s", s);
    state_unlock();
}
static void network_failed(const char *s) {
    state_lock();
    app.network_failed = 1;
    app.busy = 0;
    app.request_cancelable = 0;
    snprintf(app.message, sizeof(app.message), "%s", s);
    state_unlock();
}
static void request_phase(const char *phase) {
    if (cancelled)
        return;
    state_lock();
    if (app.request_active)
        snprintf(app.request_phase, sizeof(app.request_phase), "%s", phase);
    state_unlock();
}
void cancel_request(void) {
    state_lock();
    if (app.request_cancelable) {
        cancelled = 1;
        snprintf(app.request_phase, sizeof(app.request_phase), "Stopping");
    }
    state_unlock();
}
static void net_log(const char *stage, int code) {
    if (!diagnostics)
        return;
    FILE *file = fopen("net-init.log", "ab");
    if (!file)
        return;
    fprintf(file, "%10u %-24s 0x%08X free=%lu max=%lu\n", now(), stage, (unsigned int)code,
            (unsigned long)sceKernelTotalFreeMemSize(), (unsigned long)sceKernelMaxFreeMemSize());
    fclose(file);
}
static int net_check(const char *stage, int code) {
    net_log(stage, code);
    if (code >= 0)
        return 1;
    char error[96];
    snprintf(error, sizeof(error), "%s: 0x%08X / free %lu KB. See net-init.log", stage,
             (unsigned int)code, (unsigned long)sceKernelTotalFreeMemSize() / 1024);
    message(error);
    return 0;
}
static int initialize_network(void) {
    if (network_initialized)
        return 1;
    if (!common_loaded) {
        int r = sceUtilityLoadModule(PSP_MODULE_NET_COMMON);
        if ((unsigned int)r != (unsigned int)SCE_ERROR_MODULE_ALREADY_LOADED &&
            !net_check("module NET_COMMON", r))
            return 0;
        common_loaded = 1;
    }
    if (!inet_loaded) {
        int r = sceUtilityLoadModule(PSP_MODULE_NET_INET);
        if ((unsigned int)r != (unsigned int)SCE_ERROR_MODULE_ALREADY_LOADED &&
            !net_check("module NET_INET", r))
            return 0;
        inet_loaded = 1;
    }
    if (!net_check("sceNetInit", sceNetInit(256 * 1024, 0x20, 4096, 0x20, 4096)))
        return 0;
    if (!net_check("sceNetInetInit", sceNetInetInit())) {
        sceNetTerm();
        return 0;
    }
    if (!net_check("sceNetResolverInit", sceNetResolverInit())) {
        sceNetInetTerm();
        sceNetTerm();
        return 0;
    }
    if (!net_check("sceNetApctlInit", sceNetApctlInit(8192, 0x42))) {
        sceNetResolverTerm();
        sceNetInetTerm();
        sceNetTerm();
        return 0;
    }
    network_initialized = 1;
    return 1;
}
static int select_wifi_profile(void) {
    int requested = wifi_profile;
    char stage[32];
    snprintf(stage, sizeof(stage), "check Wi-Fi profile %d", requested);
    int result = sceUtilityCheckNetParam(requested);
    net_log(stage, result);
    if (result == 0)
        return 1;
    /* Saved profile IDs can contain holes after users delete connections. */
    for (int id = 1; id <= 100 && running; ++id) {
        if (id == requested)
            continue;
        result = sceUtilityCheckNetParam(id);
        if (result == 0) {
            wifi_profile = id;
            snprintf(stage, sizeof(stage), "using Wi-Fi profile %d", id);
            net_log(stage, 0);
            return 1;
        }
    }
    net_log("no saved Wi-Fi profiles", (int)PSP_NETPARAM_ERROR_BAD_NETCONF);
    message("No saved Wi-Fi profile. Create one in PSP Network Settings first.");
    return 0;
}
int submit(int type, int index, const char *move) {
    int ok = 0;
    state_lock();
    if (!app.network_failed && !app.busy && !app.pending && queued.type == CMD_NONE &&
        app.searching == (type == CMD_CANCEL_SEARCH)) {
        queued.type = type;
        queued.index = index;
        queued.move[0] = 0;
        if (move)
            snprintf(queued.move, sizeof(queued.move), "%s", move);
        app.busy = 1;
        app.request_cancelable = type == CMD_CONNECT || type == CMD_LIST || type == CMD_DIAGNOSTIC;
        ok = 1;
        if (type == CMD_LIST || type == CMD_CONNECT)
            app.listed = 0;
    }
    state_unlock();
    return ok;
}
int submit_game(const GameOptions *options) {
    char form[192];
    if (!game_form(options, form, sizeof(form)))
        return 0;
    int ok = 0;
    state_lock();
    if (!app.network_failed && !app.busy && !app.pending && !app.searching &&
        queued.type == CMD_NONE) {
        memset(&queued, 0, sizeof(queued));
        queued.type = CMD_NEW_GAME;
        queued.options = *options;
        app.busy = 1;
        ok = 1;
    }
    state_unlock();
    return ok;
}

typedef struct {
    char text[32768];
    size_t used;
} Response;
static size_t receive(char *ptr, size_t size, size_t nmemb, void *opaque) {
    Response *r = opaque;
    size_t n = size * nmemb;
    if (n && active_request)
        request_phase("Receiving");
    if (n >= sizeof(r->text) - r->used)
        return 0;
    memcpy(r->text + r->used, ptr, n);
    r->used += n;
    r->text[r->used] = 0;
    return n;
}
static int progress(void *opaque, curl_off_t a, curl_off_t b, curl_off_t c, curl_off_t d) {
    (void)a;
    (void)b;
    (void)c;
    (void)d;
    if (opaque == active_request && active_request) {
        if (cancelled)
            return 1;
        if (now() - request_started_at >= 61000) {
            deadline_reached = 1;
            return 1;
        }
        double connected = 0;
        curl_easy_getinfo((CURL *)opaque, CURLINFO_APPCONNECT_TIME, &connected);
        if (connected > 0) {
            state_lock();
            int awaiting = strcmp(app.request_phase, "Receiving") != 0;
            state_unlock();
            if (awaiting)
                request_phase("Waiting for response");
        }
    }
    return !running;
}
static int debug_text(CURL *curl, curl_infotype type, char *data, size_t size, void *opaque) {
    if (type == CURLINFO_TEXT && curl == active_request) {
        char line[192];
        size_t n = size < sizeof(line) - 1 ? size : sizeof(line) - 1;
        memcpy(line, data, n);
        line[n] = 0;
        if (strstr(line, "Trying "))
            request_phase("TCP connect");
        else if (strstr(line, "Connected to "))
            request_phase("TLS handshake");
        else if (strstr(line, "SSL connected") || strstr(line, "Re-using existing"))
            request_phase("Waiting for response");
    }
    /* Never record headers (Authorization), request bodies, or response bodies. */
    if (type == CURLINFO_TEXT && opaque) {
        fwrite(data, 1, size, (FILE *)opaque);
        fflush((FILE *)opaque);
    }
    return 0;
}
static int verify_trace(void *opaque, mbedtls_x509_crt *cert, int depth, uint32_t *flags) {
    if (opaque && opaque == active_request)
        request_phase("Certificates");
    last_verify_flags |= *flags;
    FILE *log = diagnostics ? fopen("tls-verify.log", "ab") : NULL;
    if (log) {
        char subject[256], issuer[256], reason[768];
        mbedtls_x509_dn_gets(subject, sizeof(subject), &cert->subject);
        mbedtls_x509_dn_gets(issuer, sizeof(issuer), &cert->issuer);
        fprintf(log, "certificate depth=%d flags=0x%08lX\nsubject: %s\nissuer: %s\n", depth,
                (unsigned long)*flags, subject, issuer);
        fprintf(log,
                "valid UTC: %04d-%02d-%02d %02d:%02d:%02d through %04d-%02d-%02d %02d:%02d:%02d\n",
                cert->valid_from.year, cert->valid_from.mon, cert->valid_from.day,
                cert->valid_from.hour, cert->valid_from.min, cert->valid_from.sec,
                cert->valid_to.year, cert->valid_to.mon, cert->valid_to.day, cert->valid_to.hour,
                cert->valid_to.min, cert->valid_to.sec);
        if (*flags && mbedtls_x509_crt_verify_info(reason, sizeof(reason), "  ", *flags) >= 0)
            fputs(reason, log);
        fclose(log);
    }
    /* Observe only. Preserve every verification flag and curl's strict checks. */
    return 0;
}
static CURLcode trace_tls_context(CURL *curl, void *context, void *opaque) {
    (void)opaque;
    if (curl == active_request)
        request_phase("TLS handshake");
    last_verify_flags = 0;
    FILE *log = diagnostics ? fopen("tls-verify.log", "ab") : NULL;
    if (log) {
        ScePspDateTime utc = {0}, local = {0};
        int rtc_status = sceRtcGetCurrentClock(&utc, 0);
        int local_status = sceRtcGetCurrentClockLocalTime(&local);
        time_t value = time(NULL), original = __real_time(NULL);
        struct tm clock;
        fprintf(log, "\nTLS start; PSP RTC status=0x%08X UTC=%04d-%02d-%02d %02d:%02d:%02d\n",
                (unsigned int)rtc_status, utc.year, utc.month, utc.day, utc.hour, utc.minute,
                utc.second);
        fprintf(log, "PSP local status=0x%08X date=%04d-%02d-%02d %02d:%02d:%02d\n",
                (unsigned int)local_status, local.year, local.month, local.day, local.hour,
                local.minute, local.second);
        fprintf(log, "original libc epoch=%lld\n", (long long)original);
        if (gmtime_r(&original, &clock))
            fprintf(log, "original libc UTC=%04d-%02d-%02d %02d:%02d:%02d\n", clock.tm_year + 1900,
                    clock.tm_mon + 1, clock.tm_mday, clock.tm_hour, clock.tm_min, clock.tm_sec);
        fprintf(log, "TLS clock source=PSP RTC; epoch=%lld\n", (long long)value);
        if (gmtime_r(&value, &clock))
            fprintf(log, "TLS UTC=%04d-%02d-%02d %02d:%02d:%02d\n", clock.tm_year + 1900,
                    clock.tm_mon + 1, clock.tm_mday, clock.tm_hour, clock.tm_min, clock.tm_sec);
        fclose(log);
    }
    mbedtls_ssl_conf_verify((mbedtls_ssl_config *)context, verify_trace, curl);
    return CURLE_OK;
}
static void configure_handle(CURL *curl, const char *path) {
    char url[256];
#ifdef PSP_LICHESS_TEST_API_ORIGIN
    snprintf(url, sizeof(url), "%s%s", PSP_LICHESS_TEST_API_ORIGIN, path);
#else
    snprintf(url, sizeof(url), "https://lichess.org%s", path);
#endif
    curl_easy_setopt(curl, CURLOPT_URL, url);
    curl_easy_setopt(curl, CURLOPT_HTTPHEADER, headers);
    curl_easy_setopt(curl, CURLOPT_USERAGENT, APP_USER_AGENT);
    curl_easy_setopt(curl, CURLOPT_CAINFO, "cacert.pem");
    /* PSPDEV's curl has a Unix default CA directory, absent on the PSP. */
    curl_easy_setopt(curl, CURLOPT_CAPATH, NULL);
    curl_easy_setopt(curl, CURLOPT_SSL_VERIFYPEER, 1L);
    curl_easy_setopt(curl, CURLOPT_SSL_VERIFYHOST, 2L);
    curl_easy_setopt(curl, CURLOPT_SSL_CTX_FUNCTION, trace_tls_context);
    curl_easy_setopt(curl, CURLOPT_SSLVERSION, CURL_SSLVERSION_TLSv1_2);
    curl_easy_setopt(curl, CURLOPT_PROTOCOLS, CURLPROTO_HTTPS);
    curl_easy_setopt(curl, CURLOPT_FOLLOWLOCATION, 0L);
    curl_easy_setopt(curl, CURLOPT_HTTP_VERSION, CURL_HTTP_VERSION_1_1);
    curl_easy_setopt(curl, CURLOPT_IPRESOLVE, CURL_IPRESOLVE_V4);
    curl_easy_setopt(curl, CURLOPT_NOSIGNAL, 1L);
    curl_easy_setopt(curl, CURLOPT_CONNECTTIMEOUT, 30L);
    curl_easy_setopt(curl, CURLOPT_NOPROGRESS, 0L);
    curl_easy_setopt(curl, CURLOPT_XFERINFOFUNCTION, progress);
    curl_easy_setopt(curl, CURLOPT_XFERINFODATA, curl);
}
static CURL *base_handle(const char *path) {
    CURL *curl = curl_easy_init();
    if (curl)
        configure_handle(curl, path);
    return curl;
}
static double elapsed(double end, double start) {
    return end > start ? end - start : 0;
}
static void trace_transfer(CURL *curl, const char *operation, CURLcode result,
                           unsigned int started) {
    if (!diagnostics)
        return;
    double dns = 0, tcp = 0, tls = 0, first = 0, total = 0;
    long status = 0, connections = 0, system_error = 0;
    curl_easy_getinfo(curl, CURLINFO_NAMELOOKUP_TIME, &dns);
    curl_easy_getinfo(curl, CURLINFO_CONNECT_TIME, &tcp);
    curl_easy_getinfo(curl, CURLINFO_APPCONNECT_TIME, &tls);
    curl_easy_getinfo(curl, CURLINFO_STARTTRANSFER_TIME, &first);
    curl_easy_getinfo(curl, CURLINFO_TOTAL_TIME, &total);
    curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &status);
    curl_easy_getinfo(curl, CURLINFO_NUM_CONNECTS, &connections);
    curl_easy_getinfo(curl, CURLINFO_OS_ERRNO, &system_error);
    FILE *file = fopen("request-timing.log", "ab");
    if (file) {
        fprintf(file,
                "%u %s curl=%d http=%ld connects=%ld errno=%ld dns=%.3f tcp=%.3f tls=%.3f "
                "wait=%.3f total=%.3f wall=%.3f\n",
                now(), operation, (int)result, status, connections, system_error, dns,
                elapsed(tcp, dns), elapsed(tls, tcp), elapsed(first, tls), total,
                (now() - started) / 1000.0);
        fclose(file);
    }
}
static void timing_note(const char *note) {
    if (!diagnostics)
        return;
    FILE *file = fopen("request-timing.log", "ab");
    if (file) {
        fprintf(file, "%u note %s\n", now(), note);
        fclose(file);
    }
}
/* Close request sockets abortively (linger 0): curl closes a request connection only
 * after its response has been read completely, so nothing is lost. The fd= and linger=
 * values in request-timing.log show the result.
 * curl's fd is a libcglue descriptor, not a sceNetInet socket id: use setsockopt(),
 * which maps it to the real socket. */
static int request_socket(void *opaque, curl_socket_t fd, curlsocktype purpose) {
    (void)opaque;
    if (purpose == CURLSOCKTYPE_IPCXN) {
        struct linger option = {1, 0};
        last_socket = (int)fd;
        last_linger = setsockopt(fd, SOL_SOCKET, SO_LINGER, &option, sizeof(option));
    }
    return CURL_SOCKOPT_OK;
}
/* A connect that never completed: drop every cached connection and rejoin the
 * access point, so the next request (or the stream) starts from a clean stack.
 * Lobby streams share the dead link, so the search ends too. */
static void recover_network(void) {
    timing_note("connect stalled; resetting HTTPS session and Wi-Fi");
    message("Connection stalled. Reconnecting Wi-Fi...");
    if (request_session) {
        curl_easy_cleanup(request_session);
        request_session = NULL;
    }
    close_stream();
    stop_search();
    retry_at = 0;
    int state = 0;
    sceNetApctlDisconnect();
    unsigned int disconnect_at = now();
    while (running && sceNetApctlGetState(&state) >= 0 && state != 0 &&
           now() - disconnect_at < 3000)
        sceKernelDelayThread(50000);
    net_log("recover: Wi-Fi reset", state);
    /* Rejoin now: list, lobby and game requests do not call connect_wifi() themselves. */
    int rejoined = connect_wifi();
    timing_note(rejoined ? "recover: Wi-Fi rejoined" : "recover: Wi-Fi rejoin failed");
    if (rejoined)
        message("Connection stalled; Wi-Fi reconnected. Try again.");
}
static void rate_limited(void) {
    cooldown = now() + 61000;
    state_lock();
    app.cooldown_until = cooldown;
    state_unlock();
    message("Lichess is limiting requests. Please wait.");
}
static void curl_error(CURLcode code) {
    char text[96];
    if (code == CURLE_PEER_FAILED_VERIFICATION) {
        if (last_verify_flags & MBEDTLS_X509_BADCERT_FUTURE)
            strcpy(text, "TLS: certificate not valid yet. Check PSP date/time.");
        else if (last_verify_flags & MBEDTLS_X509_BADCERT_EXPIRED)
            strcpy(text, "TLS: certificate expired. Check PSP date/time.");
        else if (last_verify_flags & MBEDTLS_X509_BADCERT_CN_MISMATCH)
            strcpy(text, "TLS: certificate hostname mismatch. See tls-verify.log");
        else if (last_verify_flags & MBEDTLS_X509_BADCERT_NOT_TRUSTED)
            strcpy(text, "TLS: issuer not trusted. See tls-verify.log");
        else
            snprintf(text, sizeof(text), "TLS verification 0x%08lX. See tls-verify.log",
                     (unsigned long)last_verify_flags);
    } else if (code == CURLE_SSL_CACERT_BADFILE)
        strcpy(text, "Missing/invalid cacert.pem");
    else
        snprintf(text, sizeof(text), "HTTPS: %.75s", curl_easy_strerror(code));
    message(text);
}
static size_t request_header(char *data, size_t size, size_t count, void *opaque) {
    (void)data;
    if (opaque == active_request)
        request_phase("Receiving");
    return size * count;
}
/* curl can replay a POST on a reused connection if the server applied it and then
 * closed without a response. Game creation and seeks must never be duplicated, so they
 * start on a fresh connection. Board actions reuse the connection: the PSP stops
 * completing new TCP connects after about 45 per session (curl 28, tcp=0, not fixed by
 * linger 0 or a Wi-Fi rejoin), and a replayed board action is harmless: Lichess
 * rejects the copy with HTTP 400, which board_action() reconciles from the game
 * stream. */
static void post_form(CURL *curl, const char *form, int fresh) {
    if (fresh)
        curl_easy_setopt(curl, CURLOPT_FRESH_CONNECT, 1L);
    curl_easy_setopt(curl, CURLOPT_POSTFIELDS, form);
}
static int request(const char *path, const char *post, Response *response) {
    memset(response, 0, sizeof(*response));
    if (cancelled)
        return 0;
    if (!due(cooldown)) {
        message("Rate limit. Please wait.");
        return 0;
    }
    if (!request_session)
        request_session = curl_easy_init();
    CURL *curl = request_session;
    if (!curl) {
        message("Cannot allocate HTTPS session");
        return 0;
    }
    /* Reset options, but retain the verified connection, DNS and TLS session cache. */
    curl_easy_reset(curl);
    configure_handle(curl, path);
    curl_easy_setopt(curl, CURLOPT_MAXCONNECTS, 1L);
    curl_easy_setopt(curl, CURLOPT_TIMEOUT, 60L);
    curl_easy_setopt(curl, CURLOPT_SOCKOPTFUNCTION, request_socket);
    last_socket = -1;
    last_linger = 1;
    char detail[CURL_ERROR_SIZE] = {0};
    curl_easy_setopt(curl, CURLOPT_ERRORBUFFER, detail);
    curl_easy_setopt(curl, CURLOPT_WRITEFUNCTION, receive);
    curl_easy_setopt(curl, CURLOPT_WRITEDATA, response);
    curl_easy_setopt(curl, CURLOPT_HEADERFUNCTION, request_header);
    curl_easy_setopt(curl, CURLOPT_HEADERDATA, curl);
    FILE *log = NULL;
    int network_test = !strcmp(path, "/api/version");
    if (network_test) {
        curl_easy_setopt(curl, CURLOPT_HTTPHEADER, NULL);
        message("Testing HTTPS to lichess.org...");
        log = diagnostics ? fopen("network.log", "wb") : NULL;
        if (log) {
            curl_easy_setopt(curl, CURLOPT_VERBOSE, 1L);
            curl_easy_setopt(curl, CURLOPT_DEBUGFUNCTION, debug_text);
            curl_easy_setopt(curl, CURLOPT_DEBUGDATA, log);
        }
    }
    if (post)
        post_form(curl, post, strncmp(path, "/api/board/game/", 16) != 0);
    unsigned int started = now();
    request_started_at = started;
    deadline_reached = 0;
    active_request = curl;
    state_lock();
    app.request_active = 1;
    app.request_started = started;
    snprintf(app.request_phase, sizeof(app.request_phase), "DNS / connect");
    state_unlock();
    if (diagnostics) {
        FILE *begin = fopen("request-timing.log", "ab");
        if (begin) {
            fprintf(begin, "%u begin %s\n", started, network_test ? "network-test" : "API request");
            fclose(begin);
        }
    }
    CURLcode result = curl_easy_perform(curl);
    active_request = NULL;
    state_lock();
    app.request_active = 0;
    state_unlock();
    long status = 0;
    curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &status);
    trace_transfer(curl, !strncmp(path, "/api/board/game/", 16) ? "board-command" : path, result,
                   started);
    double connected_at = 0;
    long new_connections = 0;
    curl_easy_getinfo(curl, CURLINFO_CONNECT_TIME, &connected_at);
    curl_easy_getinfo(curl, CURLINFO_NUM_CONNECTS, &new_connections);
    int stalled = !cancelled && new_connections > 0 && connected_at <= 0 &&
                  (result == CURLE_OPERATION_TIMEDOUT || result == CURLE_COULDNT_CONNECT);
    if (last_socket >= 0) {
        char note[48];
        snprintf(note, sizeof(note), "socket fd=%d linger=%d", last_socket, last_linger);
        timing_note(note);
    }
    if (result == CURLE_PEER_FAILED_VERIFICATION) {
        FILE *verify_log = diagnostics ? fopen("tls-verify.log", "ab") : NULL;
        if (verify_log) {
            fprintf(verify_log, "curl=%d flags=0x%08lX detail=%s\n", (int)result,
                    (unsigned long)last_verify_flags, detail);
            fclose(verify_log);
        }
    }
    /* Clear callback and stack-buffer pointers before leaving this function.
     * curl_easy_reset preserves reusable connections and the session cache. */
    curl_easy_reset(curl);
    if (log)
        fclose(log);
    if (stalled) {
        recover_network();
        return 0;
    }
    if (status == 429) {
        rate_limited();
        return 0;
    }
    if (result != CURLE_OK) {
        if (cancelled)
            return 0;
        if (deadline_reached) {
            message("HTTPS deadline reached. See request-timing.log");
            return 0;
        }
        if (result == CURLE_SSL_CACERT_BADFILE) {
            FILE *file = fopen("cacert.pem", "rb");
            if (!file)
                message("Cannot open cacert.pem beside EBOOT");
            else {
                fclose(file);
                message(detail[0] ? detail : "Cannot parse CA certificates");
            }
        } else
            curl_error(result);
        return 0;
    }
    if (status < 200 || status >= 300) {
        char error[80] = "", text[96];
        json_error(response->text, error, sizeof(error));
        if (status == 401)
            strcpy(text, "HTTP 401: Check your token in config.ini and restart the app.");
        else if (status == 403)
            strcpy(text, "HTTP 403: Check board:play access and game compatibility.");
        else
            snprintf(text, sizeof(text), "HTTP %ld: %.70s", status,
                     error[0] ? error : "request rejected");
        message(text);
        return -(int)status;
    }
    return 1;
}
static int connect_wifi(void) {
    static int connected_profile;
    message("Connecting to saved Wi-Fi profile...");
    if (cancelled || !initialize_network())
        return 0;
    int state = 0;
    if (!net_check("sceNetApctlGetState", sceNetApctlGetState(&state)))
        return 0;
    if (state == 4 && (!connected_profile || connected_profile == wifi_profile))
        return 1;
    if (!select_wifi_profile())
        return 0;
    char connecting[96];
    snprintf(connecting, sizeof(connecting), "Connecting to saved Wi-Fi profile %d...",
             wifi_profile);
    message(connecting);
    if (state != 0) {
        sceNetApctlDisconnect();
        unsigned int disconnect_at = now();
        while (running && !cancelled && state != 0 && now() - disconnect_at < 3000) {
            sceKernelDelayThread(50000);
            sceNetApctlGetState(&state);
        }
    }
    if (cancelled || !net_check("sceNetApctlConnect", sceNetApctlConnect(wifi_profile)))
        return 0;
    unsigned int started = now();
    while (running && !cancelled && now() - started < 30000) {
        if (sceNetApctlGetState(&state) < 0)
            break;
        if (state == 4) {
            connected_profile = wifi_profile;
            return 1;
        }
        sceKernelDelayThread(100000);
    }
    sceNetApctlDisconnect();
    message("Wi-Fi failed. Check WLAN switch/profile.");
    return 0;
}
static size_t stream_header(char *ptr, size_t size, size_t nmemb, void *opaque) {
    (void)opaque;
    size_t n = size * nmemb;
    if (n > 12 && !strncmp(ptr, "HTTP/", 5)) {
        char *space = memchr(ptr, ' ', n);
        if (space)
            stream_http = strtol(space + 1, NULL, 10);
    }
    return n;
}
static size_t stream_receive(char *ptr, size_t size, size_t nmemb, void *opaque) {
    (void)opaque;
    size_t n = size * nmemb;
    if (n)
        game_activity = now();
    if (stream_http != 200)
        return n;
    for (size_t i = 0; i < n; ++i) {
        if (ptr[i] == '\n') {
            if (stream_used) {
                stream_line[stream_used] = 0;
                state_lock();
                int result = position_event(&app.pos, stream_line, stream_used);
                if (result == PRESENCE_UPDATED) {
                    app.presence_at = now();
                    ++app.revision;
                } else if (result == GAME_UPDATED) {
                    ++app.revision;
                    app.clock_at = now();
                    app.live = 1;
                    char event_type[16];
                    json_string(stream_line, "type", event_type, sizeof(event_type));
                    if (!app.pending || app.pos.ended || !strcmp(event_type, "gameFull") ||
                        (app.pending == CMD_MOVE && app.pos.ply > move_ply) ||
                        (app.pending == CMD_DRAW && app.pos.draw_offer == app.current.color) ||
                        (app.pending == CMD_DECLINE && !app.pos.draw_offer)) {
                        if (pending_rejected && app.pending == CMD_MOVE &&
                            app.pos.ply <= move_ply && !app.pos.ended)
                            snprintf(app.message, sizeof(app.message), "%s",
                                     "Lichess rejected the move.");
                        else
                            app.message[0] = 0;
                        app.pending = 0;
                        pending_rejected = 0;
                    }
                    retry_delay = 2;
                } else if (result < 0) {
                    app.pos.valid = 0;
                    app.live = 0;
                    app.pending = 0;
                    want_stream = 0;
                    snprintf(app.message, sizeof(app.message), "%s",
                             result == -2 ? "Only standard chess is supported"
                                          : "Invalid game state. Refresh games.");
                }
                state_unlock();
            }
            stream_used = 0;
        } else if (ptr[i] != '\r') {
            if (stream_used + 1 >= sizeof(stream_line)) {
                message("Game data too large");
                want_stream = 0;
                state_lock();
                app.pending = 0;
                app.pos.valid = 0;
                state_unlock();
                return 0;
            }
            stream_line[stream_used++] = ptr[i];
        }
    }
    return n;
}
static void close_stream(void) {
    if (stream) {
        curl_multi_remove_handle(multi, stream);
        curl_easy_cleanup(stream);
        stream = NULL;
        state_lock();
        app.live = 0;
        state_unlock();
    }
    stream_used = 0;
}
static void open_stream(void) {
    char path[128];
    snprintf(path, sizeof(path), "/api/board/game/stream/%s", game_id);
    stream = base_handle(path);
    if (!stream) {
        message("Cannot allocate game stream");
        want_stream = 0;
        return;
    }
    stream_used = 0;
    stream_http = 0;
    curl_easy_setopt(stream, CURLOPT_WRITEFUNCTION, stream_receive);
    curl_easy_setopt(stream, CURLOPT_HEADERFUNCTION, stream_header);
    game_activity = now();
    game_started = game_activity;
    if (curl_multi_add_handle(multi, stream) != CURLM_OK) {
        close_stream();
        message("Cannot start game stream");
        want_stream = 0;
        return;
    }
    message("Synchronizing game...");
}
static void choose_game(const Game *g) {
    close_stream();
    snprintf(game_id, sizeof(game_id), "%s", g->id);
    state_lock();
    app.current = *g;
    memset(&app.pos, 0, sizeof(app.pos));
    app.pending = 0;
    strcpy(app.message, "Opening game...");
    ++app.revision;
    state_unlock();
    want_stream = 1;
    retry_at = 0;
    retry_delay = 2;
}
static int list_games(Response *r) {
    if (!connect_wifi())
        return -1;
    message("Checking current games...");
    if (request("/api/account/playing?nb=8", NULL, r) != 1)
        return -1;
    Game games[8];
    int count = parse_games(r->text, games, 8);
    if (count < 0) {
        message("Invalid games response");
        return -1;
    }
    state_lock();
    memcpy(app.games, games, (size_t)count * sizeof(Game));
    app.game_count = count;
    app.listed = 1;
    app.message[0] = 0;
    state_unlock();
    return count;
}
typedef struct {
    long status;
    char line[4096], error[256];
    size_t used, error_used;
    unsigned int activity, started;
} LobbyChannel;

static CURL *events, *seek;
static LobbyChannel event_channel, seek_channel;
static char seek_form[192];
static int seeking, match_ready, seek_finished;
static unsigned int match_deadline;
static Game matched_game;

static void remove_handle(CURL **handle) {
    if (*handle) {
        curl_multi_remove_handle(multi, *handle);
        curl_easy_cleanup(*handle);
        *handle = NULL;
    }
}

static void stop_search(void) {
    remove_handle(&seek);
    remove_handle(&events);
    seeking = 0;
    seek_finished = 0;
}

static size_t lobby_header(char *ptr, size_t size, size_t count, void *opaque) {
    LobbyChannel *channel = opaque;
    size_t n = size * count;
    if (n > 12 && !strncmp(ptr, "HTTP/", 5)) {
        char *space = memchr(ptr, ' ', n);
        if (space)
            channel->status = strtol(space + 1, NULL, 10);
    }
    channel->activity = now();
    return n;
}

static size_t lobby_receive(char *ptr, size_t size, size_t count, void *opaque) {
    LobbyChannel *channel = opaque;
    size_t n = size * count;
    if (n)
        channel->activity = now();
    if (channel->status != 200) {
        size_t room = sizeof(channel->error) - channel->error_used - 1;
        size_t copy = n < room ? n : room;
        memcpy(channel->error + channel->error_used, ptr, copy);
        channel->error_used += copy;
        channel->error[channel->error_used] = 0;
        return n;
    }
    if (channel != &event_channel)
        return n; /* Seek heartbeat has no game data. */
    for (size_t i = 0; i < n; ++i) {
        if (ptr[i] == '\n') {
            channel->line[channel->used] = 0;
            Game game;
            if (channel->used && seeking && parse_game_start(channel->line, &game) == 1) {
                matched_game = game;
                match_ready = 1;
            }
            channel->used = 0;
        } else if (ptr[i] != '\r') {
            if (channel->used + 1 >= sizeof(channel->line))
                return 0;
            channel->line[channel->used++] = ptr[i];
        }
    }
    return n;
}

static CURL *lobby_handle(const char *path, LobbyChannel *channel) {
    memset(channel, 0, sizeof(*channel));
    channel->activity = now();
    channel->started = channel->activity;
    CURL *handle = base_handle(path);
    if (!handle)
        return NULL;
    curl_easy_setopt(handle, CURLOPT_HEADERFUNCTION, lobby_header);
    curl_easy_setopt(handle, CURLOPT_HEADERDATA, channel);
    curl_easy_setopt(handle, CURLOPT_WRITEFUNCTION, lobby_receive);
    curl_easy_setopt(handle, CURLOPT_WRITEDATA, channel);
    return handle;
}

static void lobby_error(long status, CURLcode result, const LobbyChannel *channel) {
    if (status == 429) {
        rate_limited();
        return;
    }
    if (result != CURLE_OK) {
        curl_error(result);
        return;
    }
    char error[72] = "", text[96];
    json_error(channel->error, error, sizeof(error));
    snprintf(text, sizeof(text), "Search HTTP %ld: %.65s", status,
             error[0] ? error : "please try again");
    message(text);
}

static int open_existing(Response *response) {
    int count = list_games(response);
    if (count > 0) {
        Game game;
        state_lock();
        game = app.games[0];
        state_unlock();
        choose_game(&game);
    }
    return count;
}

static void start_new_game(const GameOptions *options, Response *response) {
    char form[192];
    if (!game_form(options, form, sizeof(form))) {
        message("Invalid game options");
        return;
    }
    state_lock();
    int authenticated = app.connected;
    state_unlock();
    if (!authenticated) {
        message("Connect to Lichess first");
        return;
    }
    /* Keep this small client to one current standard game at a time. This also
     * prevents initial event-stream snapshots being mistaken for a new match. */
    int existing = open_existing(response);
    if (existing != 0)
        return;
    close_stream();
    want_stream = 0;
    if (options->opponent == OPPONENT_AI) {
        int result = request("/api/challenge/ai", form, response);
        if (result == 1) {
            Game game;
            char color[12] = "";
            memset(&game, 0, sizeof(game));
            json_string(response->text, "id", game.id, sizeof(game.id));
            json_string(response->text, "player", color, sizeof(color));
            snprintf(game.opponent, sizeof(game.opponent), "Lichess AI %d", options->level);
            game.color = !strcmp(color, "black") ? 'b' : 'w';
            if (strlen(game.id) == 8 && color[0])
                choose_game(&game);
            else if (open_existing(response) == 0)
                message("Game created. Refresh current games.");
        } else if (result == 0 && due(cooldown)) {
            /* Never repeat an uncertain game-creation POST. */
            if (open_existing(response) == 0)
                message("Creation not confirmed. Refresh current games before retrying.");
        }
        return;
    }
    snprintf(seek_form, sizeof(seek_form), "%s", form);
    match_ready = 0;
    seek_finished = 0;
    seeking = 1;
    events = lobby_handle("/api/stream/event", &event_channel);
    if (!events) {
        seeking = 0;
        message("Cannot allocate event stream");
        return;
    }
    if (curl_multi_add_handle(multi, events) != CURLM_OK) {
        stop_search();
        message("Cannot start event stream");
        return;
    }
    message("Connecting to the lobby...");
}

static void maintain_search(Response *response) {
    if (!seeking)
        return;
    if (match_ready) {
        Game game = matched_game;
        stop_search();
        match_ready = 0;
        choose_game(&game);
        return;
    }
    if (!seek && !seek_finished && event_channel.status == 200) {
        /* The event stream must be open before submitting the seek. */
        seek = lobby_handle("/api/board/seek", &seek_channel);
        if (!seek) {
            stop_search();
            message("Cannot allocate seek");
            return;
        }
        post_form(seek, seek_form, 1);
        if (curl_multi_add_handle(multi, seek) != CURLM_OK) {
            stop_search();
            message("Cannot start seek");
            return;
        }
        message("Searching for an opponent...");
    }
    if (seek_finished && due(match_deadline)) {
        stop_search();
        if (open_existing(response) == 0)
            message("Search expired or cancelled. Start a new search.");
        return;
    }
    if ((events && now() - event_channel.activity > 45000) ||
        (seek && now() - seek_channel.activity > 45000)) {
        stop_search();
        message("Lobby connection lost. Refresh current games.");
    }
}

static void log_session(void) {
    if (!diagnostics)
        return;
    FILE *file = fopen("net-init.log", "wb");
    if (file) {
        fputs("PSP Lichess " APP_VERSION " network diagnostics; no credentials\n", file);
        fclose(file);
    }
    file = fopen("tls-verify.log", "wb");
    if (file) {
        fputs("PSP Lichess " APP_VERSION ": RTC and public certificate diagnostics\n", file);
        fclose(file);
    }
    file = fopen("request-timing.log", "wb");
    if (file) {
        fputs("PSP Lichess " APP_VERSION
              " conn-fix-2 transfer timings (seconds); no credentials, bodies or game IDs\n",
              file);
        fclose(file);
    }
    net_log("worker started", 0);
}

static void board_action(const Command *command, Response *response) {
    pending_rejected = 0;
    state_lock();
    int active = app.live && app.pos.valid && !app.pos.ended;
    int draw_offer = app.pos.draw_offer;
    int can_claim = claim_available(&app, now());
    move_ply = app.pos.ply;
    state_unlock();
    if (!active || !game_id[0]) {
        message("Wait for the game to reconnect.");
        return;
    }
    if ((command->type == CMD_CLAIM_WIN || command->type == CMD_CLAIM_DRAW) && !can_claim) {
        message("The claim is no longer available.");
        return;
    }
    if ((command->type == CMD_DRAW || command->type == CMD_DECLINE) &&
        draw_offer != command->index) {
        message("The draw offer changed. Please check the board.");
        return;
    }
    char path[128];
    if (command->type == CMD_MOVE)
        snprintf(path, sizeof(path), "/api/board/game/%s/move/%s", game_id, command->move);
    else {
        const char *action;
        switch (command->type) {
        case CMD_RESIGN:
            action = "resign";
            break;
        case CMD_ABORT:
            action = "abort";
            break;
        case CMD_DRAW:
            action = "draw/yes";
            break;
        case CMD_DECLINE:
            action = "draw/no";
            break;
        case CMD_CLAIM_WIN:
            action = "claim-victory";
            break;
        case CMD_CLAIM_DRAW:
            action = "claim-draw";
            break;
        default:
            return;
        }
        snprintf(path, sizeof(path), "/api/board/game/%s/%s", game_id, action);
    }
    int result = request(path, "", response);
    if (result == -400) {
        /* Usually a replay of an action Lichess already applied on a reused
         * connection. Let the fresh gameFull below confirm or reject it. */
        timing_note("board-command HTTP 400; reconciling from game stream");
        message("Checking the game...");
        pending_rejected = 1;
        result = 0;
    }
    if (result < 0 || !due(cooldown))
        return;
    /* A lost response is ambiguous. Reconcile from a fresh gameFull, never
     * repeat a move, resignation or draw agreement. */
    pending_at = now();
    state_lock();
    app.pending = command->type;
    state_unlock();
    if (result == 0) {
        close_stream();
        retry_at = 0;
    }
}

static int network_thread(SceSize args, void *argp) {
    (void)args;
    (void)argp;
    log_session();
    Response *response = malloc(sizeof(*response));
    if (!response) {
        network_failed("Not enough memory to start networking.");
        return 0;
    }
    if (curl_global_init(CURL_GLOBAL_SSL) != CURLE_OK) {
        network_failed("Cannot initialize TLS");
        free(response);
        return 0;
    }
    char auth[1100];
    snprintf(auth, sizeof(auth), "Authorization: Bearer %s", access_token);
    if (access_token[0])
        headers = curl_slist_append(NULL, auth);
    memset(auth, 0, sizeof(auth));
    headers = curl_slist_append(headers, "Accept: application/json, application/x-ndjson");
    multi = curl_multi_init();
    if (!headers || !multi) {
        network_failed("Cannot initialize HTTPS");
        curl_slist_free_all(headers);
        if (multi)
            curl_multi_cleanup(multi);
        curl_global_cleanup();
        free(response);
        return 0;
    }
    while (running) {
        Command command;
        state_lock();
        command = queued;
        queued.type = CMD_NONE;
        state_unlock();
        if (command.type) {
            if (command.type == CMD_CANCEL_SEARCH) {
                stop_search();
                match_ready = 0;
                /* Pairing can race with cancellation. Recover an already-created game. */
                if (!due(cooldown))
                    message("Search cancelled. Wait for the rate limit.");
                else if (open_existing(response) == 0)
                    message("Search cancelled.");
            } else if (command.type == CMD_CONNECT) {
                stop_search();
                close_stream();
                want_stream = 0;
                state_lock();
                app.connected = 0;
                app.pending = 0;
                app.account[0] = 0;
                state_unlock();
                if (!access_token[0])
                    message("Add your token to config.ini first");
                else if (connect_wifi() && request("/api/account", NULL, response) == 1) {
                    char username[32] = "";
                    json_string(response->text, "username", username, sizeof(username));
                    if (username[0]) {
                        state_lock();
                        app.connected = 1;
                        snprintf(app.account, sizeof(app.account), "%s", username);
                        state_unlock();
                        list_games(response);
                    } else
                        message("Invalid account response");
                }
            } else if (command.type == CMD_DIAGNOSTIC) {
                if (!diagnostics) {
                    diagnostics = 1;
                    log_session();
                }
                if (connect_wifi() && request("/api/version", NULL, response) == 1)
                    message("Wi-Fi + HTTPS OK. Certificate verified.");
            } else if (!due(cooldown)) {
                message("Rate limit. Please wait.");
            } else if (command.type == CMD_LIST) {
                list_games(response);
            } else if (command.type == CMD_OPEN) {
                Game game;
                int valid;
                state_lock();
                valid = command.index >= 0 && command.index < app.game_count;
                game = valid ? app.games[command.index] : app.current;
                state_unlock();
                if (valid)
                    choose_game(&game);
            } else if (command.type == CMD_NEW_GAME) {
                start_new_game(&command.options, response);
            } else
                board_action(&command, response);
            state_lock();
            if (cancelled) {
                app.listed = 0;
                strcpy(app.message, command.type == CMD_DIAGNOSTIC ? "Network test cancelled."
                                                                   : "Request cancelled.");
                cancelled = 0;
            }
            app.request_cancelable = 0;
            app.searching = seeking;
            app.busy = 0;
            state_unlock();
        }
        state_lock();
        int ended = app.pos.ended, pending = app.pending && app.live;
        state_unlock();
        if (!want_stream || ended) {
            close_stream();
            if (ended)
                want_stream = 0;
        }
        if (pending && want_stream && now() - pending_at > 10000 && due(cooldown)) {
            close_stream();
            want_stream = 1;
            retry_at = 0;
            pending_at = now();
        }
        if (want_stream && !stream && due(retry_at) && due(cooldown)) {
            if (connect_wifi())
                open_stream();
            else
                retry_at = now() + 30000;
        }
        if (stream || events || seek) {
            int active;
            if (curl_multi_perform(multi, &active) != CURLM_OK) {
                timing_note("curl_multi_perform failed; closing stream");
                close_stream();
                retry_at = now() + 3000;
                if (seeking)
                    stop_search();
                message("Connection error. Refresh current games.");
            }
            int left;
            CURLMsg *event;
            while ((event = curl_multi_info_read(multi, &left))) {
                if (event->msg != CURLMSG_DONE)
                    continue;
                CURL *handle = event->easy_handle;
                CURLcode result = event->data.result;
                long status = 0;
                curl_easy_getinfo(handle, CURLINFO_RESPONSE_CODE, &status);
                trace_transfer(
                    handle,
                    handle == stream ? "game-stream" : (handle == seek ? "seek" : "event-stream"),
                    result,
                    handle == stream
                        ? game_started
                        : (handle == seek ? seek_channel.started : event_channel.started));
                if (handle == stream) {
                    close_stream();
                    state_lock();
                    ended = app.pos.ended;
                    state_unlock();
                    if (ended)
                        want_stream = 0;
                    else if (status == 429)
                        rate_limited();
                    else if (status == 401 || status == 403 || status == 404) {
                        want_stream = 0;
                        message(status == 404 ? "Game unavailable. Refresh current games."
                                              : "Board API denied. Check token and game type.");
                    } else if (result != CURLE_OK)
                        curl_error(result);
                    else if (want_stream)
                        message("Connection lost. Reconnecting...");
                    retry_at = now() + (unsigned int)retry_delay * 1000;
                    if (retry_delay < 30)
                        retry_delay *= 2;
                } else if (handle == seek) {
                    remove_handle(&seek);
                    if (status == 200 && result == CURLE_OK) {
                        seek_finished = 1;
                        match_deadline = now() + 5000;
                        message("Search completed. Waiting for the game...");
                    } else {
                        lobby_error(status, result, &seek_channel);
                        stop_search();
                    }
                } else if (handle == events) {
                    remove_handle(&events);
                    if (!match_ready) {
                        lobby_error(status, result, &event_channel);
                        stop_search();
                    }
                }
            }
            if (stream && now() - game_activity > 45000) {
                close_stream();
                retry_at = now() + 2000;
                timing_note("game-stream idle 45 s; reconnecting");
                message("Stream timed out. Reconnecting...");
            }
            if (stream || events || seek) {
                int fds;
                curl_multi_wait(multi, NULL, 0, 100, &fds);
            }
        }
        if (!want_stream && game_id[0] && !ended) {
            game_id[0] = 0;
            state_lock();
            app.current.id[0] = 0;
            app.pos.valid = 0;
            app.pending = 0;
            app.live = 0;
            state_unlock();
        }
        maintain_search(response);
        /* Publish the end of a search only after its game or error is ready. */
        state_lock();
        app.searching = seeking;
        state_unlock();
        sceKernelDelayThread(20000);
    }
    stop_search();
    close_stream();
    if (request_session)
        curl_easy_cleanup(request_session);
    curl_multi_cleanup(multi);
    curl_slist_free_all(headers);
    curl_global_cleanup();
    free(response);
    return 0;
}

void network_start(void) {
    mutex = sceKernelCreateSema("lichess_state", 0, 1, 1, NULL);
    if (mutex < 0) {
        sceKernelExitGame();
        return;
    }
    SceUID thread = sceKernelCreateThread("lichess_https", network_thread, 0x18, 256 * 1024,
                                          PSP_THREAD_ATTR_USER, NULL);
    if (thread < 0 || sceKernelStartThread(thread, 0, NULL) < 0)
        network_failed("Cannot start network thread");
}
