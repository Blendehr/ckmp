#define _GNU_SOURCE
#include <ctype.h>
#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <fnmatch.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

typedef struct sd_bus sd_bus;
typedef struct sd_bus_message sd_bus_message;
typedef struct sd_bus_slot sd_bus_slot;

#define CMD_MAX 4096
#define MAX_SCAN_DEPTH 64
#define MAX_PRESET_DEPTH 8
#define PRESET_BUF_SIZE 16384
#define VIS_BANDS 24

#if defined(NO_ARTIST_AWARE_LIST) || defined(no_artist_aware_list) || \
    (defined(ARTIST_AWARE_LIST) && (ARTIST_AWARE_LIST + 0) == 0) || \
    (defined(artist_aware_list) && (artist_aware_list + 0) == 0)
#undef CKMP_ARTIST_AWARE_LIST
#define CKMP_ARTIST_AWARE_LIST 0
#endif
#ifndef CKMP_ARTIST_AWARE_LIST
#define CKMP_ARTIST_AWARE_LIST 1
#endif

typedef struct {
    uint8_t bands[VIS_BANDS];
} VisFrame;

enum { POPUP_NONE, POPUP_HELP, POPUP_CMD };
enum { CMD_STAGE_NORMAL, CMD_STAGE_PRESET_ADD, CMD_STAGE_PRESET_EDIT };

typedef struct {
    char *name;
    char *display;
    char *path;
    char *title;
    char *artist;
    char *album;
    double duration;
    bool duration_known;
} Track;

typedef struct {
    Track *tracks;
    size_t count;
    size_t track_cap;
    size_t selected;
    size_t scroll;

    ssize_t current;
    pid_t decoder_pid;
    pid_t pump_pid;
    pid_t player_pid;
    int volume_fd;
    int vis_fd;
    double position;
    double anchor_time;
    bool paused;
    int volume;
    int volume_accel;
    double volume_key_time;

    size_t *queue;
    size_t queue_len;
    size_t queue_cap;
    size_t queue_pos;
    bool shuffle_mode;
    bool loop_mode;

    int scan_depth;
    char **excluded_dirs;
    size_t excluded_dir_count;
    char **file_patterns;
    size_t file_pattern_count;

    int popup_mode;
    int cmd_stage;
    char cmd_input[CMD_MAX];
    size_t cmd_len;
    char cmd_msg[512];
    bool cmd_is_err;
    char preset_name[64];
    bool cmd_keep_open;
    bool popup_dirty;
    char preset_stack[MAX_PRESET_DEPTH][64];
    bool comp_active;
    char comp_base[CMD_MAX];
    size_t comp_base_len;
    int comp_index;
    char search_info[PATH_MAX];
    double search_info_until;

    int rows;
    int cols;
    int px_w;
    int px_h;
    int left_w;
    int right_col;
    int cover_col;
    int cover_row;
    int cover_cols;
    int cover_rows;

    bool kitty;
    bool have_cover;
    char artist[256];
    char album[256];
    char cover_path[PATH_MAX];
    uint32_t image_id;
    float vis_bars[VIS_BANDS];
    float vis_agc;

    void *mpris_dl;
    sd_bus *mpris_bus;
    sd_bus_slot *mpris_root_slot;
    sd_bus_slot *mpris_player_slot;
    uint64_t mpris_track_seq;
    bool mpris_dirty;
    bool mpris_full_redraw;
} App;

static struct termios g_old_termios;
static int g_old_stdin_flags = -1;
static bool g_termios_saved = false;
static volatile sig_atomic_t g_quit = 0;
static volatile sig_atomic_t g_resize = 1;

static void on_signal(int sig) {
    if (sig == SIGWINCH) g_resize = 1;
    else g_quit = 1;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec / 1000000000.0;
}

static void die(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    exit(1);
}

static bool command_exists(const char *name) {
    const char *path = getenv("PATH");
    if (!path || !*path) return false;

    char *copy = strdup(path);
    if (!copy) return false;
    bool ok = false;

    for (char *save = NULL, *dir = strtok_r(copy, ":", &save);
         dir;
         dir = strtok_r(NULL, ":", &save)) {
        char candidate[PATH_MAX];
        if (*dir == '\0') dir = ".";
        if (snprintf(candidate, sizeof(candidate), "%s/%s", dir, name) >= (int)sizeof(candidate))
            continue;
        if (access(candidate, X_OK) == 0) {
            ok = true;
            break;
        }
    }

    free(copy);
    return ok;
}

static bool audio_ext(const char *name) {
    const char *dot = strrchr(name, '.');
    if (!dot || dot == name) return false;
    ++dot;
    static const char *exts[] = {
        "mp3", "flac", "wav", "wave", "ogg", "oga", "opus",
        "m4a", "aac", "alac", "wma", "ape", "aiff", "aif",
        "ac3", "dts", "mka"
    };
    for (size_t i = 0; i < sizeof(exts)/sizeof(exts[0]); ++i)
        if (strcasecmp(dot, exts[i]) == 0) return true;
    return false;
}


static const char *path_leaf(const char *path) {
    const char *slash = strrchr(path, '/');
    return slash ? slash + 1 : path;
}

#if CKMP_ARTIST_AWARE_LIST
static void copy_trimmed(char *dst, size_t n, const char *src, size_t len) {
    if (!dst || n == 0) return;
    while (len > 0 && isspace((unsigned char)*src)) {
        ++src;
        --len;
    }
    while (len > 0 && isspace((unsigned char)src[len - 1])) --len;
    if (len >= n) len = n - 1;
    memcpy(dst, src, len);
    dst[len] = '\0';
}

static void filename_without_ext(const char *name, char *out, size_t n) {
    if (!out || n == 0) return;
    size_t len = strlen(name);
    const char *dot = strrchr(name, '.');
    if (dot && dot != name) len = (size_t)(dot - name);
    if (len >= n) len = n - 1;
    memcpy(out, name, len);
    out[len] = '\0';
}

/*
 * Return the filename text after a conventional track-number prefix while
 * optionally returning the number itself ("02", "01-03", "1.", ...).
 */
static const char *skip_track_prefix(const char *s, char *label, size_t label_n) {
    if (label && label_n) label[0] = '\0';
    if (!s) return "";

    const char *p = s;
    while (isspace((unsigned char)*p)) ++p;
    const char *start = p;
    if (!isdigit((unsigned char)*p)) return s;

    while (isdigit((unsigned char)*p)) ++p;
    while ((*p == '-' || *p == '_') && isdigit((unsigned char)p[1])) {
        ++p;
        while (isdigit((unsigned char)*p)) ++p;
    }
    if (*p == '.') ++p;

    /* Avoid treating digits glued directly to a title as a track number. */
    if (*p && !isspace((unsigned char)*p) && *p != '-') return s;

    if (label && label_n) copy_trimmed(label, label_n, start, (size_t)(p - start));

    while (isspace((unsigned char)*p)) ++p;
    if (*p == '-' && isspace((unsigned char)p[1])) {
        ++p;
        while (isspace((unsigned char)*p)) ++p;
    }
    return p;
}

static bool prefix_ci_boundary(const char *s, const char *prefix) {
    size_t n = strlen(prefix);
    if (n == 0 || strncasecmp(s, prefix, n) != 0) return false;
    unsigned char c = (unsigned char)s[n];
    return c == '\0' || isspace(c) || c == '-' || c == '/' || c == '_' || c == '&';
}

static bool filename_artist_candidate(const char *name, char *out, size_t n) {
    char base[PATH_MAX];
    char track_label[32];
    filename_without_ext(name, base, sizeof(base));
    const char *core = skip_track_prefix(base, track_label, sizeof(track_label));
    const char *sep = strstr(core, " - ");
    if (!sep || sep == core) return false;

    copy_trimmed(out, n, core, (size_t)(sep - core));
    return out[0] != '\0';
}

static bool infer_artist_from_filenames(App *a, char *out, size_t n) {
    if (a->count == 0) return false;

    const size_t width = 256;
    char *cands = calloc(a->count, width);
    if (!cands) return false;
    size_t cand_count = 0;

    for (size_t i = 0; i < a->count; ++i) {
        char tmp[256];
        if (!filename_artist_candidate(a->tracks[i].name, tmp, sizeof(tmp))) continue;
        snprintf(cands + cand_count * width, width, "%s", tmp);
        ++cand_count;
    }

    if (cand_count == 0) {
        free(cands);
        return false;
    }

    size_t best = 0, best_score = 0;
    for (size_t i = 0; i < cand_count; ++i) {
        const char *candidate = cands + i * width;
        size_t score = 0;
        for (size_t j = 0; j < cand_count; ++j) {
            const char *other = cands + j * width;
            if (prefix_ci_boundary(other, candidate)) ++score;
        }
        if (score > best_score ||
            (score == best_score && strlen(candidate) < strlen(cands + best * width))) {
            best = i;
            best_score = score;
        }
    }

    bool reliable = cand_count == 1 || best_score * 100 >= cand_count * 60;
    if (reliable) {
        strncpy(out, cands + best * width, n - 1);
        out[n - 1] = '\0';
    }
    free(cands);
    return reliable;
}

static bool generic_music_dir(const char *s) {
    static const char *names[] = {
        "music", "musics", "audio", "songs", "downloads",
        "media", "artists", "library"
    };
    for (size_t i = 0; i < sizeof(names)/sizeof(names[0]); ++i)
        if (strcasecmp(s, names[i]) == 0) return true;
    return false;
}

static void infer_artist_and_album(App *a) {
    a->artist[0] = '\0';
    a->album[0] = '\0';

    char cwd[PATH_MAX];
    if (!getcwd(cwd, sizeof(cwd))) return;
    strncpy(a->album, path_leaf(cwd), sizeof(a->album) - 1);
    a->album[sizeof(a->album) - 1] = '\0';

    if (infer_artist_from_filenames(a, a->artist, sizeof(a->artist))) return;

    /*
     * The common layout is Artist/Album/tracks.  If the parent is a generic
     * music-library directory, the current directory itself is the artist.
     */
    char parent[PATH_MAX];
    strncpy(parent, cwd, sizeof(parent) - 1);
    parent[sizeof(parent) - 1] = '\0';
    char *slash = strrchr(parent, '/');
    if (!slash) return;
    if (slash == parent) slash[1] = '\0';
    else *slash = '\0';

    const char *parent_leaf = path_leaf(parent);
    if (generic_music_dir(parent_leaf)) {
        strncpy(a->artist, a->album, sizeof(a->artist) - 1);
    } else {
        strncpy(a->artist, parent_leaf, sizeof(a->artist) - 1);
    }
    a->artist[sizeof(a->artist) - 1] = '\0';
}

static const char *skip_delimiter(const char *s) {
    while (isspace((unsigned char)*s)) ++s;
    if (*s == '-') {
        ++s;
        while (isspace((unsigned char)*s)) ++s;
    }
    return s;
}

static void build_display_names(App *a) {
    char album_short[256];
    strncpy(album_short, a->album, sizeof(album_short) - 1);
    album_short[sizeof(album_short) - 1] = '\0';

    if (a->artist[0] && prefix_ci_boundary(album_short, a->artist)) {
        const char *p = album_short + strlen(a->artist);
        p = skip_delimiter(p);
        if (*p) memmove(album_short, p, strlen(p) + 1);
    }

    for (size_t i = 0; i < a->count; ++i) {
        char base[PATH_MAX], track_label[32], later_label[32];
        filename_without_ext(a->tracks[i].name, base, sizeof(base));
        const char *rest = skip_track_prefix(base, track_label, sizeof(track_label));

        if (a->artist[0] && prefix_ci_boundary(rest, a->artist)) {
            rest += strlen(a->artist);
            rest = skip_delimiter(rest);
        }

        if (album_short[0] && prefix_ci_boundary(rest, album_short)) {
            const char *after = rest + strlen(album_short);
            after = skip_delimiter(after);
            if (*after) rest = after;
        }

        later_label[0] = '\0';
        if (!track_label[0]) {
            const char *after_num = skip_track_prefix(rest, later_label, sizeof(later_label));
            if (later_label[0]) rest = after_num;
        }

        const char *label = track_label[0] ? track_label : later_label;
        char display[PATH_MAX];
        if (label[0] && *rest) snprintf(display, sizeof(display), "%s %s", label, rest);
        else if (*rest) snprintf(display, sizeof(display), "%s", rest);
        else snprintf(display, sizeof(display), "%s", base);

        a->tracks[i].display = strdup(display);
        if (!a->tracks[i].display) die("out of memory");
    }
}

static void rebuild_displays(App *a) {
    for (size_t i = 0; i < a->count; ++i) {
        free(a->tracks[i].display);
        a->tracks[i].display = NULL;
    }
    build_display_names(a);
}
#else
static void infer_artist_and_album(App *a) {
    a->artist[0] = '\0';
    a->album[0] = '\0';
}

static void build_display_names(App *a) {
    (void)a;
}

static void rebuild_displays(App *a) {
    for (size_t i = 0; i < a->count; ++i) {
        free(a->tracks[i].display);
        a->tracks[i].display = NULL;
    }
}
#endif

static int track_cmp(const void *a, const void *b) {
    const Track *ta = a;
    const Track *tb = b;
    return strcasecmp(ta->name, tb->name);
}

static char *trim_ws(char *s) {
    if (!s) return s;
    while (*s && isspace((unsigned char)*s)) ++s;
    size_t len = strlen(s);
    while (len > 0 && isspace((unsigned char)s[len - 1])) --len;
    s[len] = '\0';
    return s;
}

static bool expand_tilde(const char *in, char *out, size_t n) {
    if (!in || !*in || n == 0) return false;
    if (in[0] == '~' && (in[1] == '\0' || in[1] == '/')) {
        const char *home = getenv("HOME");
        if (!home || !*home) return false;
        int w = snprintf(out, n, "%s%s", home, in + 1);
        return w >= 0 && (size_t)w < n;
    }
    int w = snprintf(out, n, "%s", in);
    return w >= 0 && (size_t)w < n;
}

/* Make an absolute path and collapse '.', '..' and duplicate slashes. */
static bool normalize_path(const char *in, char *out, size_t n) {
    if (!in || !*in || n < 2) return false;

    char abs[PATH_MAX * 2];
    if (in[0] == '/') {
        int w = snprintf(abs, sizeof(abs), "%s", in);
        if (w < 0 || (size_t)w >= sizeof(abs)) return false;
    } else {
        char cwd[PATH_MAX];
        if (!getcwd(cwd, sizeof(cwd))) return false;
        int w = snprintf(abs, sizeof(abs), "%s/%s", cwd, in);
        if (w < 0 || (size_t)w >= sizeof(abs)) return false;
    }

    char work[PATH_MAX * 2];
    int w = snprintf(work, sizeof(work), "%s", abs);
    if (w < 0 || (size_t)w >= sizeof(work)) return false;

    size_t len = 1;
    out[0] = '/';
    out[1] = '\0';

    for (char *save = NULL, *tok = strtok_r(work, "/", &save);
         tok; tok = strtok_r(NULL, "/", &save)) {
        if (strcmp(tok, ".") == 0) continue;
        if (strcmp(tok, "..") == 0) {
            if (len > 1) {
                char *slash = strrchr(out, '/');
                if (!slash || slash == out) len = 1;
                else len = (size_t)(slash - out);
                out[len] = '\0';
            }
            continue;
        }

        size_t tl = strlen(tok);
        if (len > 1) {
            if (len + 1 >= n) return false;
            out[len++] = '/';
        }
        if (len + tl + 1 > n) return false;
        memcpy(out + len, tok, tl);
        len += tl;
        out[len] = '\0';
    }

    return true;
}

static bool path_is_under(const char *path, const char *dir) {
    size_t n = strlen(dir);
    if (n == 0) return false;
    if (strncmp(path, dir, n) != 0) return false;
    if (path[n] == '\0') return true;
    if (dir[n - 1] == '/') return true;
    return path[n] == '/';
}

static bool dir_excluded(const App *a, const char *path) {
    for (size_t i = 0; i < a->excluded_dir_count; ++i)
        if (path_is_under(path, a->excluded_dirs[i])) return true;
    return false;
}

static bool file_excluded(const App *a, const char *basename) {
    for (size_t i = 0; i < a->file_pattern_count; ++i)
        if (fnmatch(a->file_patterns[i], basename, 0) == 0) return true;
    return false;
}

static bool track_exists(const App *a, const char *path) {
    for (size_t i = 0; i < a->count; ++i)
        if (strcmp(a->tracks[i].path, path) == 0) return true;
    return false;
}

static void ensure_track_capacity(App *a, size_t need) {
    if (need <= a->track_cap) return;
    size_t cap = a->track_cap ? a->track_cap : 32;
    while (cap < need) cap *= 2;
    Track *nt = realloc(a->tracks, cap * sizeof(*nt));
    if (!nt) die("out of memory");
    a->tracks = nt;
    a->track_cap = cap;
}

static bool join_path(const char *dir, const char *name, char *out, size_t n) {
    if (!dir || !name || n == 0) return false;
    size_t dl = strlen(dir);
    const char *sep = (dl > 0 && dir[dl - 1] == '/') ? "" : "/";
    int w = snprintf(out, n, "%s%s%s", dir, sep, name);
    return w >= 0 && (size_t)w < n;
}

static void add_track_file(App *a, const char *dir, const char *name) {
    if (!audio_ext(name)) return;
    if (file_excluded(a, name)) return;

    char full[PATH_MAX];
    if (!join_path(dir, name, full, sizeof(full))) return;

    char canon[PATH_MAX];
    if (!realpath(full, canon)) return;
    if (dir_excluded(a, canon)) return;
    if (track_exists(a, canon)) return;

    ensure_track_capacity(a, a->count + 1);
    Track *t = &a->tracks[a->count++];
    memset(t, 0, sizeof(*t));
    t->name = strdup(name);
    t->path = strdup(canon);
    if (!t->name || !t->path) die("out of memory");
}

/*
 * Recurse into subdirectories up to max_depth.  Directory symlinks are not
 * followed, which keeps the walk loop-safe.  Unreadable subdirectories are
 * simply skipped; the caller reports an error if the root cannot be opened.
 */
static bool scan_dir_recursive(App *a, const char *dir, int depth, int max_depth) {
    DIR *d = opendir(dir);
    if (!d) return false;

    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0) continue;

        char full[PATH_MAX];
        if (!join_path(dir, de->d_name, full, sizeof(full)))
            continue;

        struct stat lst;
        if (lstat(full, &lst) != 0) continue;

        if (S_ISLNK(lst.st_mode)) {
            if (!audio_ext(de->d_name)) continue;
            struct stat st;
            if (stat(full, &st) == 0 && S_ISREG(st.st_mode))
                add_track_file(a, dir, de->d_name);
            continue;
        }

        if (S_ISDIR(lst.st_mode)) {
            if (dir_excluded(a, full)) continue;
            if (depth < max_depth)
                (void)scan_dir_recursive(a, full, depth + 1, max_depth);
        } else if (S_ISREG(lst.st_mode)) {
            add_track_file(a, dir, de->d_name);
        }
    }

    closedir(d);
    return true;
}

static void scan_tracks(App *a) {
    char cwd[PATH_MAX];
    if (!getcwd(cwd, sizeof(cwd))) die("getcwd: %s", strerror(errno));

    a->scan_depth = 0;
    if (!scan_dir_recursive(a, cwd, 0, a->scan_depth))
        die("cannot open current directory: %s", strerror(errno));

    if (a->count > 1)
        qsort(a->tracks, a->count, sizeof(*a->tracks), track_cmp);
}

static void free_tracks(App *a) {
    for (size_t i = 0; i < a->count; ++i) {
        free(a->tracks[i].name);
        free(a->tracks[i].display);
        free(a->tracks[i].path);
        free(a->tracks[i].title);
        free(a->tracks[i].artist);
        free(a->tracks[i].album);
    }
    free(a->tracks);
    a->tracks = NULL;
    a->count = 0;
    a->track_cap = 0;
    free(a->queue);
    a->queue = NULL;
    a->queue_len = 0;
    a->queue_cap = 0;
    a->queue_pos = 0;

    for (size_t i = 0; i < a->excluded_dir_count; ++i)
        free(a->excluded_dirs[i]);
    free(a->excluded_dirs);
    a->excluded_dirs = NULL;
    a->excluded_dir_count = 0;

    for (size_t i = 0; i < a->file_pattern_count; ++i)
        free(a->file_patterns[i]);
    free(a->file_patterns);
    a->file_patterns = NULL;
    a->file_pattern_count = 0;
}

static void setup_terminal(void) {
    if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO))
        die("ckmp needs an interactive terminal");

    if (tcgetattr(STDIN_FILENO, &g_old_termios) != 0)
        die("tcgetattr: %s", strerror(errno));
    g_termios_saved = true;

    struct termios raw = g_old_termios;
    raw.c_lflag &= (tcflag_t)~(ICANON | ECHO);
    raw.c_iflag &= (tcflag_t)~(IXON | ICRNL);
    raw.c_oflag &= (tcflag_t)~(OPOST);
    raw.c_cc[VMIN] = 0;
    raw.c_cc[VTIME] = 0;
    if (tcsetattr(STDIN_FILENO, TCSAFLUSH, &raw) != 0)
        die("tcsetattr: %s", strerror(errno));

    g_old_stdin_flags = fcntl(STDIN_FILENO, F_GETFL, 0);
    if (g_old_stdin_flags >= 0)
        fcntl(STDIN_FILENO, F_SETFL, g_old_stdin_flags | O_NONBLOCK);

    /* Alternate screen, hide cursor. We intentionally do not enable mouse reporting. */
    fputs("\x1b[?1049h\x1b[?25l\x1b[2J\x1b[H", stdout);
    fflush(stdout);
}

static void restore_terminal(void) {
    fputs("\x1b[0m\x1b[?25h\x1b[?1049l", stdout);
    fflush(stdout);

    if (g_termios_saved)
        tcsetattr(STDIN_FILENO, TCSAFLUSH, &g_old_termios);
    if (g_old_stdin_flags >= 0)
        fcntl(STDIN_FILENO, F_SETFL, g_old_stdin_flags);
}

static void move_to(int row, int col) {
    if (row < 1) row = 1;
    if (col < 1) col = 1;
    printf("\x1b[%d;%dH", row, col);
}

static void spaces(int n) {
    while (n-- > 0) putchar(' ');
}

static void clear_region(int row, int col, int width) {
    if (width <= 0) return;
    move_to(row, col);
    spaces(width);
}

typedef struct {
    uint32_t first;
    uint32_t last;
} URange;

/* Derived from Unicode 16.0.0 UCD (Mn/Me/Cf format/combining + Hangul Jamo V/T). */
static const URange unicode_zero_ranges[] = {
    {0x0300,0x036F}, {0x0483,0x0489}, {0x0591,0x05BD}, {0x05BF,0x05BF}, {0x05C1,0x05C2}, {0x05C4,0x05C5},
    {0x05C7,0x05C7}, {0x0600,0x0605}, {0x0610,0x061A}, {0x061C,0x061C}, {0x064B,0x065F}, {0x0670,0x0670},
    {0x06D6,0x06DD}, {0x06DF,0x06E4}, {0x06E7,0x06E8}, {0x06EA,0x06ED}, {0x070F,0x070F}, {0x0711,0x0711},
    {0x0730,0x074A}, {0x07A6,0x07B0}, {0x07EB,0x07F3}, {0x07FD,0x07FD}, {0x0816,0x0819}, {0x081B,0x0823},
    {0x0825,0x0827}, {0x0829,0x082D}, {0x0859,0x085B}, {0x0890,0x0891}, {0x0897,0x089F}, {0x08CA,0x0902},
    {0x093A,0x093A}, {0x093C,0x093C}, {0x0941,0x0948}, {0x094D,0x094D}, {0x0951,0x0957}, {0x0962,0x0963},
    {0x0981,0x0981}, {0x09BC,0x09BC}, {0x09C1,0x09C4}, {0x09CD,0x09CD}, {0x09E2,0x09E3}, {0x09FE,0x09FE},
    {0x0A01,0x0A02}, {0x0A3C,0x0A3C}, {0x0A41,0x0A42}, {0x0A47,0x0A48}, {0x0A4B,0x0A4D}, {0x0A51,0x0A51},
    {0x0A70,0x0A71}, {0x0A75,0x0A75}, {0x0A81,0x0A82}, {0x0ABC,0x0ABC}, {0x0AC1,0x0AC5}, {0x0AC7,0x0AC8},
    {0x0ACD,0x0ACD}, {0x0AE2,0x0AE3}, {0x0AFA,0x0AFF}, {0x0B01,0x0B01}, {0x0B3C,0x0B3C}, {0x0B3F,0x0B3F},
    {0x0B41,0x0B44}, {0x0B4D,0x0B4D}, {0x0B55,0x0B56}, {0x0B62,0x0B63}, {0x0B82,0x0B82}, {0x0BC0,0x0BC0},
    {0x0BCD,0x0BCD}, {0x0C00,0x0C00}, {0x0C04,0x0C04}, {0x0C3C,0x0C3C}, {0x0C3E,0x0C40}, {0x0C46,0x0C48},
    {0x0C4A,0x0C4D}, {0x0C55,0x0C56}, {0x0C62,0x0C63}, {0x0C81,0x0C81}, {0x0CBC,0x0CBC}, {0x0CBF,0x0CBF},
    {0x0CC6,0x0CC6}, {0x0CCC,0x0CCD}, {0x0CE2,0x0CE3}, {0x0D00,0x0D01}, {0x0D3B,0x0D3C}, {0x0D41,0x0D44},
    {0x0D4D,0x0D4D}, {0x0D62,0x0D63}, {0x0D81,0x0D81}, {0x0DCA,0x0DCA}, {0x0DD2,0x0DD4}, {0x0DD6,0x0DD6},
    {0x0E31,0x0E31}, {0x0E34,0x0E3A}, {0x0E47,0x0E4E}, {0x0EB1,0x0EB1}, {0x0EB4,0x0EBC}, {0x0EC8,0x0ECE},
    {0x0F18,0x0F19}, {0x0F35,0x0F35}, {0x0F37,0x0F37}, {0x0F39,0x0F39}, {0x0F71,0x0F7E}, {0x0F80,0x0F84},
    {0x0F86,0x0F87}, {0x0F8D,0x0F97}, {0x0F99,0x0FBC}, {0x0FC6,0x0FC6}, {0x102D,0x1030}, {0x1032,0x1037},
    {0x1039,0x103A}, {0x103D,0x103E}, {0x1058,0x1059}, {0x105E,0x1060}, {0x1071,0x1074}, {0x1082,0x1082},
    {0x1085,0x1086}, {0x108D,0x108D}, {0x109D,0x109D}, {0x1160,0x11FF}, {0x135D,0x135F}, {0x1712,0x1714},
    {0x1732,0x1733}, {0x1752,0x1753}, {0x1772,0x1773}, {0x17B4,0x17B5}, {0x17B7,0x17BD}, {0x17C6,0x17C6},
    {0x17C9,0x17D3}, {0x17DD,0x17DD}, {0x180B,0x180F}, {0x1885,0x1886}, {0x18A9,0x18A9}, {0x1920,0x1922},
    {0x1927,0x1928}, {0x1932,0x1932}, {0x1939,0x193B}, {0x1A17,0x1A18}, {0x1A1B,0x1A1B}, {0x1A56,0x1A56},
    {0x1A58,0x1A5E}, {0x1A60,0x1A60}, {0x1A62,0x1A62}, {0x1A65,0x1A6C}, {0x1A73,0x1A7C}, {0x1A7F,0x1A7F},
    {0x1AB0,0x1ACE}, {0x1B00,0x1B03}, {0x1B34,0x1B34}, {0x1B36,0x1B3A}, {0x1B3C,0x1B3C}, {0x1B42,0x1B42},
    {0x1B6B,0x1B73}, {0x1B80,0x1B81}, {0x1BA2,0x1BA5}, {0x1BA8,0x1BA9}, {0x1BAB,0x1BAD}, {0x1BE6,0x1BE6},
    {0x1BE8,0x1BE9}, {0x1BED,0x1BED}, {0x1BEF,0x1BF1}, {0x1C2C,0x1C33}, {0x1C36,0x1C37}, {0x1CD0,0x1CD2},
    {0x1CD4,0x1CE0}, {0x1CE2,0x1CE8}, {0x1CED,0x1CED}, {0x1CF4,0x1CF4}, {0x1CF8,0x1CF9}, {0x1DC0,0x1DFF},
    {0x200B,0x200F}, {0x202A,0x202E}, {0x2060,0x2064}, {0x2066,0x206F}, {0x20D0,0x20F0}, {0x2CEF,0x2CF1},
    {0x2D7F,0x2D7F}, {0x2DE0,0x2DFF}, {0x302A,0x302D}, {0x3099,0x309A}, {0xA66F,0xA672}, {0xA674,0xA67D},
    {0xA69E,0xA69F}, {0xA6F0,0xA6F1}, {0xA802,0xA802}, {0xA806,0xA806}, {0xA80B,0xA80B}, {0xA825,0xA826},
    {0xA82C,0xA82C}, {0xA8C4,0xA8C5}, {0xA8E0,0xA8F1}, {0xA8FF,0xA8FF}, {0xA926,0xA92D}, {0xA947,0xA951},
    {0xA980,0xA982}, {0xA9B3,0xA9B3}, {0xA9B6,0xA9B9}, {0xA9BC,0xA9BD}, {0xA9E5,0xA9E5}, {0xAA29,0xAA2E},
    {0xAA31,0xAA32}, {0xAA35,0xAA36}, {0xAA43,0xAA43}, {0xAA4C,0xAA4C}, {0xAA7C,0xAA7C}, {0xAAB0,0xAAB0},
    {0xAAB2,0xAAB4}, {0xAAB7,0xAAB8}, {0xAABE,0xAABF}, {0xAAC1,0xAAC1}, {0xAAEC,0xAAED}, {0xAAF6,0xAAF6},
    {0xABE5,0xABE5}, {0xABE8,0xABE8}, {0xABED,0xABED}, {0xD7B0,0xD7FF}, {0xFB1E,0xFB1E}, {0xFE00,0xFE0F},
    {0xFE20,0xFE2F}, {0xFEFF,0xFEFF}, {0xFFF9,0xFFFB}, {0x101FD,0x101FD}, {0x102E0,0x102E0}, {0x10376,0x1037A},
    {0x10A01,0x10A03}, {0x10A05,0x10A06}, {0x10A0C,0x10A0F}, {0x10A38,0x10A3A}, {0x10A3F,0x10A3F}, {0x10AE5,0x10AE6},
    {0x10D24,0x10D27}, {0x10D69,0x10D6D}, {0x10EAB,0x10EAC}, {0x10EFC,0x10EFF}, {0x10F46,0x10F50}, {0x10F82,0x10F85},
    {0x11001,0x11001}, {0x11038,0x11046}, {0x11070,0x11070}, {0x11073,0x11074}, {0x1107F,0x11081}, {0x110B3,0x110B6},
    {0x110B9,0x110BA}, {0x110BD,0x110BD}, {0x110C2,0x110C2}, {0x110CD,0x110CD}, {0x11100,0x11102}, {0x11127,0x1112B},
    {0x1112D,0x11134}, {0x11173,0x11173}, {0x11180,0x11181}, {0x111B6,0x111BE}, {0x111C9,0x111CC}, {0x111CF,0x111CF},
    {0x1122F,0x11231}, {0x11234,0x11234}, {0x11236,0x11237}, {0x1123E,0x1123E}, {0x11241,0x11241}, {0x112DF,0x112DF},
    {0x112E3,0x112EA}, {0x11300,0x11301}, {0x1133B,0x1133C}, {0x11340,0x11340}, {0x11366,0x1136C}, {0x11370,0x11374},
    {0x113BB,0x113C0}, {0x113CE,0x113CE}, {0x113D0,0x113D0}, {0x113D2,0x113D2}, {0x113E1,0x113E2}, {0x11438,0x1143F},
    {0x11442,0x11444}, {0x11446,0x11446}, {0x1145E,0x1145E}, {0x114B3,0x114B8}, {0x114BA,0x114BA}, {0x114BF,0x114C0},
    {0x114C2,0x114C3}, {0x115B2,0x115B5}, {0x115BC,0x115BD}, {0x115BF,0x115C0}, {0x115DC,0x115DD}, {0x11633,0x1163A},
    {0x1163D,0x1163D}, {0x1163F,0x11640}, {0x116AB,0x116AB}, {0x116AD,0x116AD}, {0x116B0,0x116B5}, {0x116B7,0x116B7},
    {0x1171D,0x1171D}, {0x1171F,0x1171F}, {0x11722,0x11725}, {0x11727,0x1172B}, {0x1182F,0x11837}, {0x11839,0x1183A},
    {0x1193B,0x1193C}, {0x1193E,0x1193E}, {0x11943,0x11943}, {0x119D4,0x119D7}, {0x119DA,0x119DB}, {0x119E0,0x119E0},
    {0x11A01,0x11A0A}, {0x11A33,0x11A38}, {0x11A3B,0x11A3E}, {0x11A47,0x11A47}, {0x11A51,0x11A56}, {0x11A59,0x11A5B},
    {0x11A8A,0x11A96}, {0x11A98,0x11A99}, {0x11C30,0x11C36}, {0x11C38,0x11C3D}, {0x11C3F,0x11C3F}, {0x11C92,0x11CA7},
    {0x11CAA,0x11CB0}, {0x11CB2,0x11CB3}, {0x11CB5,0x11CB6}, {0x11D31,0x11D36}, {0x11D3A,0x11D3A}, {0x11D3C,0x11D3D},
    {0x11D3F,0x11D45}, {0x11D47,0x11D47}, {0x11D90,0x11D91}, {0x11D95,0x11D95}, {0x11D97,0x11D97}, {0x11EF3,0x11EF4},
    {0x11F00,0x11F01}, {0x11F36,0x11F3A}, {0x11F40,0x11F40}, {0x11F42,0x11F42}, {0x11F5A,0x11F5A}, {0x13430,0x13440},
    {0x13447,0x13455}, {0x1611E,0x16129}, {0x1612D,0x1612F}, {0x16AF0,0x16AF4}, {0x16B30,0x16B36}, {0x16F4F,0x16F4F},
    {0x16F8F,0x16F92}, {0x16FE4,0x16FE4}, {0x1BC9D,0x1BC9E}, {0x1BCA0,0x1BCA3}, {0x1CF00,0x1CF2D}, {0x1CF30,0x1CF46},
    {0x1D167,0x1D169}, {0x1D173,0x1D182}, {0x1D185,0x1D18B}, {0x1D1AA,0x1D1AD}, {0x1D242,0x1D244}, {0x1DA00,0x1DA36},
    {0x1DA3B,0x1DA6C}, {0x1DA75,0x1DA75}, {0x1DA84,0x1DA84}, {0x1DA9B,0x1DA9F}, {0x1DAA1,0x1DAAF}, {0x1E000,0x1E006},
    {0x1E008,0x1E018}, {0x1E01B,0x1E021}, {0x1E023,0x1E024}, {0x1E026,0x1E02A}, {0x1E08F,0x1E08F}, {0x1E130,0x1E136},
    {0x1E2AE,0x1E2AE}, {0x1E2EC,0x1E2EF}, {0x1E4EC,0x1E4EF}, {0x1E5EE,0x1E5EF}, {0x1E8D0,0x1E8D6}, {0x1E944,0x1E94A},
    {0xE0001,0xE0001}, {0xE0020,0xE007F}, {0xE0100,0xE01EF},
};

static const URange unicode_wide_ranges[] = {
    {0x1100,0x115F}, {0x231A,0x231B}, {0x2329,0x232A}, {0x23E9,0x23EC}, {0x23F0,0x23F0}, {0x23F3,0x23F3},
    {0x25FD,0x25FE}, {0x2614,0x2615}, {0x2630,0x2637}, {0x2648,0x2653}, {0x267F,0x267F}, {0x268A,0x268F},
    {0x2693,0x2693}, {0x26A1,0x26A1}, {0x26AA,0x26AB}, {0x26BD,0x26BE}, {0x26C4,0x26C5}, {0x26CE,0x26CE},
    {0x26D4,0x26D4}, {0x26EA,0x26EA}, {0x26F2,0x26F3}, {0x26F5,0x26F5}, {0x26FA,0x26FA}, {0x26FD,0x26FD},
    {0x2705,0x2705}, {0x270A,0x270B}, {0x2728,0x2728}, {0x274C,0x274C}, {0x274E,0x274E}, {0x2753,0x2755},
    {0x2757,0x2757}, {0x2795,0x2797}, {0x27B0,0x27B0}, {0x27BF,0x27BF}, {0x2B1B,0x2B1C}, {0x2B50,0x2B50},
    {0x2B55,0x2B55}, {0x2E80,0x2E99}, {0x2E9B,0x2EF3}, {0x2F00,0x2FD5}, {0x2FF0,0x3029}, {0x302E,0x303E},
    {0x3041,0x3096}, {0x309B,0x30FF}, {0x3105,0x312F}, {0x3131,0x318E}, {0x3190,0x31E5}, {0x31EF,0x321E},
    {0x3220,0x3247}, {0x3250,0xA48C}, {0xA490,0xA4C6}, {0xA960,0xA97C}, {0xAC00,0xD7A3}, {0xF900,0xFAFF},
    {0xFE10,0xFE19}, {0xFE30,0xFE52}, {0xFE54,0xFE66}, {0xFE68,0xFE6B}, {0xFF01,0xFF60}, {0xFFE0,0xFFE6},
    {0x16FE0,0x16FE3}, {0x16FF0,0x16FF1}, {0x17000,0x187F7}, {0x18800,0x18CD5}, {0x18CFF,0x18D08}, {0x1AFF0,0x1AFF3},
    {0x1AFF5,0x1AFFB}, {0x1AFFD,0x1AFFE}, {0x1B000,0x1B122}, {0x1B132,0x1B132}, {0x1B150,0x1B152}, {0x1B155,0x1B155},
    {0x1B164,0x1B167}, {0x1B170,0x1B2FB}, {0x1D300,0x1D356}, {0x1D360,0x1D376}, {0x1F004,0x1F004}, {0x1F0CF,0x1F0CF},
    {0x1F18E,0x1F18E}, {0x1F191,0x1F19A}, {0x1F200,0x1F202}, {0x1F210,0x1F23B}, {0x1F240,0x1F248}, {0x1F250,0x1F251},
    {0x1F260,0x1F265}, {0x1F300,0x1F320}, {0x1F32D,0x1F335}, {0x1F337,0x1F37C}, {0x1F37E,0x1F393}, {0x1F3A0,0x1F3CA},
    {0x1F3CF,0x1F3D3}, {0x1F3E0,0x1F3F0}, {0x1F3F4,0x1F3F4}, {0x1F3F8,0x1F43E}, {0x1F440,0x1F440}, {0x1F442,0x1F4FC},
    {0x1F4FF,0x1F53D}, {0x1F54B,0x1F54E}, {0x1F550,0x1F567}, {0x1F57A,0x1F57A}, {0x1F595,0x1F596}, {0x1F5A4,0x1F5A4},
    {0x1F5FB,0x1F64F}, {0x1F680,0x1F6C5}, {0x1F6CC,0x1F6CC}, {0x1F6D0,0x1F6D2}, {0x1F6D5,0x1F6D7}, {0x1F6DC,0x1F6DF},
    {0x1F6EB,0x1F6EC}, {0x1F6F4,0x1F6FC}, {0x1F7E0,0x1F7EB}, {0x1F7F0,0x1F7F0}, {0x1F90C,0x1F93A}, {0x1F93C,0x1F945},
    {0x1F947,0x1F9FF}, {0x1FA70,0x1FA7C}, {0x1FA80,0x1FA89}, {0x1FA8F,0x1FAC6}, {0x1FACE,0x1FADC}, {0x1FADF,0x1FAE9},
    {0x1FAF0,0x1FAF8}, {0x20000,0x2FFFD}, {0x30000,0x3FFFD},
};

static bool in_uranges(uint32_t cp, const URange *tbl, size_t n) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (cp < tbl[mid].first) hi = mid;
        else if (cp > tbl[mid].last) lo = mid + 1;
        else return true;
    }
    return false;
}

static size_t utf8_decode(const char *s, uint32_t *cp) {
    const unsigned char *u = (const unsigned char *)s;
    unsigned char c = u[0];
    if (c == 0) { *cp = 0; return 0; }
    if (c < 0x80) { *cp = c; return 1; }
    if ((c & 0xE0) == 0xC0) {
        if ((u[1] & 0xC0) != 0x80) { *cp = 0xFFFD; return 1; }
        uint32_t v = ((uint32_t)(c & 0x1F) << 6) | (u[1] & 0x3F);
        if (v < 0x80) { *cp = 0xFFFD; return 1; }
        *cp = v;
        return 2;
    }
    if ((c & 0xF0) == 0xE0) {
        if ((u[1] & 0xC0) != 0x80 || (u[2] & 0xC0) != 0x80) { *cp = 0xFFFD; return 1; }
        uint32_t v = ((uint32_t)(c & 0x0F) << 12) | ((uint32_t)(u[1] & 0x3F) << 6) | (u[2] & 0x3F);
        if (v < 0x800 || (v >= 0xD800 && v <= 0xDFFF)) { *cp = 0xFFFD; return 1; }
        *cp = v;
        return 3;
    }
    if ((c & 0xF8) == 0xF0) {
        if ((u[1] & 0xC0) != 0x80 || (u[2] & 0xC0) != 0x80 || (u[3] & 0xC0) != 0x80) {
            *cp = 0xFFFD; return 1;
        }
        uint32_t v = ((uint32_t)(c & 0x07) << 18) | ((uint32_t)(u[1] & 0x3F) << 12) |
                     ((uint32_t)(u[2] & 0x3F) << 6) | (u[3] & 0x3F);
        if (v < 0x10000 || v > 0x10FFFF) { *cp = 0xFFFD; return 1; }
        *cp = v;
        return 4;
    }
    *cp = 0xFFFD;
    return 1;
}

static bool cp_is_zero(uint32_t cp) {
    return in_uranges(cp, unicode_zero_ranges,
                      sizeof(unicode_zero_ranges) / sizeof(unicode_zero_ranges[0]));
}

static bool cp_is_wide(uint32_t cp) {
    return in_uranges(cp, unicode_wide_ranges,
                      sizeof(unicode_wide_ranges) / sizeof(unicode_wide_ranges[0]));
}

static size_t utf8_cluster_bytes(const char *s, int *out_cells) {
    if (!s || !*s) {
        if (out_cells) *out_cells = 0;
        return 0;
    }
    uint32_t cp0 = 0;
    size_t pos = utf8_decode(s, &cp0);
    if (pos == 0) {
        if (out_cells) *out_cells = 0;
        return 0;
    }
    if (cp0 < 0x20 || (cp0 >= 0x7F && cp0 <= 0x9F)) {
        if (out_cells) *out_cells = 1;
        return pos;
    }

    int w = cp_is_zero(cp0) ? 0 : (cp_is_wide(cp0) ? 2 : 1);

    if (cp0 >= 0x1F1E6 && cp0 <= 0x1F1FF) {
        uint32_t cp1 = 0;
        size_t n1 = utf8_decode(s + pos, &cp1);
        if (n1 > 0 && cp1 >= 0x1F1E6 && cp1 <= 0x1F1FF) {
            pos += n1;
            w = 2;
        }
    }

    bool has_zwj = false;
    for (;;) {
        uint32_t next_cp = 0;
        size_t nn = utf8_decode(s + pos, &next_cp);
        if (nn == 0) break;

        if (next_cp == 0x200D) {
            pos += nn;
            uint32_t rhs = 0;
            size_t rn = utf8_decode(s + pos, &rhs);
            if (rn > 0 && rhs >= 0x20 && !(rhs >= 0x7F && rhs <= 0x9F)) {
                pos += rn;
                has_zwj = true;
                if (w > 0) w = 2;
            }
            continue;
        }

        if (next_cp == 0xFE0F) {
            pos += nn;
            if (cp0 >= 0x203C) w = 2;
            continue;
        }

        if (next_cp == 0xFE0E) {
            pos += nn;
            if (!has_zwj && cp0 >= 0x2000 && cp0 <= 0x2BFF) w = 1;
            continue;
        }

        if (next_cp == 0x20E3) {
            pos += nn;
            w = 2;
            continue;
        }

        if (next_cp >= 0x1F3FB && next_cp <= 0x1F3FF && w > 0) {
            pos += nn;
            w = 2;
            continue;
        }

        if (cp_is_zero(next_cp) && next_cp >= 0x20 && !(next_cp >= 0x7F && next_cp <= 0x9F)) {
            pos += nn;
            continue;
        }

        break;
    }

    if (out_cells) *out_cells = w;
    return pos;
}

static size_t utf8_fit_prefix(const char *s, int max_cells, int *used_cells) {
    if (used_cells) *used_cells = 0;
    if (!s || max_cells <= 0) return 0;
    size_t i = 0;
    int cells = 0;
    while (s[i]) {
        int cw = 0;
        size_t cn = utf8_cluster_bytes(s + i, &cw);
        if (cn == 0) break;
        if (cells + cw > max_cells) break;
        i += cn;
        cells += cw;
    }
    if (used_cells) *used_cells = cells;
    return i;
}

static int text_cells(const char *s) {
    if (!s) return 0;
    int cells = 0;
    for (size_t i = 0; s[i]; ) {
        int cw = 0;
        size_t cn = utf8_cluster_bytes(s + i, &cw);
        if (cn == 0) break;
        i += cn;
        cells += cw;
    }
    return cells;
}

static void write_sanitized(const char *s, size_t n) {
    size_t clean_start = 0;
    for (size_t i = 0; i < n; ) {
        uint32_t cp = 0;
        size_t cn = utf8_decode(s + i, &cp);
        if (cn == 0 || i + cn > n) {
            if (i > clean_start) fwrite(s + clean_start, 1, i - clean_start, stdout);
            putchar('?');
            ++i;
            clean_start = i;
            continue;
        }
        if (cp < 0x20 || (cp >= 0x7F && cp <= 0x9F) ||
            (cn == 1 && (unsigned char)s[i] >= 0x80)) {
            if (i > clean_start) fwrite(s + clean_start, 1, i - clean_start, stdout);
            putchar((cp < 0x20 || (cp >= 0x7F && cp <= 0x9F)) ? ' ' : '?');
            i += cn;
            clean_start = i;
            continue;
        }
        i += cn;
    }
    if (n > clean_start) fwrite(s + clean_start, 1, n - clean_start, stdout);
}

static void print_fitted(const char *s, int width) {
    if (!s || width <= 0) return;
    int cells = text_cells(s);
    if (cells <= width) {
        write_sanitized(s, strlen(s));
        spaces(width - cells);
        return;
    }
    if (width <= 1) {
        fputs("…", stdout);
        return;
    }
    int used = 0;
    size_t n = utf8_fit_prefix(s, width - 1, &used);
    write_sanitized(s, n);
    fputs("…", stdout);
    if (used + 1 < width) spaces(width - (used + 1));
}

static size_t utf8_tail_offset(const char *s, size_t len, int max_cells) {
    if (!s || len == 0 || max_cells <= 0) return len;
    int total = 0;
    for (size_t i = 0; i < len; ) {
        int cw = 0;
        size_t cn = utf8_cluster_bytes(s + i, &cw);
        if (cn == 0 || i + cn > len) break;
        i += cn;
        total += cw;
    }
    if (total <= max_cells) return 0;

    int dropped = 0;
    for (size_t i = 0; i < len; ) {
        if (total - dropped <= max_cells) return i;
        int cw = 0;
        size_t cn = utf8_cluster_bytes(s + i, &cw);
        if (cn == 0 || i + cn > len) break;
        i += cn;
        dropped += cw;
    }
    return len;
}

static void utf8_pop_char(char *s, size_t *len) {
    if (!s || !len || *len == 0) return;
    size_t i = *len;
    while (i > 0 && ((unsigned char)s[i - 1] & 0xC0u) == 0x80u)
        --i;
    if (i > 0) --i;
    s[i] = '\0';
    *len = i;
}

static void draw_centered(int row, int col, int width, const char *text) {
    if (width <= 0 || !text) return;
    int cells = text_cells(text);
    if (cells > width) {
        move_to(row, col);
        print_fitted(text, width);
        return;
    }
    int pad = (width - cells) / 2;
    move_to(row, col + pad);
    write_sanitized(text, strlen(text));
}

static int run_quiet_wait(char *const argv[]) {
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        int devnull = open("/dev/null", O_RDWR);
        if (devnull >= 0) {
            dup2(devnull, STDIN_FILENO);
            dup2(devnull, STDOUT_FILENO);
            dup2(devnull, STDERR_FILENO);
            if (devnull > STDERR_FILENO) close(devnull);
        }
        execvp(argv[0], argv);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

static void probe_track_info(Track *t) {
    if (!t || !t->path) return;
    t->duration = 0.0;
    t->duration_known = true;

    int pfd[2];
    if (pipe(pfd) != 0) return;

    pid_t pid = fork();
    if (pid < 0) {
        close(pfd[0]); close(pfd[1]);
        return;
    }

    if (pid == 0) {
        int devnull = open("/dev/null", O_WRONLY);
        dup2(pfd[1], STDOUT_FILENO);
        if (devnull >= 0) dup2(devnull, STDERR_FILENO);
        close(pfd[0]); close(pfd[1]);
        if (devnull > STDERR_FILENO) close(devnull);

        execlp("ffprobe", "ffprobe",
               "-v", "error",
               "-show_entries", "format=duration:format_tags=title,artist,album:stream_tags=title,artist,album",
               "-of", "default=noprint_wrappers=1",
               t->path, (char *)NULL);
        _exit(127);
    }

    close(pfd[1]);
    char buf[2048];
    ssize_t total = 0;
    while (total < (ssize_t)sizeof(buf) - 1) {
        ssize_t n = read(pfd[0], buf + total, sizeof(buf) - 1 - (size_t)total);
        if (n <= 0) break;
        total += n;
    }
    close(pfd[0]);
    int status;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}

    buf[total > 0 ? total : 0] = '\0';
    char *save = NULL;
    for (char *ln = strtok_r(buf, "\r\n", &save);
         ln; ln = strtok_r(NULL, "\r\n", &save)) {
        if (strncasecmp(ln, "duration=", 9) == 0) {
            char *end = NULL;
            double d = strtod(ln + 9, &end);
            if (end != ln + 9 && d >= 0.0) t->duration = d;
        } else if (strncasecmp(ln, "TAG:title=", 10) == 0) {
            char *val = trim_ws(ln + 10);
            if (*val && !t->title) t->title = strdup(val);
        } else if (strncasecmp(ln, "TAG:artist=", 11) == 0) {
            char *val = trim_ws(ln + 11);
            if (*val && !t->artist) t->artist = strdup(val);
        } else if (strncasecmp(ln, "TAG:album=", 10) == 0) {
            char *val = trim_ws(ln + 10);
            if (*val && !t->album) t->album = strdup(val);
        }
    }
}

static bool extract_cover(App *a, const char *path) {
    if (!a->kitty && !a->mpris_bus) return false;

    if (a->cover_path[0]) {
        unlink(a->cover_path);
        a->cover_path[0] = '\0';
    }

    char templ[] = "/tmp/ckmp-cover-XXXXXX.png";
    int fd = mkstemps(templ, 4);
    if (fd < 0) return false;
    close(fd);

    char *argv[] = {
        "ffmpeg", "-nostdin", "-y", "-v", "error",
        "-i", (char *)path,
        "-map", "0:v:0", "-frames:v", "1", "-an",
        templ, NULL
    };

    int rc = run_quiet_wait(argv);
    struct stat st;
    if (rc != 0 || stat(templ, &st) != 0 || st.st_size <= 0) {
        unlink(templ);
        return false;
    }

    (void)chmod(templ, 0644);
    strncpy(a->cover_path, templ, sizeof(a->cover_path) - 1);
    a->cover_path[sizeof(a->cover_path) - 1] = '\0';
    return true;
}

static char *base64_string(const unsigned char *src, size_t len) {
    static const char tbl[] =
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    size_t out_len = 4 * ((len + 2) / 3);
    char *out = malloc(out_len + 1);
    if (!out) return NULL;

    size_t i = 0, o = 0;
    while (i < len) {
        uint32_t a = src[i++];
        uint32_t b = i < len ? src[i++] : 0;
        uint32_t c = i < len ? src[i++] : 0;
        uint32_t triple = (a << 16) | (b << 8) | c;
        out[o++] = tbl[(triple >> 18) & 63];
        out[o++] = tbl[(triple >> 12) & 63];
        out[o++] = tbl[(triple >> 6) & 63];
        out[o++] = tbl[triple & 63];
    }
    if (len % 3 == 1) {
        out[out_len - 2] = '=';
        out[out_len - 1] = '=';
    } else if (len % 3 == 2) {
        out[out_len - 1] = '=';
    }
    out[out_len] = '\0';
    return out;
}

static void kitty_delete_image(App *a) {
    if (!a->kitty || a->image_id == 0) return;
    /* Capital I in d=I deletes image + placement and frees image data. */
    printf("\x1b_Ga=d,d=I,i=%u,q=2\x1b\\", a->image_id);
    fflush(stdout);
}

static void kitty_draw_cover(App *a) {
    if (!a->kitty || !a->have_cover || !a->cover_path[0]) return;
    if (a->cols < 28 || a->rows < 6) return;
    if (a->cover_cols < 2 || a->cover_rows < 1) return;

    char *encoded = base64_string((const unsigned char *)a->cover_path,
                                  strlen(a->cover_path));
    if (!encoded) return;

    /* Kitty graphics protocol: terminal reads our PNG file and GPU-renders it. */
    move_to(a->cover_row, a->cover_col);
    printf("\x1b_Ga=T,f=100,t=f,i=%u,p=1,c=%d,r=%d,C=1,q=2;%s\x1b\\",
           a->image_id, a->cover_cols, a->cover_rows, encoded);
    fflush(stdout);
    free(encoded);
}

static void update_size(App *a) {
    struct winsize ws;
    memset(&ws, 0, sizeof(ws));
    if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) != 0) {
        a->rows = 24; a->cols = 80; a->px_w = a->px_h = 0;
    } else {
        a->rows = ws.ws_row ? ws.ws_row : 24;
        a->cols = ws.ws_col ? ws.ws_col : 80;
        a->px_w = ws.ws_xpixel;
        a->px_h = ws.ws_ypixel;
    }

    if (a->cols < 40) a->left_w = a->cols / 2;
    else {
        a->left_w = a->cols / 3;
        if (a->left_w < 24) a->left_w = 24;
        if (a->left_w > 44) a->left_w = 44;
        if (a->left_w > a->cols - 18) a->left_w = a->cols / 2;
    }
    if (a->left_w < 8) a->left_w = 8;
    if (a->left_w > a->cols - 6) a->left_w = a->cols / 2;
    if (a->left_w < 4) a->left_w = 4;

    a->right_col = a->left_w + 2;
    if (a->right_col > a->cols) a->right_col = a->cols;
    int rw = a->cols - a->right_col + 1;
    if (rw < 1) rw = 1;

    /*
     * Right pane: title and state on rows 1-2, the cover in the middle,
     * then the visualizer, progress bar, and volume slider at the bottom.
     */
    int max_cover_cols = rw - 2;
    if (max_cover_cols < 1) max_cover_cols = 1;

    int vis_rows = (a->rows >= 16) ? 2 : 1;
    int prog_rows = (a->rows >= 12) ? 1 : 0;
    int bottom_ui_rows = vis_rows + prog_rows + 1;
    int max_cover_rows = a->rows - 2 - bottom_ui_rows;
    if (max_cover_rows < 1) max_cover_rows = 1;

    int cell_w = 1, cell_h = 2;
    if (a->px_w > 0 && a->px_h > 0 && a->cols > 0 && a->rows > 0) {
        cell_w = a->px_w / a->cols;
        cell_h = a->px_h / a->rows;
        if (cell_w < 1) cell_w = 1;
        if (cell_h < 1) cell_h = 1;
    }

    int c = max_cover_cols;
    int r = (c * cell_w + cell_h - 1) / cell_h;
    if (r > max_cover_rows) {
        r = max_cover_rows;
        c = (r * cell_h + cell_w - 1) / cell_w;
        if (c > max_cover_cols) c = max_cover_cols;
    }
    if (c < 1) c = 1;
    if (r < 1) r = 1;

    a->cover_cols = c;
    a->cover_rows = r;
    a->cover_row = 3 + (max_cover_rows - r) / 2;
    if (a->cover_row < 3) a->cover_row = 3;
    a->cover_col = a->right_col + (rw - c) / 2;
    if (a->cover_col < a->right_col) a->cover_col = a->right_col;
    if (a->cover_col > a->cols) a->cover_col = a->cols;
}

static double current_position(App *a) {
    double p = a->position;
    if (a->player_pid > 0 && !a->paused)
        p += now_sec() - a->anchor_time;
    if (a->current >= 0 && (size_t)a->current < a->count) {
        double d = a->tracks[a->current].duration;
        if (d > 0.0 && p > d) p = d;
    }
    if (p < 0.0) p = 0.0;
    return p;
}

static void commit_position(App *a) {
    a->position = current_position(a);
    a->anchor_time = now_sec();
}

static bool playback_alive(const App *a) {
    return a->player_pid > 0;
}

static void signal_pipeline(const App *a, int sig) {
    if (a->decoder_pid > 0) kill(a->decoder_pid, sig);
    if (a->pump_pid > 0) kill(a->pump_pid, sig);
    if (a->player_pid > 0) kill(a->player_pid, sig);
}

static void terminate_child(pid_t *pidp) {
    if (!pidp || *pidp <= 0) return;
    pid_t pid = *pidp;
    kill(pid, SIGCONT);
    kill(pid, SIGTERM);
    for (int i = 0; i < 20; ++i) {
        pid_t r = waitpid(pid, NULL, WNOHANG);
        if (r == pid || (r < 0 && errno == ECHILD)) {
            *pidp = -1;
            return;
        }
        struct timespec ts = {0, 5000000L};
        nanosleep(&ts, NULL);
    }
    kill(pid, SIGKILL);
    while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
    *pidp = -1;
}

static void stop_player(App *a) {
    if (a->volume_fd >= 0) {
        close(a->volume_fd);
        a->volume_fd = -1;
    }
    if (a->vis_fd >= 0) {
        close(a->vis_fd);
        a->vis_fd = -1;
    }
    /* Stop the whole decoder -> gain pump -> ffplay chain. */
    signal_pipeline(a, SIGCONT);
    terminate_child(&a->decoder_pid);
    terminate_child(&a->pump_pid);
    terminate_child(&a->player_pid);
}

static int write_all(int fd, const unsigned char *buf, size_t len) {
    while (len > 0) {
        ssize_t n = write(fd, buf, len);
        if (n > 0) {
            buf += (size_t)n;
            len -= (size_t)n;
            continue;
        }
        if (n < 0 && errno == EINTR) continue;
        return -1;
    }
    return 0;
}

static double vis_cos(double x) {
    const double pi = 3.14159265358979323846;
    while (x > pi) x -= 2.0 * pi;
    while (x < -pi) x += 2.0 * pi;
    double sign = 1.0;
    if (x > pi * 0.5) {
        x = pi - x;
        sign = -1.0;
    } else if (x < -pi * 0.5) {
        x = -pi - x;
        sign = -1.0;
    }
    double x2 = x * x;
    double res = 1.0 - x2 * (0.5 - x2 * (1.0 / 24.0 - x2 * (1.0 / 720.0 - x2 / 40320.0)));
    return sign * res;
}

static float vis_sqrtf(float x) {
    if (x <= 0.0f) return 0.0f;
    float r = 1.0f;
    while (r * r < x * 0.25f) r *= 2.0f;
    while (r * r > x * 4.0f) r *= 0.5f;
    for (int i = 0; i < 6; ++i)
        r = 0.5f * (r + x / r);
    return r;
}

/*
 * Runs in a tiny helper process. ffmpeg decodes to signed 16-bit PCM, this
 * process computes a live 24-band spectrum for the visualizer, applies volume
 * in real time, then ffplay sends it to the audio device.
 */
static void audio_pump(int audio_fd, int out_fd, int control_fd, int vis_fd,
                       int initial_volume) {
    int flags = fcntl(control_fd, F_GETFL, 0);
    if (flags >= 0) fcntl(control_fd, F_SETFL, flags | O_NONBLOCK);
    if (vis_fd >= 0) {
        int vf = fcntl(vis_fd, F_GETFL, 0);
        if (vf >= 0) fcntl(vis_fd, F_SETFL, vf | O_NONBLOCK);
    }

    static const double vis_freqs[VIS_BANDS] = {
        55.0, 70.0, 90.0, 115.0, 145.0, 185.0, 235.0, 300.0,
        380.0, 480.0, 610.0, 775.0, 985.0, 1250.0, 1590.0, 2020.0,
        2570.0, 3270.0, 4160.0, 5290.0, 6730.0, 8560.0, 10890.0, 13850.0
    };
    enum { VIS_WIN = 1024 };
    float hann[VIS_WIN];
    float coeffs[VIS_BANDS];
    const double two_pi = 6.28318530717958647692;
    for (int i = 0; i < VIS_WIN; ++i)
        hann[i] = (float)(0.5 * (1.0 - vis_cos(two_pi * (double)i / (double)(VIS_WIN - 1))));
    for (int b = 0; b < VIS_BANDS; ++b)
        coeffs[b] = (float)(2.0 * vis_cos(two_pi * vis_freqs[b] / 48000.0));

    float mono[VIS_WIN];
    int mono_pos = 0;
    int16_t left_pending = 0;
    bool have_left = false;

    float gain = (float)initial_volume / 100.0f;
    float target = gain;
    float gain_step = 0.0f;
    int ramp_samples = 0;

    /*
     * Keep a small, deliberate amount of PCM queued ahead of ffplay.
     * The old pump fed ~10 ms at a time and then slept for ~10 ms. Any
     * scheduler hiccup therefore starved ffplay and sounded like crackling /
     * stutter.  We now stay about 55 ms ahead and pace against one absolute
     * monotonic timeline, so late wakeups do not accumulate drift.
     *
     * 55 ms is enough cushion for a normal desktop scheduler while still
     * keeping live volume changes feeling immediate.
     */
    enum { CHUNK_BYTES = 4096 };
    const double bytes_per_second = 48000.0 * 2.0 * 2.0;
    const double lead_seconds = 0.055;
    const size_t lead_bytes = (size_t)(bytes_per_second * lead_seconds);
    unsigned char buf[CHUNK_BYTES + 1];
    unsigned char carry = 0;
    bool have_carry = false;
    size_t bytes_sent = 0;
    const double stream_start = now_sec();

    for (;;) {
        /*
         * Pace only after we have built the startup cushion. While waiting,
         * keep listening for volume commands so v/c never has to wait for a
         * sleep to finish.
         */
        if (bytes_sent > lead_bytes) {
            double deadline = stream_start +
                ((double)(bytes_sent - lead_bytes) / bytes_per_second);

            for (;;) {
                double remain = deadline - now_sec();
                if (remain <= 0.0) break;

                int timeout_ms = (int)(remain * 1000.0);
                if (timeout_ms < 1) timeout_ms = 1;
                if (timeout_ms > 50) timeout_ms = 50;

                struct pollfd ctl = { .fd = control_fd, .events = POLLIN };
                int pr;
                do pr = poll(&ctl, 1, timeout_ms); while (pr < 0 && errno == EINTR);
                if (pr < 0) goto done;

                if (pr > 0 && (ctl.revents & (POLLIN | POLLHUP))) {
                    int vols[64];
                    ssize_t n;
                    int latest = -1;
                    while ((n = read(control_fd, vols, sizeof(vols))) > 0) {
                        size_t count = (size_t)n / sizeof(vols[0]);
                        if (count) latest = vols[count - 1];
                    }
                    if (latest >= 0) {
                        if (latest > 100) latest = 100;
                        target = (float)latest / 100.0f;
                        /* ~8 ms across interleaved stereo samples. */
                        ramp_samples = 48 * 2 * 8;
                        gain_step = (target - gain) / (float)ramp_samples;
                    }
                    if (ctl.revents & POLLHUP) goto done;
                }
            }
        }

        /* Check both command and audio input without forcing tiny PCM reads. */
        struct pollfd pfds[2] = {
            { .fd = control_fd, .events = POLLIN },
            { .fd = audio_fd, .events = POLLIN }
        };
        int pr;
        do pr = poll(pfds, 2, -1); while (pr < 0 && errno == EINTR);
        if (pr < 0) break;

        if (pfds[0].revents & (POLLIN | POLLHUP)) {
            int vols[64];
            ssize_t n;
            int latest = -1;
            while ((n = read(control_fd, vols, sizeof(vols))) > 0) {
                size_t count = (size_t)n / sizeof(vols[0]);
                if (count) latest = vols[count - 1];
            }
            if (latest >= 0) {
                if (latest > 100) latest = 100;
                target = (float)latest / 100.0f;
                ramp_samples = 48 * 2 * 8;
                gain_step = (target - gain) / (float)ramp_samples;
            }
            if ((pfds[0].revents & POLLHUP) && !(pfds[1].revents & POLLIN)) break;
        }

        if (pfds[1].revents & (POLLIN | POLLHUP)) {
            size_t off = have_carry ? 1u : 0u;
            if (have_carry) buf[0] = carry;

            ssize_t n = read(audio_fd, buf + off, CHUNK_BYTES - off);
            if (n < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (n == 0) break;

            size_t total = off + (size_t)n;
            have_carry = (total & 1u) != 0;
            if (have_carry) carry = buf[total - 1];
            total &= ~1u;

            for (size_t i = 0; i < total; i += 2) {
                int16_t sample = (int16_t)((uint16_t)buf[i] |
                                           ((uint16_t)buf[i + 1] << 8));
                if (!have_left) {
                    left_pending = sample;
                    have_left = true;
                } else {
                    mono[mono_pos++] = ((float)left_pending + (float)sample) * (0.5f / 32768.0f);
                    have_left = false;
                    if (mono_pos == VIS_WIN) {
                        if (vis_fd >= 0) {
                            float mean = 0.0f;
                            for (int k = 0; k < VIS_WIN; ++k) mean += mono[k];
                            mean /= (float)VIS_WIN;
                            for (int k = 0; k < VIS_WIN; ++k)
                                mono[k] = (mono[k] - mean) * hann[k];

                            VisFrame vf;
                            for (int b = 0; b < VIS_BANDS; ++b) {
                                float c = coeffs[b];
                                float q1 = 0.0f, q2 = 0.0f;
                                for (int k = 0; k < VIS_WIN; ++k) {
                                    float q0 = c * q1 - q2 + mono[k];
                                    q2 = q1;
                                    q1 = q0;
                                }
                                float mag2 = q1 * q1 + q2 * q2 - q1 * q2 * c;
                                float mag = vis_sqrtf(mag2 > 0.0f ? mag2 : 0.0f) / 256.0f;
                                mag *= 1.0f + 0.14f * (float)b;
                                float comp = vis_sqrtf(mag);
                                if (comp > 1.0f) comp = 1.0f;
                                int v = (int)(comp * 255.0f + 0.5f);
                                if (v < 0) v = 0;
                                if (v > 255) v = 255;
                                vf.bands[b] = (uint8_t)v;
                            }
                            (void)write(vis_fd, &vf, sizeof(vf));
                        }
                        mono_pos = 0;
                    }
                }
                if (ramp_samples > 0) {
                    gain += gain_step;
                    --ramp_samples;
                    if (ramp_samples == 0) gain = target;
                }
                int scaled = (int)((float)sample * gain);
                if (scaled > 32767) scaled = 32767;
                if (scaled < -32768) scaled = -32768;
                uint16_t u = (uint16_t)(int16_t)scaled;
                buf[i] = (unsigned char)(u & 0xffu);
                buf[i + 1] = (unsigned char)(u >> 8);
            }

            if (total && write_all(out_fd, buf, total) != 0) break;
            bytes_sent += total;
        }
    }

done:
    close(audio_fd);
    close(out_fd);
    close(control_fd);
    if (vis_fd >= 0) close(vis_fd);
    _exit(0);
}

static bool spawn_audio_pipeline(App *a, const char *path, double seek) {
    int decoded[2] = {-1, -1};
    int played[2] = {-1, -1};
    int control[2] = {-1, -1};
    int vis[2] = {-1, -1};

    if (pipe(decoded) != 0 || pipe(played) != 0 || pipe(control) != 0 || pipe(vis) != 0) {
        if (decoded[0] >= 0) { close(decoded[0]); close(decoded[1]); }
        if (played[0] >= 0) { close(played[0]); close(played[1]); }
        if (control[0] >= 0) { close(control[0]); close(control[1]); }
        if (vis[0] >= 0) { close(vis[0]); close(vis[1]); }
        return false;
    }

#ifdef F_SETPIPE_SZ
    /* Enough kernel-side room for the pump's ~55 ms anti-stutter cushion. */
    (void)fcntl(played[1], F_SETPIPE_SZ, 16384);
#endif

    pid_t decoder = fork();
    if (decoder == 0) {
        int devnull = open("/dev/null", O_RDWR);
        dup2(decoded[1], STDOUT_FILENO);
        if (devnull >= 0) dup2(devnull, STDERR_FILENO);
        close(decoded[0]); close(decoded[1]);
        close(played[0]); close(played[1]);
        close(control[0]); close(control[1]);
        close(vis[0]); close(vis[1]);
        if (devnull > STDERR_FILENO) close(devnull);

        char seekbuf[64];
        snprintf(seekbuf, sizeof(seekbuf), "%.3f", seek);
        execlp("ffmpeg", "ffmpeg",
               "-nostdin", "-v", "error",
               "-ss", seekbuf,
               "-i", path,
               "-vn", "-sn", "-dn",
               "-f", "s16le", "-acodec", "pcm_s16le",
               "-ac", "2", "-ar", "48000",
               "pipe:1", (char *)NULL);
        _exit(127);
    }
    if (decoder < 0) goto fail;

    pid_t player = fork();
    if (player == 0) {
        int devnull = open("/dev/null", O_RDWR);
        dup2(played[0], STDIN_FILENO);
        if (devnull >= 0) {
            dup2(devnull, STDOUT_FILENO);
            dup2(devnull, STDERR_FILENO);
        }
        close(decoded[0]); close(decoded[1]);
        close(played[0]); close(played[1]);
        close(control[0]); close(control[1]);
        close(vis[0]); close(vis[1]);
        if (devnull > STDERR_FILENO) close(devnull);

        execlp("ffplay", "ffplay",
               "-nodisp", "-autoexit", "-loglevel", "quiet",
               "-f", "s16le", "-ar", "48000",
               "-ch_layout", "stereo",
               "-i", "pipe:0", (char *)NULL);
        _exit(127);
    }
    if (player < 0) {
        kill(decoder, SIGTERM);
        waitpid(decoder, NULL, 0);
        goto fail;
    }

    pid_t pump = fork();
    if (pump == 0) {
        close(decoded[1]);
        close(played[0]);
        close(control[1]);
        close(vis[0]);
        audio_pump(decoded[0], played[1], control[0], vis[1], a->volume);
    }
    if (pump < 0) {
        kill(decoder, SIGTERM);
        kill(player, SIGTERM);
        waitpid(decoder, NULL, 0);
        waitpid(player, NULL, 0);
        goto fail;
    }

    close(decoded[0]); close(decoded[1]);
    close(played[0]); close(played[1]);
    close(control[0]);
    close(vis[1]);

    int flags = fcntl(control[1], F_GETFL, 0);
    if (flags >= 0) fcntl(control[1], F_SETFL, flags | O_NONBLOCK);
    int vflags = fcntl(vis[0], F_GETFL, 0);
    if (vflags >= 0) fcntl(vis[0], F_SETFL, vflags | O_NONBLOCK);

    a->decoder_pid = decoder;
    a->pump_pid = pump;
    a->player_pid = player;
    a->volume_fd = control[1];
    a->vis_fd = vis[0];
    return true;

fail:
    close(decoded[0]); close(decoded[1]);
    close(played[0]); close(played[1]);
    close(control[0]); close(control[1]);
    close(vis[0]); close(vis[1]);
    return false;
}

static void send_volume(App *a) {
    if (a->volume_fd < 0) return;
    int v = a->volume;
    ssize_t n;
    do n = write(a->volume_fd, &v, sizeof(v)); while (n < 0 && errno == EINTR);
    if (n < 0 && errno != EAGAIN && errno != EWOULDBLOCK) {
        close(a->volume_fd);
        a->volume_fd = -1;
    }
}

static void restart_player(App *a) {
    if (a->current < 0 || (size_t)a->current >= a->count) return;
    bool was_paused = a->paused;
    double p = current_position(a);
    stop_player(a);

    Track *t = &a->tracks[a->current];
    if (t->duration > 0.0 && p >= t->duration) p = 0.0;

    a->position = p;
    a->anchor_time = now_sec();
    if (!spawn_audio_pipeline(a, t->path, p)) return;
    if (was_paused) signal_pipeline(a, SIGSTOP);
}

static void mpris_notify_track(App *a);
static void mpris_notify_status(App *a);
static void mpris_notify_volume(App *a);
static void mpris_notify_modes(App *a);
static void mpris_notify_caps(App *a);
static void mpris_emit_seeked(App *a, double pos_sec);

static void load_track(App *a, size_t idx) {
    if (idx >= a->count) return;

    stop_player(a);
    kitty_delete_image(a);
    if (a->cover_path[0]) {
        unlink(a->cover_path);
        a->cover_path[0] = '\0';
    }

    a->current = (ssize_t)idx;
    a->mpris_track_seq++;
    Track *t = &a->tracks[idx];
    if (!t->duration_known)
        probe_track_info(t);

    a->position = 0.0;
    a->anchor_time = now_sec();
    a->paused = false;
    a->have_cover = extract_cover(a, t->path);
    (void)spawn_audio_pipeline(a, t->path, 0.0);
    mpris_notify_track(a);

    if (a->popup_mode == POPUP_NONE) {
        if (g_resize) {
            g_resize = 0;
            update_size(a);
        }
        fputs("\x1b[2J\x1b[H", stdout);
        fflush(stdout);
        if (a->have_cover) kitty_draw_cover(a);
    } else {
        a->popup_dirty = true;
    }
}

/*
 * Build a fresh Fisher-Yates shuffled queue containing every track exactly
 * once.  When a new round starts, the track that just finished is pushed to
 * the end so it cannot be the immediate first pick again.
 */
static void shuffle_queue(App *a) {
    if (a->count == 0) return;

    if (a->queue_cap < a->count) {
        size_t *nq = realloc(a->queue, a->count * sizeof(*nq));
        if (!nq) return;
        a->queue = nq;
        a->queue_cap = a->count;
    }

    a->queue_len = a->count;
    for (size_t i = 0; i < a->count; ++i) a->queue[i] = i;

    for (size_t i = a->count; i > 1; --i) {
        size_t j = (size_t)rand() % i;
        size_t tmp = a->queue[i - 1];
        a->queue[i - 1] = a->queue[j];
        a->queue[j] = tmp;
    }

    if (a->count > 1 && a->current >= 0 && a->queue[0] == (size_t)a->current) {
        size_t tmp = a->queue[0];
        a->queue[0] = a->queue[1];
        a->queue[1] = tmp;
    }

    a->queue_pos = 0;
}

static void start_shuffle(App *a) {
    if (a->count == 0) return;

    a->loop_mode = false;
    a->shuffle_mode = true;

    /*
     * If a track is already playing, keep it playing untouched.  It counts
     * as the first (already played) entry of the new shuffled round, so the
     * upcoming tracks are re-shuffled while the current song continues.
     */
    if (a->current >= 0 && playback_alive(a)) {
        shuffle_queue(a);
        if (!a->queue || a->queue_len == 0) return;

        size_t cur = (size_t)a->current;
        size_t at = 0;
        while (at < a->queue_len && a->queue[at] != cur) ++at;
        if (at < a->queue_len) {
            size_t tmp = a->queue[0];
            a->queue[0] = a->queue[at];
            a->queue[at] = tmp;
        }
        a->queue_pos = 1;
        a->selected = cur;
        mpris_notify_modes(a);
        return;
    }

    shuffle_queue(a);
    if (!a->queue || a->queue_len == 0) return;

    size_t idx = a->queue[a->queue_pos++];
    a->selected = idx;
    load_track(a, idx);
    mpris_notify_modes(a);
}

static void advance_shuffle(App *a) {
    if (a->count == 0) return;

    if (!a->queue || a->queue_pos >= a->queue_len)
        shuffle_queue(a);
    if (!a->queue || a->queue_len == 0) return;

    size_t idx = a->queue[a->queue_pos++];
    a->selected = idx;
    load_track(a, idx);
}

/* n/p follow the shuffled queue while random mode is active. */
static void play_relative(App *a, int delta) {
    if (a->count == 0) return;

    if (a->shuffle_mode && a->queue && a->queue_len > 0) {
        if (delta > 0) {
            advance_shuffle(a);
        } else {
            size_t pos;
            if (a->queue_pos >= 2) pos = a->queue_pos - 2;
            else pos = a->queue_len - 1; /* wrap to the end of this round */
            size_t idx = a->queue[pos];
            a->queue_pos = pos + 1;
            a->selected = idx;
            load_track(a, idx);
        }
        return;
    }

    size_t base = a->current >= 0 ? (size_t)a->current : a->selected;
    size_t idx;
    if (delta > 0) idx = (base + 1) % a->count;
    else idx = (base + a->count - 1) % a->count;

    a->selected = idx;
    load_track(a, idx);
}

static void toggle_pause(App *a) {
    if (a->current < 0) return;

    /*
     * A finished ffplay can leave the decoder/pump around for a very short
     * time while the main loop reaps the pipeline.  Starting a new playback
     * session on top of those stale children can make the freshly spawned
     * player immediately look dead.  Always tear down any leftovers before
     * replaying a stopped track.
     */
    if (!playback_alive(a)) {
        stop_player(a);
        a->position = 0.0;
        a->anchor_time = now_sec();
        a->paused = false;
        (void)spawn_audio_pipeline(a, a->tracks[a->current].path, 0.0);
        mpris_emit_seeked(a, 0.0);
        mpris_notify_status(a);
        return;
    }

    if (!a->paused) {
        commit_position(a);
        signal_pipeline(a, SIGSTOP);
        a->paused = true;
    } else {
        a->anchor_time = now_sec();
        signal_pipeline(a, SIGCONT);
        a->paused = false;
        mpris_emit_seeked(a, a->position);
    }
    mpris_notify_status(a);
}

static void seek_by(App *a, double delta) {
    if (a->current < 0) return;
    Track *t = &a->tracks[a->current];
    double p = current_position(a) + delta;
    if (p < 0.0) p = 0.0;
    if (t->duration > 0.0 && p > t->duration) p = t->duration;

    a->position = p;
    a->anchor_time = now_sec();
    restart_player(a);
    mpris_emit_seeked(a, a->position);
}

static void change_volume(App *a, int delta) {
    int nv = a->volume + delta;
    if (nv < 0) nv = 0;
    if (nv > 100) nv = 100;
    if (nv == a->volume) return;

    a->volume = nv;
    send_volume(a);
    mpris_notify_volume(a);
}

/*
 * A normal tap always changes the volume by exactly 1%.  Only keyboard
 * auto-repeat (a key that is actually being held) accelerates the step,
 * detected by an unusually short gap between presses.
 */
static void volume_key(App *a, int direction) {
    double now = now_sec();
    double gap = now - a->volume_key_time;
    a->volume_key_time = now;

    bool held = gap <= 0.10;
    if (held) {
        if (a->volume_accel < 27) ++a->volume_accel;
    } else {
        a->volume_accel = 0;
    }

    int step = 1;
    if (held) {
        step = 1 + a->volume_accel / 3;
        if (step > 10) step = 10;
    }
    change_volume(a, direction * step);
}

static void replay_current_loop(App *a) {
    if (a->current < 0 || (size_t)a->current >= a->count) return;
    stop_player(a);
    Track *t = &a->tracks[a->current];
    a->position = 0.0;
    a->anchor_time = now_sec();
    a->paused = false;
    (void)spawn_audio_pipeline(a, t->path, 0.0);
    mpris_emit_seeked(a, 0.0);
    mpris_notify_status(a);
}

static void poll_player(App *a) {
    bool player_finished = false;
    int status = 0;

    if (a->decoder_pid > 0) {
        pid_t r = waitpid(a->decoder_pid, NULL, WNOHANG);
        if (r == a->decoder_pid || (r < 0 && errno == ECHILD)) a->decoder_pid = -1;
    }
    if (a->pump_pid > 0) {
        pid_t r = waitpid(a->pump_pid, NULL, WNOHANG);
        if (r == a->pump_pid || (r < 0 && errno == ECHILD)) a->pump_pid = -1;
    }
    if (a->player_pid > 0) {
        pid_t r = waitpid(a->player_pid, &status, WNOHANG);
        if (r == a->player_pid || (r < 0 && errno == ECHILD)) {
            a->player_pid = -1;
            player_finished = true;
        }
    }

    if (player_finished) {
        if (a->volume_fd >= 0) {
            close(a->volume_fd);
            a->volume_fd = -1;
        }
        if (a->vis_fd >= 0) {
            close(a->vis_fd);
            a->vis_fd = -1;
        }
        terminate_child(&a->decoder_pid);
        terminate_child(&a->pump_pid);
        if (a->current >= 0) {
            Track *t = &a->tracks[a->current];
            if (t->duration > 0.0) a->position = t->duration;
        }
        a->paused = false;

        /*
         * Loop on: repeat the current track.
         * Shuffle off: keep playing normally and advance sequentially.
         * Shuffle on: keep moving through the shuffled round.
         */
        if (a->loop_mode && a->current >= 0 && (size_t)a->current < a->count) {
            replay_current_loop(a);
        } else if (a->shuffle_mode) {
            if (a->count > 0) advance_shuffle(a);
            else mpris_notify_status(a);
        } else if (a->count > 0) {
            play_relative(a, 1);
        } else {
            mpris_notify_status(a);
        }
    }
}

static void format_time(double sec, char *buf, size_t n) {
    if (sec < 0) sec = 0;
    long s = (long)(sec + 0.5);
    long h = s / 3600;
    long m = (s % 3600) / 60;
    s %= 60;
    if (h > 0) snprintf(buf, n, "%ld:%02ld:%02ld", h, m, s);
    else snprintf(buf, n, "%ld:%02ld", m, s);
}

static void draw_separator(const App *a) {
    if (a->cols < 20) return;
    int col = a->left_w + 1;
    if (col > a->cols) return;
    fputs("\x1b[0m", stdout);
    for (int row = 1; row <= a->rows; ++row) {
        move_to(row, col);
        fputs("│", stdout);
    }
}

static void ensure_selection_visible(App *a) {
    int list_top = 1;
    int list_bottom = a->rows - 1;
    if (list_bottom < list_top) list_bottom = list_top;
    int visible = list_bottom - list_top + 1;
    if (visible < 1) visible = 1;

    if (a->selected < a->scroll) a->scroll = a->selected;
    if (a->selected >= a->scroll + (size_t)visible)
        a->scroll = a->selected - (size_t)visible + 1;
}

static void draw_left(App *a) {
    int list_top = 1;
    int list_bottom = a->rows - 1;
    if (list_bottom < list_top) list_bottom = list_top;
    int visible = list_bottom - list_top + 1;
    if (visible < 1) visible = 1;

    for (int i = 0; i < visible; ++i) {
        int row = list_top + i;
        if (row > list_bottom) break;
        clear_region(row, 1, a->left_w);

        size_t idx = a->scroll + (size_t)i;
        if (idx >= a->count) continue;

        move_to(row, 1);
        bool sel = idx == a->selected;
        bool cur = a->current >= 0 && idx == (size_t)a->current;
        if (sel) fputs("\x1b[7m", stdout);
        fputs(cur ? "▶ " : "  ", stdout);
        print_fitted(a->tracks[idx].display ? a->tracks[idx].display : a->tracks[idx].name, a->left_w - 2);
        if (sel) fputs("\x1b[0m", stdout);
    }

    /* The left pane is tracklist-only; keep its footer limited to list info. */
    clear_region(a->rows, 1, a->left_w);
    move_to(a->rows, 1);
    if (a->search_info[0]) {
        if (now_sec() >= a->search_info_until) {
            a->search_info[0] = '\0';
        } else {
            int cells = text_cells(a->search_info);
            fputs("\x1b[36m", stdout);
            if (cells <= a->left_w) {
                print_fitted(a->search_info, a->left_w);
            } else if (a->left_w >= 2) {
                fputs("…", stdout);
                size_t off = utf8_tail_offset(a->search_info, strlen(a->search_info),
                                              a->left_w - 1);
                print_fitted(a->search_info + off, a->left_w - 1);
            } else {
                print_fitted(a->search_info, a->left_w);
            }
            fputs("\x1b[0m", stdout);
            return;
        }
    }
    char left_info[64];
    if (a->count == 0)
        snprintf(left_info, sizeof(left_info), "no audio files");
    else
        snprintf(left_info, sizeof(left_info), "%zu track%s%s",
                 a->count, a->count == 1 ? "" : "s",
                 a->loop_mode ? " (loop)" : (a->shuffle_mode ? " (r)" : ""));

    if (a->count > 0) {
        char right_info[32];
        snprintf(right_info, sizeof(right_info), "%zu/%zu", a->selected + 1, a->count);
        int rlen = (int)strlen(right_info);
        if (rlen + 2 < a->left_w) {
            print_fitted(left_info, a->left_w - rlen - 1);
            move_to(a->rows, a->left_w - rlen + 1);
            fputs(right_info, stdout);
            return;
        }
    }
    print_fitted(left_info, a->left_w);
}

static void draw_right_info(App *a) {
    int rw = a->cols - a->right_col + 1;
    if (rw <= 0) return;

    clear_region(1, a->right_col, rw);
    const char *title = "Enter to play";
    if (a->current >= 0)
        title = a->tracks[a->current].display ? a->tracks[a->current].display
                                             : a->tracks[a->current].name;
    fputs("\x1b[1m", stdout);
    draw_centered(1, a->right_col, rw, title);
    fputs("\x1b[0m", stdout);

    clear_region(2, a->right_col, rw);
    char line[192];
    if (a->current >= 0) {
        double pos = current_position(a);
        double dur = a->tracks[a->current].duration;
        char pbuf[32], dbuf[32];
        format_time(pos, pbuf, sizeof(pbuf));
        format_time(dur, dbuf, sizeof(dbuf));
        const char *state = playback_alive(a) ? (a->paused ? "paused" : "playing") : "stopped";
        snprintf(line, sizeof(line), "%s   %s / %s", state, pbuf, dbuf);
    } else {
        snprintf(line, sizeof(line), "stopped");
    }
    draw_centered(2, a->right_col, rw, line);

    if (a->kitty && !a->have_cover && a->current >= 0 && a->cover_rows >= 2) {
        int row = a->cover_row + a->cover_rows / 2;
        clear_region(row, a->right_col, rw);
        draw_centered(row, a->right_col, rw, "[ no embedded artwork ]");
    }
}

static void poll_vis(App *a, double dt) {
    float raw[VIS_BANDS];
    memset(raw, 0, sizeof(raw));
    bool got_frame = false;

    if (a->vis_fd >= 0) {
        VisFrame vf;
        for (;;) {
            ssize_t n = read(a->vis_fd, &vf, sizeof(vf));
            if (n == (ssize_t)sizeof(vf)) {
                got_frame = true;
                for (int b = 0; b < VIS_BANDS; ++b) {
                    float v = (float)vf.bands[b] / 255.0f;
                    if (v > raw[b]) raw[b] = v;
                }
                continue;
            }
            if (n < 0 && errno == EINTR) continue;
            if (n == 0 || (n < 0 && errno != EAGAIN && errno != EWOULDBLOCK)) {
                close(a->vis_fd);
                a->vis_fd = -1;
            }
            break;
        }
    }

    if (a->paused) return;

    if (!playback_alive(a)) {
        for (int b = 0; b < VIS_BANDS; ++b) {
            a->vis_bars[b] -= (float)(dt * 3.0);
            if (a->vis_bars[b] < 0.0f) a->vis_bars[b] = 0.0f;
        }
        return;
    }

    if (got_frame) {
        float peak = 0.0f;
        for (int b = 0; b < VIS_BANDS; ++b)
            if (raw[b] > peak) peak = raw[b];

        if (peak > a->vis_agc)
            a->vis_agc = a->vis_agc * 0.65f + peak * 0.35f;
        else
            a->vis_agc = a->vis_agc * 0.990f + peak * 0.010f;
        if (a->vis_agc < 0.18f) a->vis_agc = 0.18f;
        if (a->vis_agc > 1.0f) a->vis_agc = 1.0f;

        float norm[VIS_BANDS];
        for (int b = 0; b < VIS_BANDS; ++b) {
            float v = raw[b] / a->vis_agc;
            if (v > 1.0f) v = 1.0f;
            norm[b] = v;
        }

        for (int b = 0; b < VIS_BANDS; ++b) {
            float prev = norm[b > 0 ? b - 1 : b];
            float next = norm[b + 1 < VIS_BANDS ? b + 1 : b];
            float target = 0.15f * prev + 0.70f * norm[b] + 0.15f * next;
            if (target > a->vis_bars[b]) {
                a->vis_bars[b] += (target - a->vis_bars[b]) * 0.70f;
            } else {
                a->vis_bars[b] -= (float)(dt * 2.5);
                if (a->vis_bars[b] < target) a->vis_bars[b] = target;
            }
            if (a->vis_bars[b] < 0.0f) a->vis_bars[b] = 0.0f;
            if (a->vis_bars[b] > 1.0f) a->vis_bars[b] = 1.0f;
        }
    } else {
        for (int b = 0; b < VIS_BANDS; ++b) {
            a->vis_bars[b] -= (float)(dt * 1.4);
            if (a->vis_bars[b] < 0.0f) a->vis_bars[b] = 0.0f;
        }
    }
}

static float sample_vis_col(const App *a, int col_idx, int vis_w) {
    if (vis_w <= 1) return a->vis_bars[0];
    float pos = (float)col_idx * (float)(VIS_BANDS - 1) / (float)(vis_w - 1);
    int i0 = (int)pos;
    if (i0 >= VIS_BANDS - 1) return a->vis_bars[VIS_BANDS - 1];
    float frac = pos - (float)i0;
    return a->vis_bars[i0] * (1.0f - frac) + a->vis_bars[i0 + 1] * frac;
}

static void emit_vis_color(int color_id, int *cur) {
    if (*cur == color_id) return;
    *cur = color_id;
    switch (color_id) {
        case 1: fputs("\x1b[0;2;36m", stdout); break;
        case 2: fputs("\x1b[0;36m", stdout); break;
        case 3: fputs("\x1b[0;1;36m", stdout); break;
        default: fputs("\x1b[0m", stdout); break;
    }
}

static void draw_visualizer(App *a) {
    int rw = a->cols - a->right_col + 1;
    if (rw <= 0) return;

    int vis_rows = (a->rows >= 16) ? 2 : 1;
    bool show_prog = (a->rows >= 12);
    int prog_row = show_prog ? (a->rows - 1) : -1;
    int vis_bottom = show_prog ? (a->rows - 2) : (a->rows - 1);
    if (vis_bottom < 1) vis_bottom = 1;
    int vis_top = vis_bottom - vis_rows + 1;
    if (vis_top < 1) {
        vis_top = 1;
        vis_rows = vis_bottom - vis_top + 1;
    }

    int max_w = rw - 2;
    if (max_w < 1) max_w = 1;
    int vis_w = a->cover_cols;
    if (vis_w > max_w) vis_w = max_w;
    if (vis_w < 20) vis_w = max_w < 20 ? max_w : 20;
    if (vis_w < 1) vis_w = 1;
    int col = a->right_col + (rw - vis_w) / 2;

    static const char *blk[9] = { " ", "▁", "▂", "▃", "▄", "▅", "▆", "▇", "█" };
    bool dimmed = a->paused || !playback_alive(a);

    if (vis_rows == 2) {
        clear_region(vis_top, a->right_col, rw);
        move_to(vis_top, col);
        int cur_c = 0;
        for (int i = 0; i < vis_w; ++i) {
            float v = sample_vis_col(a, i, vis_w);
            int lvl = (int)(v * 16.0f + 0.5f);
            if (lvl < 0) lvl = 0;
            if (lvl > 16) lvl = 16;
            if (lvl > 8) {
                int cid = dimmed ? 1 : (lvl >= 12 ? 3 : 2);
                emit_vis_color(cid, &cur_c);
                fputs(blk[lvl - 8], stdout);
            } else {
                emit_vis_color(0, &cur_c);
                putchar(' ');
            }
        }
        emit_vis_color(0, &cur_c);

        clear_region(vis_bottom, a->right_col, rw);
        move_to(vis_bottom, col);
        cur_c = 0;
        for (int i = 0; i < vis_w; ++i) {
            float v = sample_vis_col(a, i, vis_w);
            int lvl = (int)(v * 16.0f + 0.5f);
            if (lvl < 0) lvl = 0;
            if (lvl > 16) lvl = 16;
            if (lvl >= 8) {
                emit_vis_color(dimmed ? 1 : 2, &cur_c);
                fputs("█", stdout);
            } else if (lvl >= 1) {
                emit_vis_color(dimmed ? 1 : 2, &cur_c);
                fputs(blk[lvl], stdout);
            } else {
                emit_vis_color(1, &cur_c);
                fputs("▁", stdout);
            }
        }
        emit_vis_color(0, &cur_c);
    } else {
        clear_region(vis_bottom, a->right_col, rw);
        move_to(vis_bottom, col);
        int cur_c = 0;
        for (int i = 0; i < vis_w; ++i) {
            float v = sample_vis_col(a, i, vis_w);
            int lvl = (int)(v * 8.0f + 0.5f);
            if (lvl < 0) lvl = 0;
            if (lvl > 8) lvl = 8;
            if (lvl == 0) {
                emit_vis_color(1, &cur_c);
                fputs("▁", stdout);
            } else {
                int cid = dimmed ? 1 : (lvl >= 6 ? 3 : 2);
                emit_vis_color(cid, &cur_c);
                fputs(blk[lvl], stdout);
            }
        }
        emit_vis_color(0, &cur_c);
    }

    if (show_prog && prog_row >= 1) {
        clear_region(prog_row, a->right_col, rw);
        move_to(prog_row, col);

        double pos = current_position(a);
        double dur = (a->current >= 0) ? a->tracks[a->current].duration : 0.0;
        if (a->current < 0 || dur <= 0.0) {
            fputs("\x1b[2m", stdout);
            for (int i = 0; i < vis_w; ++i) fputs("─", stdout);
            fputs("\x1b[0m", stdout);
        } else {
            double f = pos / dur;
            if (f < 0.0) f = 0.0;
            if (f > 1.0) f = 1.0;
            int head = (vis_w > 1) ? (int)(f * (double)(vis_w - 1) + 0.5) : 0;
            if (head < 0) head = 0;
            if (head >= vis_w) head = vis_w - 1;

            if (head > 0) {
                fputs("\x1b[36m", stdout);
                for (int i = 0; i < head; ++i) fputs("━", stdout);
            }
            fputs("\x1b[1;36m●\x1b[0m", stdout);
            if (head + 1 < vis_w) {
                fputs("\x1b[2m", stdout);
                for (int i = head + 1; i < vis_w; ++i) fputs("─", stdout);
                fputs("\x1b[0m", stdout);
            }
        }
    }
}

static void draw_volume_slider(App *a) {
    int row = a->rows;
    if (row < 1) row = 1;
    int rw = a->cols - a->right_col + 1;
    if (rw <= 0) return;

    clear_region(row, a->right_col, rw);

    int max_bar = rw - 13;
    if (max_bar < 1) {
        char buf[32];
        snprintf(buf, sizeof(buf), "vol %d%%", a->volume);
        draw_centered(row, a->right_col, rw, buf);
        return;
    }

    int bar_w = 20;
    if (bar_w > max_bar) bar_w = max_bar;
    int total = bar_w + 11;
    int col = a->right_col + (rw - total) / 2;

    move_to(row, col);
    fputs("\x1b[2mvol [\x1b[0m", stdout);
    int filled = a->volume * bar_w / 100;
    if (filled < 0) filled = 0;
    if (filled > bar_w) filled = bar_w;
    if (filled > 0) {
        fputs("\x1b[36m", stdout);
        for (int i = 0; i < filled; ++i) fputs("█", stdout);
    }
    if (filled < bar_w) {
        fputs("\x1b[2m", stdout);
        for (int i = filled; i < bar_w; ++i) fputs("░", stdout);
    }
    printf("\x1b[0m\x1b[2m]\x1b[0m %3d%%", a->volume);
}

static void draw(App *a, bool full) {
    if (a->rows <= 0 || a->cols <= 0) return;
    ensure_selection_visible(a);

    if (a->cols < 28 || a->rows < 6) {
        if (full) fputs("\x1b[2J", stdout);
        clear_region(1, 1, a->cols);
        move_to(1, 1);
        print_fitted("terminal too small (need 28x6)", a->cols);
        fflush(stdout);
        return;
    }

    if (full) {
        fputs("\x1b[2J\x1b[H", stdout);
    }
    draw_left(a);
    draw_separator(a);
    draw_right_info(a);
    draw_visualizer(a);
    draw_volume_slider(a);
    fflush(stdout);
}

static bool resolve_dir(const char *arg, bool must_exist, char *out, size_t n,
                        char *err, size_t errn) {
    char expanded[PATH_MAX];
    if (!expand_tilde(arg, expanded, sizeof(expanded))) {
        snprintf(err, errn, "path is empty or too long");
        return false;
    }

    char norm[PATH_MAX];
    if (!normalize_path(expanded, norm, sizeof(norm))) {
        snprintf(err, errn, "invalid path: %.200s", arg);
        return false;
    }

    struct stat st;
    if (stat(norm, &st) == 0) {
        if (!S_ISDIR(st.st_mode)) {
            snprintf(err, errn, "not a folder: %.200s", path_leaf(norm));
            return false;
        }
        char canon[PATH_MAX];
        if (realpath(norm, canon)) {
            if (snprintf(out, n, "%s", canon) >= (int)n) {
                snprintf(err, errn, "path too long");
                return false;
            }
            return true;
        }
        if (snprintf(out, n, "%s", norm) >= (int)n) {
            snprintf(err, errn, "path too long");
            return false;
        }
        return true;
    }

    if (must_exist) {
        snprintf(err, errn, "cannot open folder '%s': %s", arg, strerror(errno));
        return false;
    }

    if (snprintf(out, n, "%s", norm) >= (int)n) {
        snprintf(err, errn, "path too long");
        return false;
    }
    return true;
}

static void remove_track_at(App *a, size_t idx) {
    if (idx >= a->count) return;

    bool cur_removed = (a->current == (ssize_t)idx);
    if (cur_removed) {
        stop_player(a);
        kitty_delete_image(a);
        if (a->cover_path[0]) {
            unlink(a->cover_path);
            a->cover_path[0] = '\0';
        }
        a->current = -1;
        a->position = 0.0;
        a->anchor_time = now_sec();
        a->paused = false;
        a->have_cover = false;
        a->shuffle_mode = false;
    } else if (a->current > (ssize_t)idx) {
        a->current--;
    }

    free(a->tracks[idx].name);
    free(a->tracks[idx].display);
    free(a->tracks[idx].path);
    free(a->tracks[idx].title);
    free(a->tracks[idx].artist);
    free(a->tracks[idx].album);
    if (idx + 1 < a->count)
        memmove(&a->tracks[idx], &a->tracks[idx + 1],
                (a->count - idx - 1) * sizeof(*a->tracks));
    a->count--;

    if (a->queue) {
        size_t out = 0;
        size_t new_pos = a->queue_pos;
        for (size_t i = 0; i < a->queue_len; ++i) {
            size_t q = a->queue[i];
            if (q == idx) {
                if (i < a->queue_pos && new_pos > 0) --new_pos;
                continue;
            }
            if (q > idx) --q;
            a->queue[out++] = q;
        }
        a->queue_len = out;
        a->queue_pos = new_pos > out ? out : new_pos;
    }

    if (a->selected > idx) a->selected--;
    if (a->count == 0) {
        a->selected = 0;
        a->scroll = 0;
    } else {
        if (a->selected >= a->count) a->selected = a->count - 1;
        if (a->scroll >= a->count) a->scroll = a->count - 1;
    }
    a->search_info[0] = '\0';
    if (cur_removed) mpris_notify_track(a);
    if (a->count == 0) mpris_notify_caps(a);
}

static size_t remove_tracks_under(App *a, const char *dir) {
    size_t removed = 0;
    for (size_t i = a->count; i > 0; --i) {
        if (path_is_under(a->tracks[i - 1].path, dir)) {
            remove_track_at(a, i - 1);
            ++removed;
        }
    }
    return removed;
}

static size_t remove_tracks_matching(App *a, const char *pattern) {
    size_t removed = 0;
    for (size_t i = a->count; i > 0; --i) {
        if (fnmatch(pattern, a->tracks[i - 1].name, 0) == 0) {
            remove_track_at(a, i - 1);
            ++removed;
        }
    }
    return removed;
}

static void add_excluded_dir(App *a, const char *path) {
    for (size_t i = 0; i < a->excluded_dir_count; ++i)
        if (strcmp(a->excluded_dirs[i], path) == 0) return;

    char **n = realloc(a->excluded_dirs,
                       (a->excluded_dir_count + 1) * sizeof(*a->excluded_dirs));
    if (!n) die("out of memory");
    a->excluded_dirs = n;
    a->excluded_dirs[a->excluded_dir_count] = strdup(path);
    if (!a->excluded_dirs[a->excluded_dir_count]) die("out of memory");
    ++a->excluded_dir_count;
}

static void add_file_pattern(App *a, const char *pattern) {
    for (size_t i = 0; i < a->file_pattern_count; ++i)
        if (strcmp(a->file_patterns[i], pattern) == 0) return;

    char **n = realloc(a->file_patterns,
                       (a->file_pattern_count + 1) * sizeof(*a->file_patterns));
    if (!n) die("out of memory");
    a->file_patterns = n;
    a->file_patterns[a->file_pattern_count] = strdup(pattern);
    if (!a->file_patterns[a->file_pattern_count]) die("out of memory");
    ++a->file_pattern_count;
}

static bool ensure_dir(const char *path, char *err, size_t errn) {
    if (mkdir(path, 0755) == 0) return true;
    if (errno == EEXIST) {
        struct stat st;
        if (stat(path, &st) == 0 && S_ISDIR(st.st_mode)) return true;
    }
    snprintf(err, errn, "cannot create %s: %s", path, strerror(errno));
    return false;
}

static bool preset_dir(char *out, size_t n, char *err, size_t errn) {
    const char *home = getenv("HOME");
    if (!home || !*home) {
        snprintf(err, errn, "HOME is not set");
        return false;
    }

    char path[PATH_MAX];
    if (snprintf(path, sizeof(path), "%s/.config", home) >= (int)sizeof(path)) {
        snprintf(err, errn, "path too long");
        return false;
    }
    if (!ensure_dir(path, err, errn)) return false;

    if (snprintf(path, sizeof(path), "%s/.config/ckmp", home) >= (int)sizeof(path)) {
        snprintf(err, errn, "path too long");
        return false;
    }
    if (!ensure_dir(path, err, errn)) return false;

    if (snprintf(path, sizeof(path), "%s/.config/ckmp/presets", home) >= (int)sizeof(path)) {
        snprintf(err, errn, "path too long");
        return false;
    }
    if (!ensure_dir(path, err, errn)) return false;

    if (snprintf(out, n, "%s", path) >= (int)n) {
        snprintf(err, errn, "path too long");
        return false;
    }
    return true;
}

static bool valid_preset_name(const char *s) {
    if (!s || !*s || strlen(s) >= 64) return false;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        bool ok = (*p >= 'a' && *p <= 'z') ||
                  (*p >= 'A' && *p <= 'Z') ||
                  (*p >= '0' && *p <= '9') ||
                  *p == '-' || *p == '_';
        if (!ok) return false;
    }
    return true;
}

static bool preset_path(const char *name, char *out, size_t n,
                        char *err, size_t errn) {
    if (!valid_preset_name(name)) {
        snprintf(err, errn, "invalid preset name");
        return false;
    }

    char dir[PATH_MAX];
    if (!preset_dir(dir, sizeof(dir), err, errn)) return false;
    if (snprintf(out, n, "%s/%s", dir, name) >= (int)n) {
        snprintf(err, errn, "path too long");
        return false;
    }
    return true;
}

static bool read_preset_file(const char *path, char *buf, size_t n,
                             char *err, size_t errn) {
    struct stat st;
    if (stat(path, &st) != 0) {
        snprintf(err, errn, "preset not found");
        return false;
    }
    if (!S_ISREG(st.st_mode)) {
        snprintf(err, errn, "preset is not a regular file");
        return false;
    }

    FILE *f = fopen(path, "r");
    if (!f) {
        snprintf(err, errn, "cannot read preset: %s", strerror(errno));
        return false;
    }

    size_t total = fread(buf, 1, n - 1, f);
    if (ferror(f)) {
        fclose(f);
        snprintf(err, errn, "cannot read preset");
        return false;
    }
    if (total == n - 1) {
        int c = fgetc(f);
        if (c != EOF) {
            fclose(f);
            snprintf(err, errn, "preset is too large");
            return false;
        }
    }
    fclose(f);

    buf[total] = '\0';
    for (size_t i = 0; i < total; ++i)
        if (buf[i] == '\r' || buf[i] == '\n') buf[i] = ' ';

    char *t = trim_ws(buf);
    if (t != buf) memmove(buf, t, strlen(t) + 1);
    return true;
}

static bool write_preset_file(const char *path, const char *data,
                              char *err, size_t errn) {
    FILE *f = fopen(path, "w");
    if (!f) {
        snprintf(err, errn, "cannot write preset: %s", strerror(errno));
        return false;
    }
    if (fputs(data, f) == EOF || fputc('\n', f) == EOF) {
        fclose(f);
        snprintf(err, errn, "cannot write preset");
        return false;
    }
    if (fclose(f) != 0) {
        snprintf(err, errn, "cannot write preset");
        return false;
    }
    return true;
}

static bool exec_command(App *a, const char *line, int depth,
                         char *msg, size_t msgn);

static bool exec_preset_load(App *a, const char *name, int depth,
                             char *msg, size_t msgn) {
    char err[256];
    if (!valid_preset_name(name)) {
        snprintf(msg, msgn, "invalid preset name");
        return false;
    }
    if (depth >= MAX_PRESET_DEPTH) {
        snprintf(msg, msgn, "preset nesting is too deep");
        return false;
    }
    for (int i = 0; i < depth; ++i) {
        if (strcmp(a->preset_stack[i], name) == 0) {
            snprintf(msg, msgn, "preset recursion: %s", name);
            return false;
        }
    }

    char path[PATH_MAX];
    if (!preset_path(name, path, sizeof(path), err, sizeof(err))) {
        snprintf(msg, msgn, "%s", err);
        return false;
    }

    char *content = malloc(PRESET_BUF_SIZE);
    if (!content) {
        snprintf(msg, msgn, "out of memory");
        return false;
    }
    if (!read_preset_file(path, content, PRESET_BUF_SIZE, err, sizeof(err))) {
        snprintf(msg, msgn, "%s", err);
        free(content);
        return false;
    }

    snprintf(a->preset_stack[depth], sizeof(a->preset_stack[depth]), "%s", name);

    bool had_cur = false;
    char cur_path[PATH_MAX];
    double cur_dur = 0.0;
    bool cur_dur_known = false;
    char *cur_title = NULL;
    char *cur_artist = NULL;
    char *cur_album = NULL;

    if (depth == 0) {
        if (a->current >= 0 && (size_t)a->current < a->count && a->tracks[a->current].path) {
            had_cur = true;
            snprintf(cur_path, sizeof(cur_path), "%s", a->tracks[a->current].path);
            cur_dur = a->tracks[a->current].duration;
            cur_dur_known = a->tracks[a->current].duration_known;
            if (a->tracks[a->current].title) cur_title = strdup(a->tracks[a->current].title);
            if (a->tracks[a->current].artist) cur_artist = strdup(a->tracks[a->current].artist);
            if (a->tracks[a->current].album) cur_album = strdup(a->tracks[a->current].album);
        }

        free_tracks(a);
        a->selected = 0;
        a->scroll = 0;
        a->current = -1;
        a->shuffle_mode = false;
        a->scan_depth = 0;
        a->search_info[0] = '\0';

        char cwd[PATH_MAX];
        if (getcwd(cwd, sizeof(cwd))) {
            (void)scan_dir_recursive(a, cwd, 0, 0);
            if (a->count > 1)
                qsort(a->tracks, a->count, sizeof(*a->tracks), track_cmp);
            rebuild_displays(a);
        }

        if (had_cur) {
            for (size_t i = 0; i < a->count; ++i) {
                if (strcmp(a->tracks[i].path, cur_path) == 0) {
                    a->current = (ssize_t)i;
                    a->tracks[i].duration = cur_dur;
                    a->tracks[i].duration_known = cur_dur_known;
                    a->tracks[i].title = cur_title; cur_title = NULL;
                    a->tracks[i].artist = cur_artist; cur_artist = NULL;
                    a->tracks[i].album = cur_album; cur_album = NULL;
                    break;
                }
            }
        }
    }

    bool ok = true;
    char *save = NULL;
    for (char *seg = strtok_r(content, ",", &save);
         seg; seg = strtok_r(NULL, ",", &save)) {
        char *cmd = trim_ws(seg);
        if (!*cmd) continue;

        char emsg[256];
        if (!exec_command(a, cmd, depth + 1, emsg, sizeof(emsg))) {
            snprintf(msg, msgn, "preset %s: %s", name, emsg);
            ok = false;
            break;
        }
    }

    if (depth == 0 && had_cur && a->current < 0 &&
        (a->player_pid > 0 || a->decoder_pid > 0 || a->pump_pid > 0)) {
        for (size_t i = 0; i < a->count; ++i) {
            if (strcmp(a->tracks[i].path, cur_path) == 0) {
                a->current = (ssize_t)i;
                a->tracks[i].duration = cur_dur;
                a->tracks[i].duration_known = cur_dur_known;
                a->tracks[i].title = cur_title; cur_title = NULL;
                a->tracks[i].artist = cur_artist; cur_artist = NULL;
                a->tracks[i].album = cur_album; cur_album = NULL;
                break;
            }
        }
        if (a->current < 0) {
            stop_player(a);
            kitty_delete_image(a);
            if (a->cover_path[0]) {
                unlink(a->cover_path);
                a->cover_path[0] = '\0';
            }
            a->position = 0.0;
            a->anchor_time = now_sec();
            a->paused = false;
            a->have_cover = false;
        }
    }

    free(cur_title);
    free(cur_artist);
    free(cur_album);
    if (depth == 0) {
        mpris_notify_track(a);
        mpris_notify_modes(a);
        mpris_notify_caps(a);
    }

    free(content);
    return ok;
}

static void extend_shuffle_queue(App *a, size_t before) {
    if (!a->shuffle_mode || !a->queue || a->count <= before) return;

    if (a->queue_cap < a->count) {
        size_t *nq = realloc(a->queue, a->count * sizeof(*nq));
        if (!nq) return;
        a->queue = nq;
        a->queue_cap = a->count;
    }

    for (size_t i = before; i < a->count; ++i)
        a->queue[a->queue_len++] = i;

    if (a->queue_len > a->queue_pos + 1) {
        for (size_t i = a->queue_len; i > a->queue_pos + 1; --i) {
            size_t span = i - a->queue_pos;
            size_t j = a->queue_pos + ((size_t)rand() % span);
            size_t tmp = a->queue[i - 1];
            a->queue[i - 1] = a->queue[j];
            a->queue[j] = tmp;
        }
    }
}

static bool parse_depth_token(const char *s, size_t len, int *depth_out, bool *is_neg) {
    if (len == 0) return false;
    *is_neg = false;
    size_t i = 0;
    if (s[0] == '-') {
        if (len < 2) return false;
        *is_neg = true;
        i = 1;
    }
    for (; i < len; ++i)
        if (!isdigit((unsigned char)s[i])) return false;

    if (!*is_neg && depth_out) {
        char tmp[32];
        if (len >= sizeof(tmp)) {
            *depth_out = MAX_SCAN_DEPTH;
        } else {
            memcpy(tmp, s, len);
            tmp[len] = '\0';
            errno = 0;
            long v = strtol(tmp, NULL, 10);
            if (errno == ERANGE || v < 0 || v > MAX_SCAN_DEPTH) v = MAX_SCAN_DEPTH;
            *depth_out = (int)v;
        }
    }
    return true;
}

/*
 * Split "/folder + <path> [N]" into path and optional per-command scan depth.
 * Defaults to depth 0 unless N is explicitly provided on this command.
 */
static bool split_folder_add_arg(const char *arg, size_t arg_len,
                                 size_t *path_len_out, size_t *depth_start_out,
                                 size_t *depth_len_out, int *depth_out,
                                 bool *bad_depth_out) {
    *path_len_out = arg_len;
    if (depth_start_out) *depth_start_out = 0;
    if (depth_len_out) *depth_len_out = 0;
    *depth_out = 0;
    if (bad_depth_out) *bad_depth_out = false;

    if (!arg || arg_len == 0) return false;

    size_t trim = arg_len;
    while (trim > 0 && isspace((unsigned char)arg[trim - 1])) --trim;
    if (trim == 0) return false;

    size_t tok_start = trim;
    while (tok_start > 0 && !isspace((unsigned char)arg[tok_start - 1])) --tok_start;
    if (tok_start == 0) return true;

    size_t p_end = tok_start;
    while (p_end > 0 && isspace((unsigned char)arg[p_end - 1])) --p_end;
    if (p_end == 0) return true;

    int d = 0;
    bool is_neg = false;
    if (!parse_depth_token(arg + tok_start, trim - tok_start, &d, &is_neg))
        return true;

    char full_buf[PATH_MAX], cand_buf[PATH_MAX], exp[PATH_MAX], norm[PATH_MAX];
    bool full_is_dir = false, cand_is_dir = false;
    if (trim < sizeof(full_buf)) {
        memcpy(full_buf, arg, trim);
        full_buf[trim] = '\0';
        struct stat st;
        if (expand_tilde(full_buf, exp, sizeof(exp)) &&
            normalize_path(exp, norm, sizeof(norm)) &&
            stat(norm, &st) == 0 && S_ISDIR(st.st_mode))
            full_is_dir = true;
    }
    if (p_end < sizeof(cand_buf)) {
        memcpy(cand_buf, arg, p_end);
        cand_buf[p_end] = '\0';
        struct stat st;
        if (expand_tilde(cand_buf, exp, sizeof(exp)) &&
            normalize_path(exp, norm, sizeof(norm)) &&
            stat(norm, &st) == 0 && S_ISDIR(st.st_mode))
            cand_is_dir = true;
    }
    if (full_is_dir && !cand_is_dir)
        return true;

    *path_len_out = p_end;
    if (depth_start_out) *depth_start_out = tok_start;
    if (depth_len_out) *depth_len_out = trim - tok_start;
    if (is_neg) {
        if (bad_depth_out) *bad_depth_out = true;
    } else {
        *depth_out = d;
    }
    return true;
}

static void format_short_path(const char *path, char *out, size_t n) {
    if (!path || !out || n == 0) return;
    const char *home = getenv("HOME");
    if (home && *home) {
        size_t hl = strlen(home);
        while (hl > 1 && home[hl - 1] == '/') --hl;
        if (strncmp(path, home, hl) == 0 && (path[hl] == '/' || path[hl] == '\0')) {
            snprintf(out, n, "~%s", path + hl);
            return;
        }
    }
    snprintf(out, n, "%s", path);
}

static int track_search_score(const Track *t, const char *query, size_t qlen) {
    if (!t || !query || qlen == 0) return 0;
    if ((t->name && strcasecmp(t->name, query) == 0) ||
        (t->display && strcasecmp(t->display, query) == 0))
        return 4;
    if ((t->name && strncasecmp(t->name, query, qlen) == 0) ||
        (t->display && strncasecmp(t->display, query, qlen) == 0))
        return 3;
    if ((t->name && strcasestr(t->name, query) != NULL) ||
        (t->display && strcasestr(t->display, query) != NULL))
        return 2;
    if (t->path && strcasestr(t->path, query) != NULL)
        return 1;
    return 0;
}

static size_t search_tracks_collect(const App *a, const char *query,
                                    size_t *out_idx, size_t max_out) {
    if (!a || a->count == 0 || !query || !*query) return 0;
    size_t qlen = strlen(query);
    size_t total = 0;

    for (int tier = 4; tier >= 1; --tier) {
        for (size_t i = 0; i < a->count; ++i) {
            if (track_search_score(&a->tracks[i], query, qlen) == tier) {
                if (out_idx && total < max_out) out_idx[total] = i;
                ++total;
            }
        }
    }
    return total;
}

/*
 * Shared command parser for both the command popup and preset files.
 * Returns false and fills msg on error.
 */
static bool exec_command(App *a, const char *raw, int depth,
                         char *msg, size_t msgn) {
    if (!raw) {
        snprintf(msg, msgn, "empty command");
        return false;
    }

    size_t rl = strlen(raw);
    if (rl >= CMD_MAX) {
        snprintf(msg, msgn, "command is too long");
        return false;
    }

    char buf[CMD_MAX];
    memcpy(buf, raw, rl + 1);
    char *line = trim_ws(buf);
    if (*line == '/') {
        ++line;
        line = trim_ws(line);
    }
    if (!*line) {
        snprintf(msg, msgn, "empty command");
        return false;
    }

    char *cmd = line;
    char *rest = cmd;
    while (*rest && !isspace((unsigned char)*rest)) ++rest;
    if (*rest) {
        *rest++ = '\0';
        rest = trim_ws(rest);
    }

    if (strcasecmp(cmd, "folder") == 0) {
        if (!*rest) {
            snprintf(msg, msgn, "usage: /folder + <path> | /folder - <path> | /folder N");
            return false;
        }

        bool is_op = (rest[0] == '+' || rest[0] == '-') &&
                     (rest[1] == '\0' || isspace((unsigned char)rest[1]));
        if (is_op) {
            char kind = rest[0];
            char *arg = trim_ws(rest + 1);
            if (!*arg) {
                snprintf(msg, msgn, "missing folder path");
                return false;
            }

            char path[PATH_MAX];
            char err[256];

            if (kind == '+') {
                size_t arg_len = strlen(arg);
                size_t path_len = arg_len;
                int add_depth = 0;
                bool bad_depth = false;
                split_folder_add_arg(arg, arg_len, &path_len, NULL, NULL,
                                     &add_depth, &bad_depth);
                if (bad_depth) {
                    snprintf(msg, msgn, "invalid scan depth");
                    return false;
                }
                char path_arg[PATH_MAX];
                if (path_len >= sizeof(path_arg)) {
                    snprintf(msg, msgn, "path is too long");
                    return false;
                }
                memcpy(path_arg, arg, path_len);
                path_arg[path_len] = '\0';
                char *trimmed_arg = trim_ws(path_arg);

                if (!resolve_dir(trimmed_arg, true, path, sizeof(path), err, sizeof(err))) {
                    snprintf(msg, msgn, "%s", err);
                    return false;
                }
                if (dir_excluded(a, path)) {
                    snprintf(msg, msgn, "folder is excluded");
                    return false;
                }
                size_t before = a->count;
                errno = 0;
                if (!scan_dir_recursive(a, path, 0, add_depth)) {
                    int se = errno;
                    snprintf(msg, msgn, "cannot open folder '%.200s': %s",
                             path_leaf(path), se ? strerror(se) : "error");
                    return false;
                }
                if (a->count - before > 1)
                    qsort(a->tracks + before, a->count - before,
                          sizeof(*a->tracks), track_cmp);
                extend_shuffle_queue(a, before);
                rebuild_displays(a);
                if (before == 0 && a->count > 0) mpris_notify_caps(a);
                snprintf(msg, msgn, "added %zu track(s) (depth %d)",
                         a->count - before, add_depth);
                return true;
            }

            if (!resolve_dir(arg, false, path, sizeof(path), err, sizeof(err))) {
                snprintf(msg, msgn, "%s", err);
                return false;
            }
            add_excluded_dir(a, path);
            size_t removed = remove_tracks_under(a, path);
            rebuild_displays(a);
            snprintf(msg, msgn, "excluded folder, removed %zu track(s)", removed);
            return true;
        }

        for (char *p = rest; *p; ++p) {
            if (!isdigit((unsigned char)*p)) {
                snprintf(msg, msgn, "invalid scan depth: %s", rest);
                return false;
            }
        }
        errno = 0;
        long v = strtol(rest, NULL, 10);
        if (errno == ERANGE || v < 0) v = MAX_SCAN_DEPTH;
        if (v > MAX_SCAN_DEPTH) v = MAX_SCAN_DEPTH;
        a->scan_depth = (int)v;

        char cwd[PATH_MAX];
        if (!getcwd(cwd, sizeof(cwd))) {
            snprintf(msg, msgn, "cannot read current folder");
            return false;
        }
        if (dir_excluded(a, cwd)) {
            snprintf(msg, msgn, "current folder is excluded");
            return false;
        }
        size_t before = a->count;
        errno = 0;
        if (!scan_dir_recursive(a, cwd, 0, a->scan_depth)) {
            int se = errno;
            snprintf(msg, msgn, "cannot open current folder: %s",
                     se ? strerror(se) : "error");
            return false;
        }
        if (a->count - before > 1)
            qsort(a->tracks + before, a->count - before,
                  sizeof(*a->tracks), track_cmp);
        extend_shuffle_queue(a, before);
        rebuild_displays(a);
        if (before == 0 && a->count > 0) mpris_notify_caps(a);
        snprintf(msg, msgn, "scan depth %d, added %zu track(s)",
                 a->scan_depth, a->count - before);
        return true;
    }

    if (strcasecmp(cmd, "file") == 0) {
        bool is_op = rest[0] == '-' &&
                     (rest[1] == '\0' || isspace((unsigned char)rest[1]));
        if (!is_op) {
            snprintf(msg, msgn, "usage: /file - <pattern>");
            return false;
        }

        char *pat = trim_ws(rest + 1);
        if (!*pat) {
            snprintf(msg, msgn, "missing file pattern");
            return false;
        }

        add_file_pattern(a, pat);
        size_t removed = remove_tracks_matching(a, pat);
        rebuild_displays(a);
        snprintf(msg, msgn, "excluded files matching '%s', removed %zu", pat, removed);
        return true;
    }

    if (strcasecmp(cmd, "search") == 0) {
        if (!*rest) {
            snprintf(msg, msgn, "usage: /search <query>");
            return false;
        }
        size_t match_idx = 0;
        size_t nmatches = search_tracks_collect(a, rest, &match_idx, 1);
        if (nmatches == 0) {
            snprintf(msg, msgn, "no track matching '%s'", rest);
            return false;
        }
        a->selected = match_idx;
        ensure_selection_visible(a);
        format_short_path(a->tracks[match_idx].path, a->search_info, sizeof(a->search_info));
        a->search_info_until = now_sec() + 6.0;
        snprintf(msg, msgn, "found: %.400s", a->search_info);
        return true;
    }

    if (strcasecmp(cmd, "preset") == 0) {
        if (!*rest) {
            snprintf(msg, msgn, "usage: /preset add|edit|load|remove <name>");
            return false;
        }

        char *sub = rest;
        char *args = sub;
        while (*args && !isspace((unsigned char)*args)) ++args;
        if (*args) {
            *args++ = '\0';
            args = trim_ws(args);
        }

        char path[PATH_MAX];
        char err[256];

        if (strcasecmp(sub, "add") == 0) {
            if (depth > 0) {
                snprintf(msg, msgn, "preset add cannot run inside a preset");
                return false;
            }
            if (!valid_preset_name(args)) {
                snprintf(msg, msgn, "invalid preset name");
                return false;
            }
            if (!preset_path(args, path, sizeof(path), err, sizeof(err))) {
                snprintf(msg, msgn, "%s", err);
                return false;
            }
            if (access(path, F_OK) == 0) {
                snprintf(msg, msgn, "preset '%s' already exists", args);
                return false;
            }

            snprintf(a->preset_name, sizeof(a->preset_name), "%s", args);
            a->cmd_stage = CMD_STAGE_PRESET_ADD;
            a->cmd_len = 0;
            a->cmd_input[0] = '\0';
            a->cmd_keep_open = true;
            snprintf(a->cmd_msg, sizeof(a->cmd_msg),
                     "commands for preset '%s' (comma separated), Enter saves", args);
            return true;
        }

        if (strcasecmp(sub, "edit") == 0) {
            if (depth > 0) {
                snprintf(msg, msgn, "preset edit cannot run inside a preset");
                return false;
            }
            if (!valid_preset_name(args)) {
                snprintf(msg, msgn, "invalid preset name");
                return false;
            }
            if (!preset_path(args, path, sizeof(path), err, sizeof(err))) {
                snprintf(msg, msgn, "%s", err);
                return false;
            }
            if (access(path, F_OK) != 0) {
                snprintf(msg, msgn, "preset '%s' does not exist", args);
                return false;
            }

            char content[CMD_MAX];
            if (!read_preset_file(path, content, sizeof(content), err, sizeof(err))) {
                snprintf(msg, msgn, "%s", err);
                return false;
            }

            snprintf(a->preset_name, sizeof(a->preset_name), "%s", args);
            snprintf(a->cmd_input, sizeof(a->cmd_input), "%s", content);
            a->cmd_len = strlen(a->cmd_input);
            a->cmd_stage = CMD_STAGE_PRESET_EDIT;
            a->cmd_keep_open = true;
            snprintf(a->cmd_msg, sizeof(a->cmd_msg),
                     "editing preset '%s', Enter saves", args);
            return true;
        }

        if (strcasecmp(sub, "load") == 0) {
            if (!valid_preset_name(args)) {
                snprintf(msg, msgn, "invalid preset name");
                return false;
            }
            return exec_preset_load(a, args, depth, msg, msgn);
        }

        if (strcasecmp(sub, "remove") == 0) {
            if (!valid_preset_name(args)) {
                snprintf(msg, msgn, "invalid preset name");
                return false;
            }
            if (!preset_path(args, path, sizeof(path), err, sizeof(err))) {
                snprintf(msg, msgn, "%s", err);
                return false;
            }
            if (access(path, F_OK) != 0) {
                snprintf(msg, msgn, "preset '%s' does not exist", args);
                return false;
            }
            if (unlink(path) != 0) {
                snprintf(msg, msgn, "cannot remove preset: %s", strerror(errno));
                return false;
            }
            snprintf(msg, msgn, "removed preset '%s'", args);
            return true;
        }

        snprintf(msg, msgn, "unknown preset command: %s", sub);
        return false;
    }

    if (*rest || !valid_preset_name(cmd)) {
        snprintf(msg, msgn, "unknown command: %s", cmd);
        return false;
    }
    return exec_preset_load(a, cmd, depth, msg, msgn);
}

typedef struct {
    const char *lhs;
    const char *rhs;
} HelpEntry;

static const char *help_banner[3] = {
    "▄████  █  ▄▀  █▄ ▄█  █▀▀█",
    "█      █▄▀    █ █ █  █▄▄█",
    "▀████  █  ▀▄  █   █  █   "
};

static const HelpEntry help_controls[] = {
    { "Up / Down",    "select track" },
    { "Enter",        "play selected" },
    { "Left / Right", "seek -/+10 seconds" },
    { "Space",        "pause / resume" },
    { "v / c",        "volume +1% / -1%" },
    { "r",            "toggle shuffle" },
    { "l",            "single-track loop" },
    { "n / p",        "next / prev track" },
    { "h",            "this help" },
    { "/",            "command line (Tab)" },
    { "q",            "quit" }
};

static const HelpEntry help_commands[] = {
    { "/folder + <path> [N]",  "add folder" },
    { "/folder - <path>",      "exclude dir" },
    { "/folder N",             "cwd depth 0-64" },
    { "/file - <pattern>",     "exclude files" },
    { "/search <query>",       "find in list" },
    { "/preset add <name>",    "create preset" },
    { "/preset edit <name>",   "edit preset" },
    { "/preset load <name>",   "load preset" },
    { "/preset remove <name>", "delete preset" },
    { "/<name>",               "run preset" }
};

enum HlStyle {
    HL_NONE = 0,
    HL_SLASH,
    HL_CMD_OK,
    HL_CMD_PARTIAL,
    HL_CMD_BAD,
    HL_SUBCMD,
    HL_ARG_OK,
    HL_ARG_WARN,
    HL_ARG_BAD
};

#define MAX_COMP_ITEMS 64

typedef struct {
    char insert[264];
    char label[264];
    char info[256];
} CompItem;

typedef struct {
    CompItem items[MAX_COMP_ITEMS];
    size_t count;
    size_t tok_offset;
} CompList;

static const char *hl_ansi(uint8_t style) {
    switch (style) {
        case HL_SLASH:       return "\x1b[2;36m";
        case HL_CMD_OK:      return "\x1b[1;36m";
        case HL_CMD_PARTIAL: return "\x1b[36m";
        case HL_CMD_BAD:     return "\x1b[1;31m";
        case HL_SUBCMD:      return "\x1b[1;33m";
        case HL_ARG_OK:      return "\x1b[32m";
        case HL_ARG_WARN:    return "\x1b[33m";
        case HL_ARG_BAD:     return "\x1b[31m";
        default:             return "";
    }
}

static void set_style_span(uint8_t *styles, size_t start, size_t len, uint8_t st) {
    if (!styles) return;
    for (size_t i = 0; i < len; ++i)
        styles[start + i] = st;
}

static int comp_item_cmp(const void *a, const void *b) {
    const CompItem *ca = a;
    const CompItem *cb = b;
    return strcasecmp(ca->label, cb->label);
}

static void comp_add_item_info(CompList *list, const char *insert,
                               const char *label, const char *info) {
    if (!list || list->count >= MAX_COMP_ITEMS) return;
    CompItem *it = &list->items[list->count];
    if (snprintf(it->insert, sizeof(it->insert), "%s", insert) >= (int)sizeof(it->insert))
        return;
    if (snprintf(it->label, sizeof(it->label), "%s", label) >= (int)sizeof(it->label))
        return;
    if (info && *info)
        snprintf(it->info, sizeof(it->info), "%s", info);
    else
        it->info[0] = '\0';
    ++list->count;
}

static void comp_add_item(CompList *list, const char *insert, const char *label) {
    comp_add_item_info(list, insert, label, NULL);
}

static bool preset_dir_ro(char *out, size_t n) {
    const char *home = getenv("HOME");
    if (!home || !*home) return false;
    int w = snprintf(out, n, "%s/.config/ckmp/presets", home);
    return w >= 0 && (size_t)w < n;
}

static bool preset_exists_ro(const char *name) {
    if (!valid_preset_name(name)) return false;
    char dir[PATH_MAX], path[PATH_MAX];
    if (!preset_dir_ro(dir, sizeof(dir))) return false;
    if (!join_path(dir, name, path, sizeof(path))) return false;
    struct stat st;
    return stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

static void collect_preset_matches(const char *prefix, size_t plen, size_t tok_offset,
                                   bool add_space, CompList *out) {
    if (!out) return;
    char dir[PATH_MAX];
    if (!preset_dir_ro(dir, sizeof(dir))) return;
    DIR *d = opendir(dir);
    if (!d) return;

    CompList *ci = calloc(1, sizeof(*ci));
    if (!ci) {
        closedir(d);
        return;
    }

    size_t start_count = out->count;
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0) continue;
        if (!valid_preset_name(de->d_name)) continue;

        char full[PATH_MAX];
        if (!join_path(dir, de->d_name, full, sizeof(full))) continue;
        struct stat st;
        if (stat(full, &st) != 0 || !S_ISREG(st.st_mode)) continue;

        if (plen > 0 && strncasecmp(de->d_name, prefix, plen) != 0) continue;

        char ins[264];
        if (snprintf(ins, sizeof(ins), add_space ? "%s " : "%s", de->d_name) >= (int)sizeof(ins))
            continue;

        if (plen == 0 || strncmp(de->d_name, prefix, plen) == 0) {
            comp_add_item(out, ins, de->d_name);
        } else {
            comp_add_item(ci, ins, de->d_name);
        }
    }
    closedir(d);

    if (out->count == start_count && ci->count > 0) {
        for (size_t i = 0; i < ci->count; ++i)
            comp_add_item(out, ci->items[i].insert, ci->items[i].label);
    }
    free(ci);

    if (out->count > start_count) {
        out->tok_offset = tok_offset;
        if (out->count - start_count > 1)
            qsort(out->items + start_count, out->count - start_count,
                  sizeof(out->items[0]), comp_item_cmp);
    }
}

static void collect_dir_matches(const App *a, const char *raw_path, size_t arg_start,
                                bool skip_excluded, CompList *out, size_t *prefix_offset_out) {
    if (!out || !raw_path) return;
    if (strcmp(raw_path, "~") == 0) {
        out->tok_offset = arg_start;
        if (prefix_offset_out) *prefix_offset_out = 0;
        comp_add_item(out, "~/", "~/");
        return;
    }

    char dir_part[PATH_MAX];
    const char *prefix = raw_path;
    size_t tok_off = arg_start;
    const char *slash = strrchr(raw_path, '/');
    if (slash) {
        size_t dlen = (size_t)(slash - raw_path) + 1;
        if (dlen >= sizeof(dir_part)) return;
        memcpy(dir_part, raw_path, dlen);
        dir_part[dlen] = '\0';
        prefix = slash + 1;
        tok_off = arg_start + dlen;
    } else {
        snprintf(dir_part, sizeof(dir_part), ".");
    }
    if (prefix_offset_out) *prefix_offset_out = tok_off - arg_start;

    char expanded[PATH_MAX], scan_dir[PATH_MAX];
    if (!expand_tilde(dir_part, expanded, sizeof(expanded))) return;
    if (!normalize_path(expanded, scan_dir, sizeof(scan_dir))) return;

    DIR *d = opendir(scan_dir);
    if (!d) return;

    CompList *ci = calloc(1, sizeof(*ci));
    if (!ci) {
        closedir(d);
        return;
    }

    size_t plen = strlen(prefix);
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0) continue;
        if (de->d_name[0] == '.' && prefix[0] != '.') continue;
        if (plen > 0 && strncasecmp(de->d_name, prefix, plen) != 0) continue;

        char full[PATH_MAX];
        if (!join_path(scan_dir, de->d_name, full, sizeof(full))) continue;

        struct stat st;
        if (stat(full, &st) != 0 || !S_ISDIR(st.st_mode)) continue;

        if (skip_excluded) {
            char canon[PATH_MAX];
            if (realpath(full, canon) && dir_excluded(a, canon)) continue;
            if (dir_excluded(a, full)) continue;
        }

        char lbl[264];
        if (snprintf(lbl, sizeof(lbl), "%s/", de->d_name) >= (int)sizeof(lbl)) continue;

        if (plen == 0 || strncmp(de->d_name, prefix, plen) == 0) {
            comp_add_item(out, lbl, lbl);
        } else {
            comp_add_item(ci, lbl, lbl);
        }
        if (out->count >= MAX_COMP_ITEMS) break;
    }
    closedir(d);

    if (out->count == 0 && ci->count > 0) {
        for (size_t i = 0; i < ci->count; ++i)
            comp_add_item(out, ci->items[i].insert, ci->items[i].label);
    }
    free(ci);

    if (out->count > 0) {
        out->tok_offset = tok_off;
        if (out->count > 1)
            qsort(out->items, out->count, sizeof(out->items[0]), comp_item_cmp);
    }
}

static void ghost_from_match(const char *typed, const char *label,
                             char *ghost, size_t ghost_n) {
    if (!ghost || ghost_n == 0) return;
    ghost[0] = '\0';
    if (!typed || !label) return;
    size_t tlen = strlen(typed);
    size_t llen = strlen(label);
    if (llen > tlen && strncasecmp(label, typed, tlen) == 0)
        snprintf(ghost, ghost_n, "%s", label + tlen);
}

static void format_comp_hint(const CompList *comp, char *hint, size_t hint_n) {
    if (!comp || comp->count == 0 || !hint || hint_n == 0) return;
    if (comp->count == 1) {
        snprintf(hint, hint_n, "Tab: %s", comp->items[0].label);
        return;
    }
    int pos = snprintf(hint, hint_n, "Tab: %s  (", comp->items[0].label);
    if (pos < 0 || (size_t)pos >= hint_n) return;
    for (size_t i = 0; i < comp->count && i < 6; ++i) {
        int w = snprintf(hint + pos, hint_n - (size_t)pos, "%s%s",
                         i > 0 ? ", " : "", comp->items[i].label);
        if (w < 0 || (size_t)(pos + w) >= hint_n - 4) {
            snprintf(hint + pos, hint_n - (size_t)pos, "...");
            return;
        }
        pos += w;
    }
    snprintf(hint + pos, hint_n - (size_t)pos, comp->count > 6 ? ", ...)" : ")");
}

static void analyze_segment(const App *a, const char *seg, size_t seg_start,
                            size_t seg_len, bool is_last, uint8_t *styles,
                            CompList *comp, char *ghost, size_t ghost_n,
                            char *hint, size_t hint_n) {
    static const char *builtins[] = { "folder", "file", "preset", "search" };
    static const char *preset_subs[] = { "add", "edit", "load", "remove" };

    size_t pos = 0;
    while (pos < seg_len && isspace((unsigned char)seg[pos])) ++pos;
    if (pos < seg_len && seg[pos] == '/') {
        set_style_span(styles, seg_start + pos, 1, HL_SLASH);
        ++pos;
        while (pos < seg_len && isspace((unsigned char)seg[pos])) ++pos;
    }

    size_t cmd_start = pos;
    while (pos < seg_len && !isspace((unsigned char)seg[pos])) ++pos;
    size_t cmd_end = pos;
    if (cmd_start == cmd_end) return;

    size_t cmd_len = cmd_end - cmd_start;
    if (cmd_len >= 128) {
        set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_BAD);
        if (is_last && hint && hint_n) snprintf(hint, hint_n, "command is too long");
        return;
    }
    char cmd[128];
    memcpy(cmd, seg + cmd_start, cmd_len);
    cmd[cmd_len] = '\0';

    bool has_after = cmd_end < seg_len;
    if (!has_after) {
        for (size_t i = 0; i < sizeof(builtins) / sizeof(builtins[0]); ++i) {
            if (strcasecmp(cmd, builtins[i]) == 0) {
                set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_OK);
                if (is_last && hint && hint_n) {
                    if (i == 0) snprintf(hint, hint_n, "/folder + <path> [N] | - <path> | N (0-64)");
                    else if (i == 1) snprintf(hint, hint_n, "/file - <pattern>");
                    else if (i == 2) snprintf(hint, hint_n, "/preset add|edit|load|remove <name>");
                    else snprintf(hint, hint_n, "/search <query> (locate track)");
                }
                return;
            }
        }
        if (preset_exists_ro(cmd)) {
            set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_OK);
            if (is_last && hint && hint_n) snprintf(hint, hint_n, "Enter loads preset '%s'", cmd);
            return;
        }

        if (is_last && comp) {
            comp->tok_offset = seg_start + cmd_start;
            for (size_t i = 0; i < sizeof(builtins) / sizeof(builtins[0]); ++i) {
                if (strncasecmp(builtins[i], cmd, cmd_len) == 0) {
                    char ins[32];
                    snprintf(ins, sizeof(ins), "%s ", builtins[i]);
                    comp_add_item(comp, ins, builtins[i]);
                }
            }
            collect_preset_matches(cmd, cmd_len, seg_start + cmd_start, false, comp);
            if (comp->count > 0) {
                set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_PARTIAL);
                ghost_from_match(cmd, comp->items[0].label, ghost, ghost_n);
                format_comp_hint(comp, hint, hint_n);
                return;
            }
        }

        set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_BAD);
        if (is_last && hint && hint_n) snprintf(hint, hint_n, "unknown command: %s", cmd);
        return;
    }

    size_t trim_end = seg_len;
    while (trim_end > cmd_end && isspace((unsigned char)seg[trim_end - 1])) --trim_end;

    size_t arg_pos = cmd_end;
    while (arg_pos < seg_len && isspace((unsigned char)seg[arg_pos])) ++arg_pos;

    if (strcasecmp(cmd, "folder") == 0) {
        set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_OK);
        if (arg_pos >= seg_len) {
            if (is_last && comp) {
                comp->tok_offset = seg_start + arg_pos;
                comp_add_item(comp, "+ ", "+");
                comp_add_item(comp, "- ", "-");
                if (hint && hint_n) snprintf(hint, hint_n, "+ <path> [N] | - <path> | N (0-64)");
            }
            return;
        }

        bool is_op = (seg[arg_pos] == '+' || seg[arg_pos] == '-') &&
                     (arg_pos + 1 == seg_len || isspace((unsigned char)seg[arg_pos + 1]));
        if (is_op) {
            char kind = seg[arg_pos];
            set_style_span(styles, seg_start + arg_pos, 1, HL_SUBCMD);

            size_t p_start = arg_pos + 1;
            while (p_start < seg_len && isspace((unsigned char)seg[p_start])) ++p_start;
            if (p_start >= seg_len) {
                if (p_start > arg_pos + 1 && is_last && comp) {
                    collect_dir_matches(a, "", seg_start + p_start, kind == '+', comp, NULL);
                    if (comp->count > 0) {
                        ghost_from_match("", comp->items[0].label, ghost, ghost_n);
                        format_comp_hint(comp, hint, hint_n);
                        return;
                    }
                }
                if (is_last && hint && hint_n) snprintf(hint, hint_n, "enter folder path");
                return;
            }

            size_t raw_len = seg_len - p_start;
            size_t tlen = trim_end > p_start ? trim_end - p_start : 0;
            if (raw_len >= PATH_MAX) {
                set_style_span(styles, seg_start + p_start, raw_len, HL_ARG_BAD);
                if (is_last && hint && hint_n) snprintf(hint, hint_n, "path too long");
                return;
            }

            char raw_path[PATH_MAX], trim_path[PATH_MAX];
            memcpy(raw_path, seg + p_start, raw_len);
            raw_path[raw_len] = '\0';

            size_t path_len = tlen;
            size_t depth_start = 0, depth_len = 0;
            int add_depth = 0;
            bool bad_depth = false;
            if (kind == '+' && tlen > 0) {
                split_folder_add_arg(raw_path, tlen, &path_len,
                                     &depth_start, &depth_len,
                                     &add_depth, &bad_depth);
            }

            memcpy(trim_path, seg + p_start, path_len);
            trim_path[path_len] = '\0';

            size_t prefix_off = 0;
            if (is_last && comp && depth_len == 0) {
                collect_dir_matches(a, raw_path, seg_start + p_start, kind == '+',
                                    comp, &prefix_off);
                if (comp->count > 0) {
                    ghost_from_match(raw_path + prefix_off, comp->items[0].label,
                                     ghost, ghost_n);
                    format_comp_hint(comp, hint, hint_n);
                }
            }

            uint8_t st_col = HL_ARG_BAD;
            char exp[PATH_MAX], norm[PATH_MAX];
            struct stat st;
            if (path_len > 0 && expand_tilde(trim_path, exp, sizeof(exp)) &&
                normalize_path(exp, norm, sizeof(norm)) && stat(norm, &st) == 0) {
                if (S_ISDIR(st.st_mode)) {
                    char canon[PATH_MAX];
                    if (kind == '+' &&
                        ((realpath(norm, canon) && dir_excluded(a, canon)) ||
                         dir_excluded(a, norm))) {
                        st_col = HL_ARG_BAD;
                        if (is_last && hint && hint_n)
                            snprintf(hint, hint_n, "folder is excluded");
                    } else {
                        st_col = HL_ARG_OK;
                    }
                } else {
                    st_col = HL_ARG_BAD;
                    if (is_last && hint && hint_n) snprintf(hint, hint_n, "not a folder");
                }
            } else if (is_last && comp && comp->count > 0) {
                st_col = HL_ARG_WARN;
            } else if (kind == '-') {
                st_col = HL_ARG_WARN;
            } else if (is_last && hint && hint_n && !hint[0]) {
                snprintf(hint, hint_n, "folder not found");
            }
            set_style_span(styles, seg_start + p_start,
                           path_len > 0 ? path_len : raw_len, st_col);

            if (depth_len > 0) {
                set_style_span(styles, seg_start + p_start + depth_start,
                               depth_len, bad_depth ? HL_ARG_BAD : HL_ARG_OK);
                if (is_last && hint && hint_n && !hint[0]) {
                    if (bad_depth)
                        snprintf(hint, hint_n, "invalid scan depth");
                    else
                        snprintf(hint, hint_n, "add folder (scan depth %d)", add_depth);
                }
            } else if (kind == '+' && st_col == HL_ARG_OK && is_last && hint && hint_n && !hint[0]) {
                snprintf(hint, hint_n, "add folder (depth 0; append N for subfolders)");
            }
            return;
        }

        bool all_digits = trim_end > arg_pos;
        for (size_t i = arg_pos; i < trim_end; ++i) {
            if (!isdigit((unsigned char)seg[i])) {
                all_digits = false;
                break;
            }
        }
        set_style_span(styles, seg_start + arg_pos, trim_end - arg_pos,
                       all_digits ? HL_ARG_OK : HL_ARG_BAD);
        if (is_last && hint && hint_n) {
            snprintf(hint, hint_n, all_digits
                     ? "scan depth (0-%d)"
                     : "expected + <path>, - <path>, or depth N",
                     MAX_SCAN_DEPTH);
        }
        return;
    }

    if (strcasecmp(cmd, "file") == 0) {
        set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_OK);
        if (arg_pos >= seg_len) {
            if (is_last && comp) {
                comp->tok_offset = seg_start + arg_pos;
                comp_add_item(comp, "- ", "-");
                if (ghost && ghost_n) snprintf(ghost, ghost_n, "- ");
                if (hint && hint_n) snprintf(hint, hint_n, "/file - <pattern>");
            }
            return;
        }
        if (seg[arg_pos] == '-' &&
            (arg_pos + 1 == seg_len || isspace((unsigned char)seg[arg_pos + 1]))) {
            set_style_span(styles, seg_start + arg_pos, 1, HL_SUBCMD);
            size_t pat_start = arg_pos + 1;
            while (pat_start < trim_end && isspace((unsigned char)seg[pat_start])) ++pat_start;
            if (pat_start < trim_end)
                set_style_span(styles, seg_start + pat_start, trim_end - pat_start, HL_ARG_OK);
            if (is_last && hint && hint_n)
                snprintf(hint, hint_n, "shell pattern on filename (e.g. ball*)");
        } else {
            set_style_span(styles, seg_start + arg_pos, trim_end - arg_pos, HL_ARG_BAD);
            if (is_last && hint && hint_n) snprintf(hint, hint_n, "usage: /file - <pattern>");
        }
        return;
    }

    if (strcasecmp(cmd, "search") == 0) {
        set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_OK);
        if (arg_pos >= trim_end) {
            if (is_last && hint && hint_n)
                snprintf(hint, hint_n, "type track name or path to locate");
            return;
        }
        size_t qlen = trim_end - arg_pos;
        if (qlen >= CMD_MAX) {
            set_style_span(styles, seg_start + arg_pos, qlen, HL_ARG_BAD);
            return;
        }
        char query[CMD_MAX];
        memcpy(query, seg + arg_pos, qlen);
        query[qlen] = '\0';

        size_t matches[MAX_COMP_ITEMS];
        size_t nmatches = search_tracks_collect(a, query, matches, MAX_COMP_ITEMS);
        if (nmatches == 0) {
            set_style_span(styles, seg_start + arg_pos, qlen, HL_ARG_BAD);
            if (is_last && hint && hint_n)
                snprintf(hint, hint_n, "no track matching '%.200s'", query);
            return;
        }

        set_style_span(styles, seg_start + arg_pos, qlen, HL_ARG_OK);
        if (is_last) {
            char sp[PATH_MAX];
            if (comp) {
                comp->tok_offset = seg_start + arg_pos;
                for (size_t k = 0; k < nmatches && k < MAX_COMP_ITEMS; ++k) {
                    format_short_path(a->tracks[matches[k]].path, sp, sizeof(sp));
                    comp_add_item_info(comp, a->tracks[matches[k]].name,
                                       a->tracks[matches[k]].name, sp);
                }
            }
            if (strncasecmp(a->tracks[matches[0]].name, query, qlen) == 0)
                ghost_from_match(query, a->tracks[matches[0]].name, ghost, ghost_n);
            if (hint && hint_n) {
                format_short_path(a->tracks[matches[0]].path, sp, sizeof(sp));
                snprintf(hint, hint_n, "[1/%zu] %.220s", nmatches, sp);
            }
        }
        return;
    }

    if (strcasecmp(cmd, "preset") == 0) {
        set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_OK);
        if (arg_pos >= seg_len) {
            if (is_last && comp) {
                comp->tok_offset = seg_start + arg_pos;
                for (size_t i = 0; i < sizeof(preset_subs) / sizeof(preset_subs[0]); ++i) {
                    char ins[16];
                    snprintf(ins, sizeof(ins), "%s ", preset_subs[i]);
                    comp_add_item(comp, ins, preset_subs[i]);
                }
                if (hint && hint_n) snprintf(hint, hint_n, "add | edit | load | remove <name>");
            }
            return;
        }

        size_t sub_end = arg_pos;
        while (sub_end < seg_len && !isspace((unsigned char)seg[sub_end])) ++sub_end;
        size_t sub_len = sub_end - arg_pos;
        char sub[32];
        if (sub_len >= sizeof(sub)) {
            set_style_span(styles, seg_start + arg_pos, sub_len, HL_ARG_BAD);
            return;
        }
        memcpy(sub, seg + arg_pos, sub_len);
        sub[sub_len] = '\0';

        if (sub_end >= seg_len) {
            for (size_t i = 0; i < sizeof(preset_subs) / sizeof(preset_subs[0]); ++i) {
                if (strcasecmp(sub, preset_subs[i]) == 0) {
                    set_style_span(styles, seg_start + arg_pos, sub_len, HL_SUBCMD);
                    if (is_last && hint && hint_n)
                        snprintf(hint, hint_n, "/preset %s <name>", preset_subs[i]);
                    return;
                }
            }
            if (is_last && comp) {
                comp->tok_offset = seg_start + arg_pos;
                for (size_t i = 0; i < sizeof(preset_subs) / sizeof(preset_subs[0]); ++i) {
                    if (strncasecmp(preset_subs[i], sub, sub_len) == 0) {
                        char ins[16];
                        snprintf(ins, sizeof(ins), "%s ", preset_subs[i]);
                        comp_add_item(comp, ins, preset_subs[i]);
                    }
                }
                if (comp->count > 0) {
                    set_style_span(styles, seg_start + arg_pos, sub_len, HL_CMD_PARTIAL);
                    ghost_from_match(sub, comp->items[0].label, ghost, ghost_n);
                    format_comp_hint(comp, hint, hint_n);
                    return;
                }
            }
            set_style_span(styles, seg_start + arg_pos, sub_len, HL_ARG_BAD);
            if (is_last && hint && hint_n)
                snprintf(hint, hint_n, "unknown preset command: %s", sub);
            return;
        }

        bool valid_sub = false;
        for (size_t i = 0; i < sizeof(preset_subs) / sizeof(preset_subs[0]); ++i) {
            if (strcasecmp(sub, preset_subs[i]) == 0) {
                valid_sub = true;
                break;
            }
        }
        if (!valid_sub) {
            set_style_span(styles, seg_start + arg_pos, sub_len, HL_ARG_BAD);
            if (is_last && hint && hint_n)
                snprintf(hint, hint_n, "unknown preset command: %s", sub);
            return;
        }

        set_style_span(styles, seg_start + arg_pos, sub_len, HL_SUBCMD);
        size_t name_start = sub_end;
        while (name_start < seg_len && isspace((unsigned char)seg[name_start])) ++name_start;
        if (name_start >= trim_end) {
            if (is_last && comp && strcasecmp(sub, "add") != 0) {
                collect_preset_matches("", 0, seg_start + name_start, false, comp);
                if (comp->count > 0) {
                    ghost_from_match("", comp->items[0].label, ghost, ghost_n);
                    format_comp_hint(comp, hint, hint_n);
                }
            }
            return;
        }

        size_t nlen = trim_end - name_start;
        char pname[128];
        if (nlen >= sizeof(pname)) {
            set_style_span(styles, seg_start + name_start, nlen, HL_ARG_BAD);
            return;
        }
        memcpy(pname, seg + name_start, nlen);
        pname[nlen] = '\0';

        if (!valid_preset_name(pname)) {
            set_style_span(styles, seg_start + name_start, nlen, HL_ARG_BAD);
            if (is_last && hint && hint_n)
                snprintf(hint, hint_n, "invalid preset name (A-Z, a-z, 0-9, -, _)");
            return;
        }

        bool exists = preset_exists_ro(pname);
        if (strcasecmp(sub, "add") == 0) {
            set_style_span(styles, seg_start + name_start, nlen,
                           exists ? HL_ARG_BAD : HL_ARG_OK);
            if (is_last && exists && hint && hint_n)
                snprintf(hint, hint_n, "preset '%s' already exists", pname);
        } else if (exists) {
            set_style_span(styles, seg_start + name_start, nlen, HL_ARG_OK);
        } else {
            if (is_last && comp) {
                collect_preset_matches(pname, nlen, seg_start + name_start, false, comp);
                if (comp->count > 0) {
                    set_style_span(styles, seg_start + name_start, nlen, HL_ARG_WARN);
                    ghost_from_match(pname, comp->items[0].label, ghost, ghost_n);
                    format_comp_hint(comp, hint, hint_n);
                    return;
                }
            }
            set_style_span(styles, seg_start + name_start, nlen, HL_ARG_BAD);
            if (is_last && hint && hint_n)
                snprintf(hint, hint_n, "preset '%s' does not exist", pname);
        }
        return;
    }

    if (cmd_end == trim_end && preset_exists_ro(cmd)) {
        set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_OK);
        if (is_last && hint && hint_n) snprintf(hint, hint_n, "Enter loads preset '%s'", cmd);
    } else {
        set_style_span(styles, seg_start + cmd_start, cmd_len, HL_CMD_BAD);
        if (is_last && hint && hint_n) snprintf(hint, hint_n, "unknown command: %s", cmd);
    }
}

static void analyze_command_line(const App *a, const char *input, size_t len,
                                 uint8_t *styles, CompList *comp,
                                 char *ghost, size_t ghost_n,
                                 char *hint, size_t hint_n) {
    if (styles && len > 0) memset(styles, HL_NONE, len);
    if (ghost && ghost_n) ghost[0] = '\0';
    if (hint && hint_n) hint[0] = '\0';

    CompList *owned_comp = NULL;
    if (!comp) {
        owned_comp = calloc(1, sizeof(*owned_comp));
        comp = owned_comp;
    } else {
        memset(comp, 0, sizeof(*comp));
    }

    if (a->cmd_stage == CMD_STAGE_PRESET_ADD || a->cmd_stage == CMD_STAGE_PRESET_EDIT) {
        size_t seg_start = 0;
        for (size_t i = 0; i <= len; ++i) {
            if (i == len || input[i] == ',') {
                if (i < len) set_style_span(styles, i, 1, HL_SLASH);
                analyze_segment(a, input + seg_start, seg_start, i - seg_start,
                                i == len, styles, comp, ghost, ghost_n, hint, hint_n);
                seg_start = i + 1;
            }
        }
        free(owned_comp);
        return;
    }

    analyze_segment(a, input, 0, len, true, styles, comp, ghost, ghost_n, hint, hint_n);
    free(owned_comp);
}

static void apply_tab_completion(App *a) {
    CompList *comp = calloc(1, sizeof(*comp));
    if (!comp) return;

    if (a->comp_active) {
        analyze_command_line(a, a->comp_base, a->comp_base_len,
                             NULL, comp, NULL, 0, NULL, 0);
        if (comp->count > 1) {
            a->comp_index = (a->comp_index + 1) % (int)comp->count;
            const char *ins = comp->items[a->comp_index].insert;
            size_t ilen = strlen(ins);
            if (comp->tok_offset + ilen < sizeof(a->cmd_input)) {
                memcpy(a->cmd_input, a->comp_base, comp->tok_offset);
                memcpy(a->cmd_input + comp->tok_offset, ins, ilen + 1);
                a->cmd_len = comp->tok_offset + ilen;
            }
            free(comp);
            return;
        }
        a->comp_active = false;
    }

    analyze_command_line(a, a->cmd_input, a->cmd_len,
                         NULL, comp, NULL, 0, NULL, 0);
    if (comp->count == 0) {
        free(comp);
        return;
    }

    const char *ins = comp->items[0].insert;
    size_t ilen = strlen(ins);
    if (comp->tok_offset + ilen < sizeof(a->cmd_input)) {
        memcpy(a->comp_base, a->cmd_input, a->cmd_len + 1);
        a->comp_base_len = a->cmd_len;
        a->comp_index = 0;
        a->comp_active = comp->count > 1;
        memcpy(a->cmd_input + comp->tok_offset, ins, ilen + 1);
        a->cmd_len = comp->tok_offset + ilen;
    }
    free(comp);
}

static void popup_rect(App *a, int want_w, int want_h,
                       int *row, int *col, int *w, int *h) {
    int maxw = a->cols - 2;
    if (maxw < 4) maxw = a->cols;
    int maxh = a->rows - 2;
    if (maxh < 3) maxh = a->rows;

    int ww = want_w;
    if (ww > maxw) ww = maxw;
    if (ww < 4) ww = 4;
    if (ww > a->cols) ww = a->cols;

    int hh = want_h;
    if (hh > maxh) hh = maxh;
    if (hh < 3) hh = 3;
    if (hh > a->rows) hh = a->rows;

    *w = ww;
    *h = hh;
    *row = (a->rows - hh) / 2 + 1;
    *col = (a->cols - ww) / 2 + 1;
    if (*row < 1) *row = 1;
    if (*col < 1) *col = 1;
}

static void print_fitted_nopad(const char *s, int width) {
    if (!s || width <= 0) return;
    int cells = text_cells(s);
    if (cells <= width) {
        write_sanitized(s, strlen(s));
        return;
    }
    if (width == 1) {
        fputs("…", stdout);
        return;
    }
    size_t n = utf8_fit_prefix(s, width - 1, NULL);
    write_sanitized(s, n);
    fputs("…", stdout);
}

static void draw_box(int row, int col, int w, int h) {
    if (w < 2 || h < 2) return;

    move_to(row, col);
    fputs("\x1b[36m╭", stdout);
    for (int i = 0; i < w - 2; ++i) fputs("─", stdout);
    fputs("╮\x1b[0m", stdout);

    for (int r = 1; r < h - 1; ++r) {
        move_to(row + r, col);
        fputs("\x1b[36m│\x1b[0m", stdout);
        spaces(w - 2);
        fputs("\x1b[36m│\x1b[0m", stdout);
    }

    move_to(row + h - 1, col);
    fputs("\x1b[36m╰", stdout);
    for (int i = 0; i < w - 2; ++i) fputs("─", stdout);
    fputs("╯\x1b[0m", stdout);
}

static void print_help_entry(int row, int col, int width, int key_w,
                             const HelpEntry *e, const char *key_color) {
    if (width <= 0 || !e) return;
    move_to(row, col);
    int kcells = text_cells(e->lhs);
    fputs(key_color, stdout);
    if (kcells >= width) {
        print_fitted_nopad(e->lhs, width);
        fputs("\x1b[0m", stdout);
        return;
    }
    fputs(e->lhs, stdout);
    fputs("\x1b[0m", stdout);
    int pad = (kcells < key_w) ? (key_w - kcells) : 1;
    if (kcells + pad >= width) return;
    spaces(pad);
    print_fitted_nopad(e->rhs, width - kcells - pad);
}

static void draw_hrule(int row, int col, int w) {
    if (w <= 0) return;
    move_to(row, col);
    fputs("\x1b[2m", stdout);
    for (int i = 0; i < w; ++i) fputs("─", stdout);
    fputs("\x1b[0m", stdout);
}

static void draw_help_popup(App *a) {
    int nctrl = (int)(sizeof(help_controls) / sizeof(help_controls[0]));
    int ncmd = (int)(sizeof(help_commands) / sizeof(help_commands[0]));
    int body_rows = nctrl > ncmd ? nctrl : ncmd;
    bool two_col = a->cols >= 70;
    int want_h = two_col ? (body_rows + 10) : (nctrl + ncmd + 8);
    int want_w = 78;

    int row, col, w, h;
    popup_rect(a, want_w, want_h, &row, &col, &w, &h);
    draw_box(row, col, w, h);
    if (w <= 4 || h <= 2) {
        fflush(stdout);
        return;
    }

    int inner = w - 4;
    int cur = row + 1;
    int bottom = row + h - 2;
    two_col = (w >= 68);

    if (w >= 34 && cur + 10 <= bottom) {
        fputs("\x1b[1;36m", stdout);
        for (int i = 0; i < 3 && cur <= bottom; ++i, ++cur)
            draw_centered(cur, col + 2, inner, help_banner[i]);
        fputs("\x1b[0m", stdout);
        if (cur <= bottom) {
            fputs("\x1b[1m", stdout);
            draw_centered(cur++, col + 2, inner, "C Kitty Music Player");
            fputs("\x1b[0m", stdout);
        }
    } else if (cur <= bottom) {
        fputs("\x1b[1;36m", stdout);
        draw_centered(cur++, col + 2, inner, "ckmp - C Kitty Music Player");
        fputs("\x1b[0m", stdout);
    }

    if (cur <= bottom)
        draw_hrule(cur++, col + 2, inner);

    /* Reserve bottom divider + footer when there is room. */
    int body_end = bottom;
    if (body_end - cur >= 3) body_end -= 2;

    if (two_col) {
        int lw = (inner - 3) / 2;
        if (lw > 34) lw = 34;
        int rw = inner - lw - 3;
        int rcol = col + 2 + lw + 3;

        if (cur <= body_end) {
            move_to(cur, col + 2);
            fputs("\x1b[1;33m", stdout);
            print_fitted_nopad("CONTROLS", lw);
            fputs("\x1b[0m", stdout);
            move_to(cur, col + 2 + lw + 1);
            fputs("\x1b[2m│\x1b[0m", stdout);
            move_to(cur, rcol);
            fputs("\x1b[1;33m", stdout);
            print_fitted_nopad("COMMANDS", rw);
            fputs("\x1b[0m", stdout);
            ++cur;
        }

        for (int i = 0; i < body_rows && cur <= body_end; ++i, ++cur) {
            if (i < nctrl)
                print_help_entry(cur, col + 2, lw, 14, &help_controls[i], "\x1b[1;36m");
            move_to(cur, col + 2 + lw + 1);
            fputs("\x1b[2m│\x1b[0m", stdout);
            if (i < ncmd)
                print_help_entry(cur, rcol, rw, 22, &help_commands[i], "\x1b[36m");
        }
    } else {
        if (cur <= body_end) {
            move_to(cur++, col + 2);
            fputs("\x1b[1;33m", stdout);
            print_fitted_nopad("CONTROLS", inner);
            fputs("\x1b[0m", stdout);
        }
        for (int i = 0; i < nctrl && cur <= body_end; ++i, ++cur)
            print_help_entry(cur, col + 2, inner, 14, &help_controls[i], "\x1b[1;36m");
        if (cur <= body_end) {
            move_to(cur++, col + 2);
            fputs("\x1b[1;33m", stdout);
            print_fitted_nopad("COMMANDS", inner);
            fputs("\x1b[0m", stdout);
        }
        for (int i = 0; i < ncmd && cur <= body_end; ++i, ++cur)
            print_help_entry(cur, col + 2, inner, 22, &help_commands[i], "\x1b[36m");
    }

    if (bottom - body_end >= 2) {
        draw_hrule(bottom - 1, col + 2, inner);
        fputs("\x1b[2m", stdout);
        draw_centered(bottom, col + 2, inner, "press any key or Esc to close");
        fputs("\x1b[0m", stdout);
    } else if (cur <= bottom) {
        fputs("\x1b[2m", stdout);
        draw_centered(bottom, col + 2, inner, "press any key or Esc to close");
        fputs("\x1b[0m", stdout);
    }
    fflush(stdout);
}

static void print_styled_slice(const char *s, const uint8_t *styles,
                               size_t start, size_t end) {
    uint8_t cur = HL_NONE;
    size_t run = start;
    for (size_t i = start; i <= end; ++i) {
        uint8_t st = (i < end && styles) ? styles[i] : HL_NONE;
        if (i == end || st != cur) {
            if (i > run) write_sanitized(s + run, i - run);
            run = i;
            if (i < end && st != cur) {
                if (cur != HL_NONE) fputs("\x1b[0m", stdout);
                if (st != HL_NONE) fputs(hl_ansi(st), stdout);
                cur = st;
            }
        }
    }
    if (cur != HL_NONE) fputs("\x1b[0m", stdout);
}

static void draw_command_popup(App *a) {
    int row, col, w, h;
    popup_rect(a, 76, 4, &row, &col, &w, &h);
    draw_box(row, col, w, h);
    if (h < 3 || w <= 4) {
        fflush(stdout);
        return;
    }

    int inner = w - 4;
    move_to(row + 1, col + 2);
    if (inner <= 2) {
        print_fitted(a->cmd_input, inner);
        fflush(stdout);
        return;
    }

    uint8_t styles[CMD_MAX];
    char ghost[264];
    char hint[256];
    analyze_command_line(a, a->cmd_input, a->cmd_len, styles, NULL,
                         ghost, sizeof(ghost), hint, sizeof(hint));

    if (a->comp_active) {
        CompList *ccomp = calloc(1, sizeof(*ccomp));
        if (ccomp) {
            analyze_command_line(a, a->comp_base, a->comp_base_len,
                                 NULL, ccomp, NULL, 0, NULL, 0);
            if (ccomp->count > 1) {
                ghost[0] = '\0';
                if (ccomp->items[a->comp_index].info[0]) {
                    snprintf(hint, sizeof(hint), "Tab (%d/%zu): %s",
                             a->comp_index + 1, ccomp->count,
                             ccomp->items[a->comp_index].info);
                } else {
                    int pos = snprintf(hint, sizeof(hint), "Tab (%d/%zu): ",
                                       a->comp_index + 1, ccomp->count);
                    for (size_t i = 0; i < ccomp->count && i < 6 && pos > 0 && (size_t)pos < sizeof(hint); ++i) {
                        const char *sep = i > 0 ? "  " : "";
                        int ww = (int)i == a->comp_index
                            ? snprintf(hint + pos, sizeof(hint) - (size_t)pos, "%s[%s]", sep, ccomp->items[i].label)
                            : snprintf(hint + pos, sizeof(hint) - (size_t)pos, "%s%s", sep, ccomp->items[i].label);
                        if (ww < 0 || (size_t)(pos + ww) >= sizeof(hint)) break;
                        pos += ww;
                    }
                }
            }
            free(ccomp);
        }
    }

    fputs("\x1b[1m>\x1b[0m ", stdout);
    int avail = inner - 2;
    int cells = text_cells(a->cmd_input);
    int g0_cells = 0;
    size_t g0 = ghost[0] ? utf8_cluster_bytes(ghost, &g0_cells) : 0;
    if (g0_cells <= 0) g0_cells = 1;

    if (cells < avail) {
        print_styled_slice(a->cmd_input, styles, 0, a->cmd_len);
        int rem = avail - cells;
        if (g0 == 0 || g0_cells > rem) {
            fputs("\x1b[7m \x1b[0m", stdout);
        } else {
            fputs("\x1b[7m", stdout);
            write_sanitized(ghost, g0);
            fputs("\x1b[0m", stdout);
            if (rem > g0_cells && ghost[g0] != '\0') {
                fputs("\x1b[2m", stdout);
                print_fitted_nopad(ghost + g0, rem - g0_cells);
                fputs("\x1b[0m", stdout);
            }
        }
    } else if (avail >= 2) {
        int cur_w = (g0 > 0 && g0_cells < avail) ? g0_cells : 1;
        fputs("…", stdout);
        size_t start = utf8_tail_offset(a->cmd_input, a->cmd_len, avail - 1 - cur_w);
        print_styled_slice(a->cmd_input, styles, start, a->cmd_len);
        if (g0 > 0 && g0_cells <= cur_w) {
            fputs("\x1b[7m", stdout);
            write_sanitized(ghost, g0);
            fputs("\x1b[0m", stdout);
        } else {
            fputs("\x1b[7m \x1b[0m", stdout);
        }
    } else {
        fputs("\x1b[7m \x1b[0m", stdout);
    }

    if (h >= 4) {
        move_to(row + 2, col + 2);
        const char *msg_show = a->cmd_msg[0] ? a->cmd_msg : hint;
        if (!msg_show[0]) {
            msg_show = (a->cmd_stage == CMD_STAGE_PRESET_ADD ||
                        a->cmd_stage == CMD_STAGE_PRESET_EDIT)
                ? "comma separated commands, Enter saves, Tab completes"
                : "Enter runs, Esc cancels, Tab completes";
        }
        fputs(a->cmd_is_err ? "\x1b[31m" : "\x1b[2m", stdout);
        print_fitted(msg_show, w - 4);
        fputs("\x1b[0m", stdout);
    }
    fflush(stdout);
}

static void draw_popup(App *a) {
    if (a->popup_mode == POPUP_HELP) draw_help_popup(a);
    else if (a->popup_mode == POPUP_CMD) draw_command_popup(a);
}

static void close_popup(App *a, bool redraw) {
    a->popup_mode = POPUP_NONE;
    a->cmd_stage = CMD_STAGE_NORMAL;
    a->cmd_msg[0] = '\0';
    a->cmd_is_err = false;
    a->cmd_keep_open = false;
    a->comp_active = false;

    if (redraw) {
        draw(a, true);
        if (a->have_cover && a->kitty) kitty_draw_cover(a);
    }
}

static void open_popup(App *a, int mode) {
    a->popup_mode = mode;
    a->cmd_stage = CMD_STAGE_NORMAL;
    a->cmd_input[0] = '\0';
    a->cmd_len = 0;
    a->cmd_msg[0] = '\0';
    a->cmd_is_err = false;
    a->cmd_keep_open = false;
    a->comp_active = false;
    if (mode == POPUP_CMD)
        snprintf(a->cmd_msg, sizeof(a->cmd_msg), "Enter runs, Esc cancels, Tab completes");

    kitty_delete_image(a);
    draw(a, false);
    draw_popup(a);
}

static void submit_command(App *a) {
    a->comp_active = false;
    if (a->cmd_stage == CMD_STAGE_PRESET_ADD ||
        a->cmd_stage == CMD_STAGE_PRESET_EDIT) {
        char path[PATH_MAX];
        char err[256];
        if (!preset_path(a->preset_name, path, sizeof(path), err, sizeof(err))) {
            a->cmd_is_err = true;
            snprintf(a->cmd_msg, sizeof(a->cmd_msg), "%s", err);
            draw_popup(a);
            return;
        }
        if (!write_preset_file(path, a->cmd_input, err, sizeof(err))) {
            a->cmd_is_err = true;
            snprintf(a->cmd_msg, sizeof(a->cmd_msg), "%s", err);
            draw_popup(a);
            return;
        }
        close_popup(a, true);
        return;
    }

    char msg[512];
    a->cmd_keep_open = false;
    bool ok = exec_command(a, a->cmd_input, 0, msg, sizeof(msg));
    if (!ok) {
        a->cmd_is_err = true;
        snprintf(a->cmd_msg, sizeof(a->cmd_msg), "%s", msg);
        draw_popup(a);
        return;
    }
    if (a->cmd_keep_open) {
        a->cmd_is_err = false;
        draw_popup(a);
        return;
    }
    close_popup(a, true);
}

static void popup_key(App *a, unsigned char c) {
    if (a->popup_mode == POPUP_HELP) {
        close_popup(a, true);
        return;
    }
    if (a->popup_mode != POPUP_CMD) return;

    if (c == 0x1b) {
        close_popup(a, true);
        return;
    }
    if (c == '\r' || c == '\n') {
        submit_command(a);
        return;
    }
    if (c == '\t') {
        a->cmd_is_err = false;
        a->cmd_msg[0] = '\0';
        apply_tab_completion(a);
        draw_popup(a);
        return;
    }
    if (c == 0x7f || c == 0x08) {
        if (a->cmd_len > 0) {
            a->cmd_is_err = false;
            a->cmd_msg[0] = '\0';
            a->comp_active = false;
            utf8_pop_char(a->cmd_input, &a->cmd_len);
            draw_popup(a);
        }
        return;
    }
    if (c >= 0x20) {
        if (a->cmd_len + 1 < sizeof(a->cmd_input)) {
            a->cmd_is_err = false;
            a->cmd_msg[0] = '\0';
            a->comp_active = false;
            a->cmd_input[a->cmd_len++] = (char)c;
            a->cmd_input[a->cmd_len] = '\0';
            draw_popup(a);
        }
    }
}

enum Key {
    KEY_NONE, KEY_UP, KEY_DOWN, KEY_LEFT, KEY_RIGHT,
    KEY_ENTER, KEY_SPACE, KEY_Q, KEY_VOL_UP, KEY_VOL_DOWN, KEY_RANDOM,
    KEY_LOOP, KEY_NEXT, KEY_PREV, KEY_HELP, KEY_CMD
};

static enum Key map_dir_key(unsigned char c) {
    switch (c) {
        case 'A': return KEY_UP;
        case 'B': return KEY_DOWN;
        case 'C': return KEY_RIGHT;
        case 'D': return KEY_LEFT;
        default: return KEY_NONE;
    }
}

static enum Key decode_char_key(unsigned char c) {
    if (c == '\r' || c == '\n') return KEY_ENTER;
    if (c == ' ') return KEY_SPACE;
    if (c == 'q' || c == 'Q') return KEY_Q;
    if (c == 'v' || c == 'V') return KEY_VOL_UP;
    if (c == 'c' || c == 'C') return KEY_VOL_DOWN;
    if (c == 'r' || c == 'R') return KEY_RANDOM;
    if (c == 'l' || c == 'L') return KEY_LOOP;
    if (c == 'n' || c == 'N') return KEY_NEXT;
    if (c == 'p' || c == 'P') return KEY_PREV;
    if (c == 'h' || c == 'H') return KEY_HELP;
    if (c == '/') return KEY_CMD;
    return KEY_NONE;
}

static void handle_key(App *a, enum Key k) {
    switch (k) {
        case KEY_UP:
            a->search_info[0] = '\0';
            if (a->count && a->selected > 0) --a->selected;
            break;
        case KEY_DOWN:
            a->search_info[0] = '\0';
            if (a->count && a->selected + 1 < a->count) ++a->selected;
            break;
        case KEY_ENTER:
            a->search_info[0] = '\0';
            if (a->count) {
                a->shuffle_mode = false;
                load_track(a, a->selected);
                mpris_notify_modes(a);
            }
            break;
        case KEY_LEFT: seek_by(a, -10.0); break;
        case KEY_RIGHT: seek_by(a, 10.0); break;
        case KEY_SPACE: toggle_pause(a); break;
        case KEY_VOL_UP: volume_key(a, 1); break;
        case KEY_VOL_DOWN: volume_key(a, -1); break;
        case KEY_RANDOM:
            if (a->shuffle_mode) {
                /* Turn random off without interrupting the current track. */
                a->shuffle_mode = false;
                mpris_notify_modes(a);
            } else {
                start_shuffle(a);
            }
            break;
        case KEY_LOOP:
            a->loop_mode = !a->loop_mode;
            if (a->loop_mode) a->shuffle_mode = false;
            mpris_notify_modes(a);
            break;
        case KEY_NEXT: play_relative(a, 1); break;
        case KEY_PREV: play_relative(a, -1); break;
        case KEY_HELP: open_popup(a, POPUP_HELP); break;
        case KEY_CMD: open_popup(a, POPUP_CMD); break;
        case KEY_Q: g_quit = 1; break;
        default: break;
    }
}

static void print_cli_help(void) {
    puts("ckmp - C Kitty Music Player");
    puts("");
    puts("Usage:");
    puts("  ckmp [directory]   play audio files from a directory");
    puts("  ckmp -help         show this help");
    puts("  ckmp -remove       remove the installed ckmp executable");
    puts("");
    puts("Controls:");
    puts("  Up / Down          select track");
    puts("  Enter              play selected track");
    puts("  Left / Right       seek -/+10 seconds");
    puts("  Space              pause / resume");
    puts("  v                   volume +1% (accelerates when held)");
    puts("  c                   volume -1% (accelerates when held)");
    puts("  r                   toggle shuffle (new queue each time it is enabled)");
    puts("  l                   toggle single-track loop");
    puts("  n                   next track");
    puts("  p                   previous track");
    puts("  h                   help popup");
    puts("  /                   command line (Tab completes)");
    puts("  q                   quit");
    puts("");
    puts("Commands:");
    puts("  /folder + <path> [N]  add tracks from folder (depth N, default 0)");
    puts("  /folder - <path>      exclude a folder");
    puts("  /folder N             cwd scan depth (0-64, default 0)");
    puts("  /file - <pattern>     exclude files (shell pattern)");
    puts("  /search <query>       locate track in list without playing");
    puts("  /preset add|edit|load|remove <name>");
    puts("  /<name>               load preset <name>");
    puts("");
    puts("ckmp ignores non-audio files and uses Kitty graphics for embedded artwork.");
}

static int remove_self(void) {
    char answer[32];
    char exe_path[PATH_MAX];
    ssize_t n;

    fputs("Are you sure you want to remove ckmp ? (Y/N) ", stdout);
    fflush(stdout);

    if (!fgets(answer, sizeof(answer), stdin)) {
        fputs("\nRemoval cancelled.\n", stderr);
        return 1;
    }

    if (!(answer[0] == 'Y' || answer[0] == 'y')) {
        puts("Removal cancelled.");
        return 0;
    }

    n = readlink("/proc/self/exe", exe_path, sizeof(exe_path) - 1);
    if (n < 0) {
        fprintf(stderr, "ckmp: cannot locate its executable: %s\n", strerror(errno));
        return 1;
    }
    exe_path[n] = '\0';

    if (unlink(exe_path) == 0) {
        printf("Removed ckmp (%s).\n", exe_path);
        return 0;
    }

    if (errno == EACCES || errno == EPERM || errno == EROFS) {
        fprintf(stderr, "ckmp: cannot remove %s: %s\n", exe_path, strerror(errno));
        fprintf(stderr, "Try: sudo ckmp -remove\n");
    } else {
        fprintf(stderr, "ckmp: cannot remove %s: %s\n", exe_path, strerror(errno));
    }
    return 1;
}

static bool detect_kitty(void) {
    const char *kid = getenv("KITTY_WINDOW_ID");
    const char *term = getenv("TERM");
    return (kid && *kid) || (term && strstr(term, "kitty"));
}

static void fill_input_buf(unsigned char *buf, size_t cap, size_t *len, int wait_ms) {
    if (*len >= cap) return;
    if (wait_ms > 0) {
        struct pollfd pfd = { .fd = STDIN_FILENO, .events = POLLIN };
        int pr;
        do pr = poll(&pfd, 1, wait_ms); while (pr < 0 && errno == EINTR);
        if (pr <= 0 || !(pfd.revents & POLLIN)) return;
    }
    ssize_t r = read(STDIN_FILENO, buf + *len, cap - *len);
    if (r > 0) *len += (size_t)r;
}

static bool process_input(App *a) {
    unsigned char buf[128];
    size_t len = 0;
    bool input_changed = false;

    for (size_t steps = 0; steps < 1024 && !g_quit; ++steps) {
        if (len == 0) {
            fill_input_buf(buf, sizeof(buf), &len, 0);
            if (len == 0) break;
        }

        unsigned char c = buf[0];
        if (c == 0x1b) {
            if (len < 2) fill_input_buf(buf, sizeof(buf), &len, 15);

            if (len >= 2 && (buf[1] == '[' || buf[1] == 'O')) {
                size_t used = 2;
                enum Key seq_key = KEY_NONE;

                if (buf[1] == '[') {
                    size_t j = 2;
                    for (;;) {
                        while (j < len && buf[j] >= 0x20 && buf[j] <= 0x3f) ++j;
                        if (j < len || len == sizeof(buf)) break;
                        size_t prev = len;
                        fill_input_buf(buf, sizeof(buf), &len, 15);
                        if (len == prev) break;
                    }
                    if (j < len && buf[j] >= 0x40 && buf[j] <= 0x7e) {
                        if (j == 2) seq_key = map_dir_key(buf[j]);
                        used = j + 1;
                    } else {
                        used = j;
                    }
                } else {
                    if (len < 3) fill_input_buf(buf, sizeof(buf), &len, 15);
                    if (len >= 3 && buf[2] >= 0x40 && buf[2] <= 0x7e) {
                        seq_key = map_dir_key(buf[2]);
                        used = 3;
                    }
                }

                if (used < len) memmove(buf, buf + used, len - used);
                len -= used;

                if (a->popup_mode == POPUP_HELP) {
                    close_popup(a, true);
                } else if (a->popup_mode == POPUP_NONE && seq_key != KEY_NONE) {
                    handle_key(a, seq_key);
                    input_changed = true;
                }
                continue;
            }

            if (len > 1) memmove(buf, buf + 1, len - 1);
            --len;
            if (a->popup_mode != POPUP_NONE) popup_key(a, 0x1b);
            continue;
        }

        if (len > 1) memmove(buf, buf + 1, len - 1);
        --len;

        if (a->popup_mode != POPUP_NONE) {
            popup_key(a, c);
            continue;
        }

        enum Key k = decode_char_key(c);
        if (k != KEY_NONE) {
            handle_key(a, k);
            input_changed = true;
        }
    }

    return input_changed;
}

static void file_uri_encode(const char *path, char *out, size_t n) {
    static const char hex[] = "0123456789ABCDEF";
    if (!path || !out || n == 0) return;
    const char *pfx = "file://";
    size_t pl = strlen(pfx);
    if (n <= pl) {
        out[0] = '\0';
        return;
    }
    memcpy(out, pfx, pl);
    size_t o = pl;

    for (const unsigned char *p = (const unsigned char *)path; *p; ++p) {
        unsigned char c = *p;
        bool safe = (c >= 'A' && c <= 'Z') ||
                    (c >= 'a' && c <= 'z') ||
                    (c >= '0' && c <= '9') ||
                    c == '/' || c == '-' || c == '.' || c == '_' || c == '~';
        if (safe) {
            if (o + 1 >= n) break;
            out[o++] = (char)c;
        } else {
            if (o + 3 >= n) break;
            out[o++] = '%';
            out[o++] = hex[(c >> 4) & 0xf];
            out[o++] = hex[c & 0xf];
        }
    }
    out[o] = '\0';
}

enum {
    _SD_BUS_VTABLE_START             = '<',
    _SD_BUS_VTABLE_END               = '>',
    _SD_BUS_VTABLE_METHOD            = 'M',
    _SD_BUS_VTABLE_SIGNAL            = 'S',
    _SD_BUS_VTABLE_PROPERTY          = 'P',
    _SD_BUS_VTABLE_WRITABLE_PROPERTY = 'W'
};

#define SD_BUS_VTABLE_UNPRIVILEGED          (1ULL << 2)
#define SD_BUS_VTABLE_PROPERTY_CONST        (1ULL << 4)
#define SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE (1ULL << 5)
#define _SD_BUS_VTABLE_PARAM_NAMES          (1ULL << 0)
#define SD_BUS_ERROR_INVALID_ARGS           "org.freedesktop.DBus.Error.InvalidArgs"

typedef struct sd_bus_error {
    const char *name;
    const char *message;
    int _need_free;
} sd_bus_error;

typedef int (*sd_bus_message_handler_t)(sd_bus_message *m, void *userdata,
                                        sd_bus_error *reterr_error);
typedef int (*sd_bus_property_get_t)(sd_bus *bus, const char *path, const char *interface,
                                     const char *property, sd_bus_message *reply,
                                     void *userdata, sd_bus_error *reterr_error);
typedef int (*sd_bus_property_set_t)(sd_bus *bus, const char *path, const char *interface,
                                     const char *property, sd_bus_message *value,
                                     void *userdata, sd_bus_error *reterr_error);

typedef struct sd_bus_vtable {
    __extension__ uint8_t type:8;
    __extension__ uint64_t flags:56;
    union {
        struct {
            size_t element_size;
            uint64_t features;
            const unsigned *vtable_format_reference;
        } start;
        struct {
            size_t _reserved;
        } end;
        struct {
            const char *member;
            const char *signature;
            const char *result;
            sd_bus_message_handler_t handler;
            size_t offset;
            const char *names;
        } method;
        struct {
            const char *member;
            const char *signature;
            const char *names;
        } signal;
        struct {
            const char *member;
            const char *signature;
            sd_bus_property_get_t get;
            sd_bus_property_set_t set;
            size_t offset;
        } property;
    } x;
} sd_bus_vtable;

#define SD_BUS_VTABLE_START(_flags)                                     \
    {                                                                   \
        .type = _SD_BUS_VTABLE_START,                                   \
        .flags = (_flags),                                              \
        .x = {                                                          \
            .start = {                                                  \
                .element_size = sizeof(sd_bus_vtable),                  \
                .features = _SD_BUS_VTABLE_PARAM_NAMES,                 \
                .vtable_format_reference = NULL,                        \
            },                                                          \
        },                                                              \
    }

#define SD_BUS_METHOD(_member, _signature, _result, _handler, _flags)   \
    {                                                                   \
        .type = _SD_BUS_VTABLE_METHOD,                                  \
        .flags = (_flags),                                              \
        .x = {                                                          \
            .method = {                                                 \
                .member = (_member),                                    \
                .signature = (_signature),                              \
                .result = (_result),                                    \
                .handler = (_handler),                                  \
                .offset = 0,                                            \
                .names = "",                                            \
            },                                                          \
        },                                                              \
    }

#define SD_BUS_SIGNAL(_member, _signature, _flags)                      \
    {                                                                   \
        .type = _SD_BUS_VTABLE_SIGNAL,                                  \
        .flags = (_flags),                                              \
        .x = {                                                          \
            .signal = {                                                 \
                .member = (_member),                                    \
                .signature = (_signature),                              \
                .names = "",                                            \
            },                                                          \
        },                                                              \
    }

#define SD_BUS_PROPERTY(_member, _signature, _get, _offset, _flags)     \
    {                                                                   \
        .type = _SD_BUS_VTABLE_PROPERTY,                                \
        .flags = (_flags),                                              \
        .x = {                                                          \
            .property = {                                               \
                .member = (_member),                                    \
                .signature = (_signature),                              \
                .get = (_get),                                          \
                .set = NULL,                                            \
                .offset = (_offset),                                    \
            },                                                          \
        },                                                              \
    }

#define SD_BUS_WRITABLE_PROPERTY(_member, _signature, _get, _set, _offset, _flags) \
    {                                                                   \
        .type = _SD_BUS_VTABLE_WRITABLE_PROPERTY,                       \
        .flags = (_flags),                                              \
        .x = {                                                          \
            .property = {                                               \
                .member = (_member),                                    \
                .signature = (_signature),                              \
                .get = (_get),                                          \
                .set = (_set),                                          \
                .offset = (_offset),                                    \
            },                                                          \
        },                                                              \
    }

#define SD_BUS_VTABLE_END                                               \
    {                                                                   \
        .type = _SD_BUS_VTABLE_END,                                     \
        .flags = 0,                                                     \
        .x = {                                                          \
            .end = {                                                    \
                ._reserved = 0,                                         \
            },                                                          \
        },                                                              \
    }

typedef struct {
    int (*open_user)(sd_bus **ret);
    int (*add_object_vtable)(sd_bus *bus, sd_bus_slot **ret_slot, const char *path,
                             const char *interface, const sd_bus_vtable *vtable,
                             void *userdata);
    int (*request_name)(sd_bus *bus, const char *name, uint64_t flags);
    sd_bus_slot *(*slot_unref)(sd_bus_slot *slot);
    sd_bus *(*flush_close_unref)(sd_bus *bus);
    int (*flush)(sd_bus *bus);
    int (*process)(sd_bus *bus, sd_bus_message **ret);
    int (*emit_properties_changed)(sd_bus *bus, const char *path,
                                   const char *interface, const char *name, ...);
    int (*emit_signal)(sd_bus *bus, const char *path, const char *interface,
                       const char *member, const char *types, ...);
    int (*reply_method_return)(sd_bus_message *call, const char *types, ...);
    int (*message_append)(sd_bus_message *m, const char *types, ...);
    int (*message_read)(sd_bus_message *m, const char *types, ...);
    int (*message_open_container)(sd_bus_message *m, char type, const char *contents);
    int (*message_close_container)(sd_bus_message *m);
    int (*error_set_const)(sd_bus_error *e, const char *name, const char *message);
    const unsigned *vtable_format;
} SdBusApi;

static SdBusApi g_sd;

static bool mpris_load_sdbus(void *lib, SdBusApi *api) {
    memset(api, 0, sizeof(*api));
    struct {
        const char *name;
        void *dst;
    } syms[] = {
        { "sd_bus_open_user",                &api->open_user },
        { "sd_bus_add_object_vtable",        &api->add_object_vtable },
        { "sd_bus_request_name",             &api->request_name },
        { "sd_bus_slot_unref",               &api->slot_unref },
        { "sd_bus_flush_close_unref",        &api->flush_close_unref },
        { "sd_bus_flush",                    &api->flush },
        { "sd_bus_process",                  &api->process },
        { "sd_bus_emit_properties_changed",  &api->emit_properties_changed },
        { "sd_bus_emit_signal",              &api->emit_signal },
        { "sd_bus_reply_method_return",      &api->reply_method_return },
        { "sd_bus_message_append",           &api->message_append },
        { "sd_bus_message_read",             &api->message_read },
        { "sd_bus_message_open_container",   &api->message_open_container },
        { "sd_bus_message_close_container",  &api->message_close_container },
        { "sd_bus_error_set_const",          &api->error_set_const },
    };
    _Static_assert(sizeof(api->open_user) == sizeof(void *), "dlsym requires function pointers to fit in void *");
    for (size_t i = 0; i < sizeof(syms) / sizeof(syms[0]); ++i) {
        void *sym = dlsym(lib, syms[i].name);
        if (!sym) return false;
        memcpy(syms[i].dst, &sym, sizeof(sym));
    }
    api->vtable_format = (const unsigned *)dlsym(lib, "sd_bus_object_vtable_format");
    return true;
}

static void *mpris_open_lib(SdBusApi *api) {
    static const char *const libs[] = {
        "libsystemd.so.0",
        "libelogind.so.0",
        "libbasu.so.0",
    };
    for (size_t i = 0; i < sizeof(libs) / sizeof(libs[0]); ++i) {
        void *lib = dlopen(libs[i], RTLD_LAZY | RTLD_LOCAL);
        if (!lib) continue;
        if (mpris_load_sdbus(lib, api)) return lib;
        dlclose(lib);
    }
    memset(api, 0, sizeof(*api));
    return NULL;
}

static void mpris_track_artist(const App *a, const Track *t, char *buf, size_t n) {
    if (!buf || n == 0) return;
    buf[0] = '\0';
    if (t && t->artist && t->artist[0]) {
        snprintf(buf, n, "%s", t->artist);
        return;
    }
#if CKMP_ARTIST_AWARE_LIST
    if (t && t->name && filename_artist_candidate(t->name, buf, n))
        return;
#endif
    if (a && a->artist[0])
        snprintf(buf, n, "%s", a->artist);
}

static void mpris_notify_track(App *a) {
    if (!a || !a->mpris_bus) return;
    g_sd.emit_properties_changed(a->mpris_bus, "/org/mpris/MediaPlayer2",
                                 "org.mpris.MediaPlayer2.Player",
                                 "Metadata", "PlaybackStatus",
                                 "CanPause", "CanSeek", NULL);
    g_sd.flush(a->mpris_bus);
}

static void mpris_notify_status(App *a) {
    if (!a || !a->mpris_bus) return;
    g_sd.emit_properties_changed(a->mpris_bus, "/org/mpris/MediaPlayer2",
                                 "org.mpris.MediaPlayer2.Player",
                                 "PlaybackStatus", "CanPause", "CanSeek", NULL);
    g_sd.flush(a->mpris_bus);
}

static void mpris_notify_volume(App *a) {
    if (!a || !a->mpris_bus) return;
    g_sd.emit_properties_changed(a->mpris_bus, "/org/mpris/MediaPlayer2",
                                 "org.mpris.MediaPlayer2.Player",
                                 "Volume", NULL);
    g_sd.flush(a->mpris_bus);
}

static void mpris_notify_modes(App *a) {
    if (!a || !a->mpris_bus) return;
    g_sd.emit_properties_changed(a->mpris_bus, "/org/mpris/MediaPlayer2",
                                 "org.mpris.MediaPlayer2.Player",
                                 "Shuffle", "LoopStatus", NULL);
    g_sd.flush(a->mpris_bus);
}

static void mpris_notify_caps(App *a) {
    if (!a || !a->mpris_bus) return;
    g_sd.emit_properties_changed(a->mpris_bus, "/org/mpris/MediaPlayer2",
                                 "org.mpris.MediaPlayer2.Player",
                                 "CanGoNext", "CanGoPrevious", "CanPlay", NULL);
    g_sd.flush(a->mpris_bus);
}

static void mpris_emit_seeked(App *a, double pos_sec) {
    if (!a || !a->mpris_bus) return;
    if (pos_sec < 0.0) pos_sec = 0.0;
    int64_t pos_us = (int64_t)(pos_sec * 1000000.0);
    g_sd.emit_signal(a->mpris_bus, "/org/mpris/MediaPlayer2",
                     "org.mpris.MediaPlayer2.Player",
                     "Seeked", "x", pos_us);
    g_sd.flush(a->mpris_bus);
}

static int mpris_raise(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)userdata; (void)err;
    return g_sd.reply_method_return(m, "");
}

static int mpris_quit(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)userdata; (void)err;
    g_quit = 1;
    return g_sd.reply_method_return(m, "");
}

static int mpris_get_bool_true(sd_bus *b, const char *path, const char *iface,
                               const char *prop, sd_bus_message *reply,
                               void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)userdata; (void)err;
    return g_sd.message_append(reply, "b", 1);
}

static int mpris_get_bool_false(sd_bus *b, const char *path, const char *iface,
                                const char *prop, sd_bus_message *reply,
                                void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)userdata; (void)err;
    return g_sd.message_append(reply, "b", 0);
}

static int mpris_get_identity(sd_bus *b, const char *path, const char *iface,
                              const char *prop, sd_bus_message *reply,
                              void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)userdata; (void)err;
    return g_sd.message_append(reply, "s", "ckmp");
}

static int mpris_get_uri_schemes(sd_bus *b, const char *path, const char *iface,
                                 const char *prop, sd_bus_message *reply,
                                 void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)userdata; (void)err;
    return g_sd.message_append(reply, "as", 1, "file");
}

static int mpris_get_mime_types(sd_bus *b, const char *path, const char *iface,
                                const char *prop, sd_bus_message *reply,
                                void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)userdata; (void)err;
    return g_sd.message_append(reply, "as", 12,
                               "audio/mpeg", "audio/flac", "audio/wav",
                               "audio/ogg", "audio/opus", "audio/mp4",
                               "audio/aac", "audio/x-ms-wma", "audio/x-ape",
                               "audio/aiff", "audio/ac3", "audio/x-matroska");
}

static int mpris_next(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)err;
    App *a = userdata;
    play_relative(a, 1);
    a->mpris_dirty = true;
    return g_sd.reply_method_return(m, "");
}

static int mpris_previous(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)err;
    App *a = userdata;
    play_relative(a, -1);
    a->mpris_dirty = true;
    return g_sd.reply_method_return(m, "");
}

static int mpris_pause(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)err;
    App *a = userdata;
    if (playback_alive(a) && !a->paused) {
        toggle_pause(a);
        a->mpris_dirty = true;
    }
    return g_sd.reply_method_return(m, "");
}

static int mpris_play_pause(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)err;
    App *a = userdata;
    if (a->current >= 0) {
        toggle_pause(a);
        a->mpris_dirty = true;
    } else if (a->count > 0) {
        a->shuffle_mode = false;
        load_track(a, a->selected);
        mpris_notify_modes(a);
        a->mpris_dirty = true;
    }
    return g_sd.reply_method_return(m, "");
}

static int mpris_stop(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)err;
    App *a = userdata;
    stop_player(a);
    kitty_delete_image(a);
    if (a->cover_path[0]) {
        unlink(a->cover_path);
        a->cover_path[0] = '\0';
    }
    a->current = -1;
    a->position = 0.0;
    a->anchor_time = now_sec();
    a->paused = false;
    a->have_cover = false;
    mpris_notify_track(a);
    a->mpris_dirty = true;
    a->mpris_full_redraw = true;
    return g_sd.reply_method_return(m, "");
}

static int mpris_play(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)err;
    App *a = userdata;
    if (a->current >= 0) {
        if (!playback_alive(a) || a->paused) {
            toggle_pause(a);
            a->mpris_dirty = true;
        }
    } else if (a->count > 0) {
        a->shuffle_mode = false;
        load_track(a, a->selected);
        mpris_notify_modes(a);
        a->mpris_dirty = true;
    }
    return g_sd.reply_method_return(m, "");
}

static int mpris_seek(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    App *a = userdata;
    int64_t offset_us = 0;
    int r = g_sd.message_read(m, "x", &offset_us);
    if (r < 0) return r;
    (void)err;
    if (a->current >= 0) {
        seek_by(a, (double)offset_us / 1000000.0);
        a->mpris_dirty = true;
    }
    return g_sd.reply_method_return(m, "");
}

static int mpris_set_position(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)err;
    App *a = userdata;
    const char *track_id = NULL;
    int64_t pos_us = 0;
    int r = g_sd.message_read(m, "ox", &track_id, &pos_us);
    if (r < 0) return r;

    if (a->current >= 0 && (size_t)a->current < a->count && track_id) {
        char expected[96];
        snprintf(expected, sizeof(expected), "/org/mpris/MediaPlayer2/Track/%llu",
                 (unsigned long long)a->mpris_track_seq);
        if (strcmp(track_id, expected) == 0 && pos_us >= 0) {
            Track *t = &a->tracks[a->current];
            double pos_sec = (double)pos_us / 1000000.0;
            if (t->duration <= 0.0 || pos_sec <= t->duration) {
                a->position = pos_sec;
                a->anchor_time = now_sec();
                restart_player(a);
                mpris_emit_seeked(a, a->position);
                a->mpris_dirty = true;
            }
        }
    }
    return g_sd.reply_method_return(m, "");
}

static int mpris_open_uri(sd_bus_message *m, void *userdata, sd_bus_error *err) {
    (void)userdata; (void)err;
    const char *uri = NULL;
    int r = g_sd.message_read(m, "s", &uri);
    if (r < 0) return r;
    return g_sd.reply_method_return(m, "");
}

static int mpris_get_playback_status(sd_bus *b, const char *path, const char *iface,
                                     const char *prop, sd_bus_message *reply,
                                     void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    const App *a = userdata;
    const char *st = "Stopped";
    if (playback_alive(a))
        st = a->paused ? "Paused" : "Playing";
    return g_sd.message_append(reply, "s", st);
}

static int mpris_get_loop_status(sd_bus *b, const char *path, const char *iface,
                                 const char *prop, sd_bus_message *reply,
                                 void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    const App *a = userdata;
    return g_sd.message_append(reply, "s", a->loop_mode ? "Track" : "None");
}

static int mpris_set_loop_status(sd_bus *b, const char *path, const char *iface,
                                 const char *prop, sd_bus_message *value,
                                 void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop;
    App *a = userdata;
    const char *s = NULL;
    int r = g_sd.message_read(value, "s", &s);
    if (r < 0) return r;
    if (s && strcmp(s, "Track") == 0) {
        a->loop_mode = true;
        a->shuffle_mode = false;
    } else if (s && (strcmp(s, "None") == 0 || strcmp(s, "Playlist") == 0)) {
        a->loop_mode = false;
    } else {
        return g_sd.error_set_const(err, SD_BUS_ERROR_INVALID_ARGS,
                                    "Unsupported LoopStatus");
    }
    mpris_notify_modes(a);
    a->mpris_dirty = true;
    return 1;
}

static int mpris_get_rate(sd_bus *b, const char *path, const char *iface,
                          const char *prop, sd_bus_message *reply,
                          void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)userdata; (void)err;
    return g_sd.message_append(reply, "d", 1.0);
}

static int mpris_set_rate(sd_bus *b, const char *path, const char *iface,
                          const char *prop, sd_bus_message *value,
                          void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)userdata; (void)err;
    double rate = 1.0;
    return g_sd.message_read(value, "d", &rate);
}

static int mpris_get_shuffle(sd_bus *b, const char *path, const char *iface,
                             const char *prop, sd_bus_message *reply,
                             void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    const App *a = userdata;
    return g_sd.message_append(reply, "b", a->shuffle_mode ? 1 : 0);
}

static int mpris_set_shuffle(sd_bus *b, const char *path, const char *iface,
                             const char *prop, sd_bus_message *value,
                             void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    App *a = userdata;
    int sh = 0;
    int r = g_sd.message_read(value, "b", &sh);
    if (r < 0) return r;
    if (sh && !a->shuffle_mode) {
        start_shuffle(a);
    } else if (!sh && a->shuffle_mode) {
        a->shuffle_mode = false;
        mpris_notify_modes(a);
    }
    a->mpris_dirty = true;
    return 1;
}

static int mpris_append_str(sd_bus_message *reply, const char *key, const char *val) {
    int r = g_sd.message_open_container(reply, 'e', "sv");
    if (r < 0) return r;
    r = g_sd.message_append(reply, "s", key);
    if (r < 0) return r;
    r = g_sd.message_open_container(reply, 'v', "s");
    if (r < 0) return r;
    r = g_sd.message_append(reply, "s", val);
    if (r < 0) return r;
    r = g_sd.message_close_container(reply);
    if (r < 0) return r;
    return g_sd.message_close_container(reply);
}

static int mpris_append_obj(sd_bus_message *reply, const char *key, const char *obj) {
    int r = g_sd.message_open_container(reply, 'e', "sv");
    if (r < 0) return r;
    r = g_sd.message_append(reply, "s", key);
    if (r < 0) return r;
    r = g_sd.message_open_container(reply, 'v', "o");
    if (r < 0) return r;
    r = g_sd.message_append(reply, "o", obj);
    if (r < 0) return r;
    r = g_sd.message_close_container(reply);
    if (r < 0) return r;
    return g_sd.message_close_container(reply);
}

static int mpris_append_i64(sd_bus_message *reply, const char *key, int64_t val) {
    int r = g_sd.message_open_container(reply, 'e', "sv");
    if (r < 0) return r;
    r = g_sd.message_append(reply, "s", key);
    if (r < 0) return r;
    r = g_sd.message_open_container(reply, 'v', "x");
    if (r < 0) return r;
    r = g_sd.message_append(reply, "x", val);
    if (r < 0) return r;
    r = g_sd.message_close_container(reply);
    if (r < 0) return r;
    return g_sd.message_close_container(reply);
}

static int mpris_append_str_array(sd_bus_message *reply, const char *key, const char *val) {
    int r = g_sd.message_open_container(reply, 'e', "sv");
    if (r < 0) return r;
    r = g_sd.message_append(reply, "s", key);
    if (r < 0) return r;
    r = g_sd.message_open_container(reply, 'v', "as");
    if (r < 0) return r;
    r = g_sd.message_open_container(reply, 'a', "s");
    if (r < 0) return r;
    r = g_sd.message_append(reply, "s", val);
    if (r < 0) return r;
    r = g_sd.message_close_container(reply);
    if (r < 0) return r;
    r = g_sd.message_close_container(reply);
    if (r < 0) return r;
    return g_sd.message_close_container(reply);
}

static int mpris_get_metadata(sd_bus *b, const char *path, const char *iface,
                              const char *prop, sd_bus_message *reply,
                              void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    const App *a = userdata;
    int r = g_sd.message_open_container(reply, 'a', "{sv}");
    if (r < 0) return r;

    if (a->current >= 0 && (size_t)a->current < a->count) {
        const Track *t = &a->tracks[a->current];

        char tid[96];
        snprintf(tid, sizeof(tid), "/org/mpris/MediaPlayer2/Track/%llu",
                 (unsigned long long)a->mpris_track_seq);
        r = mpris_append_obj(reply, "mpris:trackid", tid);
        if (r < 0) return r;

        if (t->duration > 0.0) {
            int64_t len_us = (int64_t)(t->duration * 1000000.0);
            r = mpris_append_i64(reply, "mpris:length", len_us);
            if (r < 0) return r;
        }

        if (a->have_cover && a->cover_path[0]) {
            char art[PATH_MAX * 2];
            file_uri_encode(a->cover_path, art, sizeof(art));
            r = mpris_append_str(reply, "mpris:artUrl", art);
            if (r < 0) return r;
        }

        const char *title = (t->title && t->title[0])
            ? t->title
            : (t->display && t->display[0] ? t->display : t->name);
        if (title && title[0]) {
            r = mpris_append_str(reply, "xesam:title", title);
            if (r < 0) return r;
        }

        char artist[256];
        mpris_track_artist(a, t, artist, sizeof(artist));
        if (artist[0]) {
            r = mpris_append_str_array(reply, "xesam:artist", artist);
            if (r < 0) return r;
        }

        const char *album = (t->album && t->album[0]) ? t->album : a->album;
        if (album && album[0]) {
            r = mpris_append_str(reply, "xesam:album", album);
            if (r < 0) return r;
        }

        if (t->path && t->path[0]) {
            char url[PATH_MAX * 3];
            file_uri_encode(t->path, url, sizeof(url));
            r = mpris_append_str(reply, "xesam:url", url);
            if (r < 0) return r;
        }
    }

    return g_sd.message_close_container(reply);
}

static int mpris_get_volume(sd_bus *b, const char *path, const char *iface,
                            const char *prop, sd_bus_message *reply,
                            void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    const App *a = userdata;
    return g_sd.message_append(reply, "d", (double)a->volume / 100.0);
}

static int mpris_set_volume(sd_bus *b, const char *path, const char *iface,
                            const char *prop, sd_bus_message *value,
                            void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    App *a = userdata;
    double v = 0.5;
    int r = g_sd.message_read(value, "d", &v);
    if (r < 0) return r;
    if (v < 0.0) v = 0.0;
    if (v > 1.0) v = 1.0;
    int nv = (int)(v * 100.0 + 0.5);
    if (nv != a->volume) {
        a->volume = nv;
        send_volume(a);
        mpris_notify_volume(a);
        a->mpris_dirty = true;
    }
    return 1;
}

static int mpris_get_position(sd_bus *b, const char *path, const char *iface,
                              const char *prop, sd_bus_message *reply,
                              void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    App *a = userdata;
    int64_t pos_us = (a->current >= 0) ? (int64_t)(current_position(a) * 1000000.0) : 0;
    if (pos_us < 0) pos_us = 0;
    return g_sd.message_append(reply, "x", pos_us);
}

static int mpris_get_has_tracks(sd_bus *b, const char *path, const char *iface,
                                const char *prop, sd_bus_message *reply,
                                void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    const App *a = userdata;
    return g_sd.message_append(reply, "b", a->count > 0 ? 1 : 0);
}

static int mpris_get_can_pause(sd_bus *b, const char *path, const char *iface,
                               const char *prop, sd_bus_message *reply,
                               void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    const App *a = userdata;
    return g_sd.message_append(reply, "b", a->current >= 0 ? 1 : 0);
}

static int mpris_get_can_seek(sd_bus *b, const char *path, const char *iface,
                              const char *prop, sd_bus_message *reply,
                              void *userdata, sd_bus_error *err) {
    (void)b; (void)path; (void)iface; (void)prop; (void)err;
    const App *a = userdata;
    bool ok = a->current >= 0 && (size_t)a->current < a->count &&
              a->tracks[a->current].duration > 0.0;
    return g_sd.message_append(reply, "b", ok ? 1 : 0);
}

static sd_bus_vtable mpris_root_vtable[] = {
    SD_BUS_VTABLE_START(0),
    SD_BUS_METHOD("Raise", "", "", mpris_raise, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("Quit", "", "", mpris_quit, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_PROPERTY("CanQuit", "b", mpris_get_bool_true, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("Fullscreen", "b", mpris_get_bool_false, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("CanSetFullscreen", "b", mpris_get_bool_false, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("CanRaise", "b", mpris_get_bool_false, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("HasTrackList", "b", mpris_get_bool_false, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("Identity", "s", mpris_get_identity, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("DesktopEntry", "s", mpris_get_identity, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("SupportedUriSchemes", "as", mpris_get_uri_schemes, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("SupportedMimeTypes", "as", mpris_get_mime_types, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_VTABLE_END
};

static sd_bus_vtable mpris_player_vtable[] = {
    SD_BUS_VTABLE_START(0),
    SD_BUS_METHOD("Next", "", "", mpris_next, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("Previous", "", "", mpris_previous, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("Pause", "", "", mpris_pause, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("PlayPause", "", "", mpris_play_pause, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("Stop", "", "", mpris_stop, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("Play", "", "", mpris_play, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("Seek", "x", "", mpris_seek, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("SetPosition", "ox", "", mpris_set_position, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_METHOD("OpenUri", "s", "", mpris_open_uri, SD_BUS_VTABLE_UNPRIVILEGED),
    SD_BUS_SIGNAL("Seeked", "x", 0),
    SD_BUS_PROPERTY("PlaybackStatus", "s", mpris_get_playback_status, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_WRITABLE_PROPERTY("LoopStatus", "s", mpris_get_loop_status, mpris_set_loop_status, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_WRITABLE_PROPERTY("Rate", "d", mpris_get_rate, mpris_set_rate, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_WRITABLE_PROPERTY("Shuffle", "b", mpris_get_shuffle, mpris_set_shuffle, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_PROPERTY("Metadata", "a{sv}", mpris_get_metadata, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_WRITABLE_PROPERTY("Volume", "d", mpris_get_volume, mpris_set_volume, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_PROPERTY("Position", "x", mpris_get_position, 0, 0),
    SD_BUS_PROPERTY("MinimumRate", "d", mpris_get_rate, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("MaximumRate", "d", mpris_get_rate, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("CanGoNext", "b", mpris_get_has_tracks, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_PROPERTY("CanGoPrevious", "b", mpris_get_has_tracks, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_PROPERTY("CanPlay", "b", mpris_get_has_tracks, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_PROPERTY("CanPause", "b", mpris_get_can_pause, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_PROPERTY("CanSeek", "b", mpris_get_can_seek, 0, SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE),
    SD_BUS_PROPERTY("CanControl", "b", mpris_get_bool_true, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_VTABLE_END
};

static void mpris_deinit(App *a) {
    if (!a) return;
    if (g_sd.slot_unref) {
        a->mpris_root_slot = g_sd.slot_unref(a->mpris_root_slot);
        a->mpris_player_slot = g_sd.slot_unref(a->mpris_player_slot);
    } else {
        a->mpris_root_slot = NULL;
        a->mpris_player_slot = NULL;
    }
    if (a->mpris_bus && g_sd.flush_close_unref)
        a->mpris_bus = g_sd.flush_close_unref(a->mpris_bus);
    else
        a->mpris_bus = NULL;
    mpris_root_vtable[0].x.start.vtable_format_reference = NULL;
    mpris_player_vtable[0].x.start.vtable_format_reference = NULL;
    if (a->mpris_dl) {
        dlclose(a->mpris_dl);
        a->mpris_dl = NULL;
    }
    memset(&g_sd, 0, sizeof(g_sd));
}

static void mpris_init(App *a) {
    if (!a || a->mpris_bus) return;
    a->mpris_dl = mpris_open_lib(&g_sd);
    if (!a->mpris_dl) return;

    mpris_root_vtable[0].x.start.vtable_format_reference = g_sd.vtable_format;
    mpris_player_vtable[0].x.start.vtable_format_reference = g_sd.vtable_format;

    if (g_sd.open_user(&a->mpris_bus) < 0) {
        a->mpris_bus = NULL;
        goto fail;
    }

    int r = g_sd.add_object_vtable(a->mpris_bus, &a->mpris_root_slot,
                                   "/org/mpris/MediaPlayer2",
                                   "org.mpris.MediaPlayer2",
                                   mpris_root_vtable, a);
    if (r < 0) goto fail;

    r = g_sd.add_object_vtable(a->mpris_bus, &a->mpris_player_slot,
                               "/org/mpris/MediaPlayer2",
                               "org.mpris.MediaPlayer2.Player",
                               mpris_player_vtable, a);
    if (r < 0) goto fail;

    r = g_sd.request_name(a->mpris_bus, "org.mpris.MediaPlayer2.ckmp", 0);
    if (r < 0) {
        char alt[96];
        snprintf(alt, sizeof(alt), "org.mpris.MediaPlayer2.ckmp.instance%ld",
                 (long)getpid());
        r = g_sd.request_name(a->mpris_bus, alt, 0);
        if (r < 0) goto fail;
    }
    return;

fail:
    mpris_deinit(a);
}

static bool mpris_poll(App *a) {
    if (!a || !a->mpris_bus || !g_sd.process || !g_sd.flush) return false;
    a->mpris_dirty = false;
    a->mpris_full_redraw = false;
    for (int i = 0; i < 64; ++i) {
        int r = g_sd.process(a->mpris_bus, NULL);
        if (r < 0 && r != -EAGAIN && r != -EINTR) {
            mpris_deinit(a);
            return a->mpris_dirty;
        }
        if (r <= 0) break;
    }
    if (a->mpris_bus) g_sd.flush(a->mpris_bus);
    return a->mpris_dirty;
}

static void cleanup(App *a) {
    if (a->player_pid > 0 || a->decoder_pid > 0 || a->pump_pid > 0) stop_player(a);
    mpris_deinit(a);
    kitty_delete_image(a);
    if (a->cover_path[0]) unlink(a->cover_path);
    restore_terminal();
    free_tracks(a);
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "-remove") == 0)
        return remove_self();
    if (argc == 2 && (strcmp(argv[1], "-help") == 0 ||
                      strcmp(argv[1], "--help") == 0 ||
                      strcmp(argv[1], "-h") == 0)) {
        print_cli_help();
        return 0;
    }

    if (argc > 2) {
        fprintf(stderr, "usage: %s [directory]\n       %s -help\n       %s -remove\n",
                argv[0], argv[0], argv[0]);
        return 2;
    }
    if (argc == 2 && chdir(argv[1]) != 0) {
        fprintf(stderr, "cannot enter '%s': %s\n", argv[1], strerror(errno));
        return 1;
    }

    if (!command_exists("ffmpeg") || !command_exists("ffprobe") || !command_exists("ffplay")) {
        fprintf(stderr, "ckmp needs ffmpeg, ffprobe and ffplay in PATH.\n");
        fprintf(stderr, "On Arch: sudo pacman -S ffmpeg\n");
        return 1;
    }

    App a;
    memset(&a, 0, sizeof(a));
    a.current = -1;
    a.decoder_pid = -1;
    a.pump_pid = -1;
    a.player_pid = -1;
    a.volume_fd = -1;
    a.vis_fd = -1;
    a.vis_agc = 0.18f;
    a.volume = 50;
    a.kitty = detect_kitty();
    a.image_id = (uint32_t)(((unsigned long)getpid() & 0x7ffffffful) + 1ul);

    srand((unsigned)time(NULL) ^ (unsigned)getpid());

    scan_tracks(&a);
    infer_artist_and_album(&a);
    build_display_names(&a);

    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = on_signal;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGWINCH, &sa, NULL);
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGHUP, &sa, NULL);
    signal(SIGPIPE, SIG_IGN);

    setup_terminal();
    mpris_init(&a);
    update_size(&a);
    draw(&a, true);

    double next_frame = now_sec();
    double last_vis = next_frame;
    while (!g_quit) {
        if (g_resize) {
            g_resize = 0;
            kitty_delete_image(&a);
            update_size(&a);
            draw(&a, true);
            if (a.popup_mode != POPUP_NONE) draw_popup(&a);
            else if (a.have_cover) kitty_draw_cover(&a);
        }

        /* Reap completed playback before interpreting a keypress.  This
         * avoids treating a just-finished ffplay PID as a still-playing track
         * when Space is pressed at the end of a song. */
        poll_player(&a);

        bool input_changed = process_input(&a);
        bool mpris_changed = mpris_poll(&a);

        poll_player(&a);

        double now = now_sec();
        double dt = now - last_vis;
        if (dt < 0.0) dt = 0.0;
        if (dt > 0.25) dt = 0.25;
        if (dt >= 0.015) {
            poll_vis(&a, dt);
            last_vis = now;
        }

        if (a.popup_dirty) {
            a.popup_dirty = false;
            if (a.popup_mode != POPUP_NONE) {
                draw(&a, true);
                draw_popup(&a);
            }
        }

        double frame_step = (playback_alive(&a) && !a.paused) ? 0.05 : 0.10;
        if ((input_changed || mpris_changed) && a.popup_mode == POPUP_NONE) {
            draw(&a, a.mpris_full_redraw);
            next_frame = now + frame_step;
        }

        if (a.popup_mode == POPUP_NONE && now >= next_frame) {
            draw(&a, false);
            next_frame = now + frame_step;
        }

        struct timespec ts = {0, 10000000L};
        nanosleep(&ts, NULL);
    }

    cleanup(&a);
    return 0;
}
