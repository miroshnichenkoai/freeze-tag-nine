/* True margins of Lemmas W3 and W4 and searches for their minimum.
 *
 * The margin of a point p is the smaller of its two side margins; the margin of a set is the
 * largest point margin, so a set is covered by the lemma iff its margin is >= 0. A side margin
 * is the best, over the number j of window points taken by the walker of the A side, of the
 * smaller of the walker condition (1 + Lambda minus its time at x_j, when j >= 1) and the
 * server condition for the remaining window points (when j < m). An empty part imposes no
 * condition (margin BIG). wcore() in src/ftp.c instead caps such parts by the W3 server slack,
 * which keeps its searches off plateaus but can report 0 where nothing remains to serve.
 * The two lemmas differ only in when a robot other than the walker reaches a window point:
 *   W3: the robot woken at q = a_1, hop bounded by eta(p + q) (Fact Mon); the free robot at p
 *       if A is empty, hop bounded by 2;
 *   W4: the robot woken at q = a_1 with the exact hop; the free robot at p with the exact hop if
 *       A is empty. arrival_w4 also tries the robots woken at a_2, ..., a_r; by the triangle
 *       inequality they are never earlier than the robot of a_1.
 * Searches run over sets where every point has a doubly occupied window half (outside that
 * class Lemma S covers the set): random restarts, one-coordinate descent (search), joint
 * descent over the points and a polygonal norm given by k vectors (nsearch), or perturbations
 * of all points of a given set at scales from 1e-2 to 1e-8 (local).
 * Build: cc -O3 -I. -o true_margin checks/true_margin.c -lm
 * Usage: ./true_margin search <w3|w4> <norm> <n> <restarts> <iters> <seed>
 *        ./true_margin nsearch <w3|w4> <k> <n> <restarts> <iters> <seed>
 *        ./true_margin local <w3|w4> <norm> <seed> <rounds> <s_1> ... <s_n>
 *        ./true_margin eval <w3|w4> <norm> <s_1> ... <s_n>
 * (s_i are arc coordinates in [0, 2L); <norm> is poly:<k> or file:<path>, and the output of
 * nsearch is itself a norm file.) */
#define main ftp_main
#include "src/ftp.c"
#undef main
#define BIG 10.0

typedef struct {
    const Norm *nm;
    const double (*pt)[2];
    int p;
} Geo;

typedef struct {                 /* one side of the point p */
    int na, nw, a[MAXN], w[MAXN]; /* A points and window points, in order of the side coordinate */
    double ta[MAXN];             /* wake-up time of a[i] by the walker */
} Side;

/* time at which a robot other than the walker reaches the window point w[kx] */
typedef double (*ServerArrival)(const Geo *g, const Side *sd, int kx);

static double dist(const Geo *g, int i, int j) {
    return norm_eval(g->nm, g->pt[i][0] - g->pt[j][0], g->pt[i][1] - g->pt[j][1]);
}

static double arrival_w3(const Geo *g, const Side *sd, int kx) {
    (void)kx;
    if (sd->na == 0) return 1 + 2;
    int q = sd->a[0];
    return sd->ta[0] + norm_eval(g->nm, g->pt[q][0] + g->pt[g->p][0], g->pt[q][1] + g->pt[g->p][1]);
}

static double arrival_w4(const Geo *g, const Side *sd, int kx) {
    int x = sd->w[kx];
    if (sd->na == 0) return 1 + dist(g, x, g->p);
    double best = 1e300;
    for (int i = 0; i < sd->na; i++) {
        double t = sd->ta[i] + dist(g, x, sd->a[i]);
        if (t < best) best = t;
    }
    return best;
}

static void sort_by_key(int cnt, int *idx, double *key) {
    for (int i = 1; i < cnt; i++)
        for (int m = i; m > 0 && key[m] < key[m - 1]; m--) {
            double t = key[m]; key[m] = key[m - 1]; key[m - 1] = t;
            int u = idx[m]; idx[m] = idx[m - 1]; idx[m - 1] = u;
        }
}

static Side build_side(const Geo *g, double L, double lam, int n, const double *s, int side) {
    Side sd;
    double ca[MAXN], cw[MAXN];
    sd.na = sd.nw = 0;
    for (int j = 0; j < n; j++) {
        if (j == g->p) continue;
        double d = rel_offset(s[j], s[g->p], L), c = side ? -d : d;
        if (in_window(c, side, lam, L)) { sd.w[sd.nw] = j; cw[sd.nw] = c; sd.nw++; }
        if ((side == 0 ? (c >= 0) : (c > 0)) && c <= lam) { sd.a[sd.na] = j; ca[sd.na] = c; sd.na++; }
    }
    sort_by_key(sd.na, sd.a, ca);
    sort_by_key(sd.nw, sd.w, cw);
    double t = 1;
    int last = g->p;
    for (int i = 0; i < sd.na; i++) { t += dist(g, sd.a[i], last); last = sd.a[i]; sd.ta[i] = t; }
    return sd;
}

/* best side margin; *jbest gets the number of window points the walker takes (-1 if none) */
static double side_margin(const Geo *g, const Side *sd, double lam, ServerArrival arr, int *jbest) {
    *jbest = -1;
    if (sd->nw == 0) return BIG;
    double tw = sd->na ? sd->ta[sd->na - 1] : 1, best = -1e300;
    int last = sd->na ? sd->a[sd->na - 1] : g->p;
    for (int jw = 0; jw <= sd->nw; jw++) {
        if (jw > 0) { tw += dist(g, sd->w[jw - 1], last); last = sd->w[jw - 1]; }
        if (sd->na == 0 && jw > 0 && jw < sd->nw) continue;   /* the free robot cannot also serve */
        double m = BIG;
        if (jw > 0 && 1 + lam - tw < m) m = 1 + lam - tw;
        if (jw < sd->nw) {
            double sm = -1e300;
            for (int kx = jw; kx < sd->nw; kx++) {
                double a = chordwalk(g->nm, g->pt, sd->w, kx, jw), b = chordwalk(g->nm, g->pt, sd->w, kx, sd->nw - 1);
                double v = 1 + lam - arr(g, sd, kx) - (a > b ? a : b);
                if (v > sm) sm = v;
            }
            if (sm < m) m = sm;
        }
        if (m > best) { best = m; *jbest = jw; }
    }
    return best;
}

static double point_margin(const Norm *nm, double L, double lam, int n, const double *s,
                           const double (*pt)[2], int p, ServerArrival arr) {
    Geo g = {nm, pt, p};
    double m = BIG;
    for (int side = 0; side < 2; side++) {
        Side sd = build_side(&g, L, lam, n, s, side);
        int jb;
        double v = side_margin(&g, &sd, lam, arr, &jb);
        if (v < m) m = v;
    }
    return m;
}

static double set_margin(const Norm *nm, double L, double lam, int n, const double *s,
                         const double (*pt)[2], ServerArrival arr) {
    double f = -1e300;
    for (int p = 0; p < n; p++) {
        double m = point_margin(nm, L, lam, n, s, pt, p, arr);
        if (m > f) f = m;
    }
    return f;
}

static ServerArrival lemma_rule(const char *name) {
    if (strcmp(name, "w3") == 0) return arrival_w3;
    if (strcmp(name, "w4") == 0) return arrival_w4;
    fprintf(stderr, "lemma must be w3 or w4, got %s\n", name);
    return 0;
}

static int random_start(double L, double lam, int n, double *s) {
    for (int tries = 0; tries < 100000; tries++) {
        for (int i = 0; i < n; i++) s[i] = (i % 2 == 0) ? 2 * L * urand() : s[i - 1] + L + 0.6 * (urand() - 0.5);
        for (int i = 0; i < n; i++) s[i] = fmod(s[i] + 4 * L, 2 * L);
        if (s_fails_everywhere(L, lam, n, s)) return 1;
    }
    return 0;
}

static int cmd_search_fixed(ServerArrival arr, const char *lemma, int argc, char **argv) {
    if (argc < 6) return 2;
    Norm nm;
    if (!load_norm(argv[1], &nm)) return 2;
    int n = atoi(argv[2]), restarts = atoi(argv[3]);
    long iters = atol(argv[4]);
    if (n < 3 || n > MAXN) { fprintf(stderr, "need 3 <= n <= %d\n", MAXN); return 2; }
    rng_state = (uint64_t)atoll(argv[5]) * 0x9E3779B97F4A7C15ULL + 7;
    Arcs A;
    arcs_build(&nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(&nm), gbest = 1e300, gs[MAXN];
    for (int r = 0; r < restarts; r++) {
        double s[MAXN], cs[MAXN], pt[MAXN][2], cpt[MAXN][2];
        if (!random_start(L, lam, n, s)) continue;
        for (int i = 0; i < n; i++) arcs_point(&A, s[i], &pt[i][0], &pt[i][1]);
        double cur = set_margin(&nm, L, lam, n, s, (const double(*)[2])pt, arr), sigma = 0.1;
        for (long it = 0; it < iters; it++) {
            memcpy(cs, s, sizeof(double) * n);
            int i = (int)(urand() * n);
            cs[i] = fmod(cs[i] + sigma * nrand() + 4 * L, 2 * L);
            if (!s_fails_everywhere(L, lam, n, cs)) continue;
            memcpy(cpt, pt, sizeof(pt));
            arcs_point(&A, cs[i], &cpt[i][0], &cpt[i][1]);
            double v = set_margin(&nm, L, lam, n, cs, (const double(*)[2])cpt, arr);
            if (v <= cur) { cur = v; memcpy(s, cs, sizeof(double) * n); memcpy(pt, cpt, sizeof(pt)); }
            if (it % 500 == 499) { sigma *= 0.7; if (sigma < 1e-6) sigma = 0.1; }
        }
        if (cur < gbest) { gbest = cur; memcpy(gs, s, sizeof(double) * n); }
    }
    printf("%s n=%d L=%.6f Lambda=%.6f g1=%.6f best true %s margin %+.9e at s", argv[1], n, L, lam,
           2 * lam - L - 2, lemma, gbest);
    for (int i = 0; i < n; i++) printf(" %.17g", gs[i]);
    printf("\n");
    return 0;
}

/* margin of points u[] (fractions of the perimeter) under the norm of vectors v[]; BIG + 1 if the
   set leaves the class or the vectors are not a valid norm */
static double joint_margin(int k, const double (*v)[2], int n, const double *u, ServerArrival arr,
                           double *L_out, double *lam_out, double *s_out) {
    if (!norm_vectors_ok(k, v)) return BIG + 1;
    Norm nm;
    norm_from_vectors(&nm, k, v);
    Arcs A;
    arcs_build(&nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(&nm), s[MAXN], pt[MAXN][2];
    for (int i = 0; i < n; i++) { s[i] = u[i] * 2 * L; arcs_point(&A, s[i], &pt[i][0], &pt[i][1]); }
    if (L_out) { *L_out = L; *lam_out = lam; memcpy(s_out, s, sizeof(double) * n); }
    if (!s_fails_everywhere(L, lam, n, s)) return BIG + 1;
    return set_margin(&nm, L, lam, n, s, (const double(*)[2])pt, arr);
}

static int cmd_search_joint(ServerArrival arr, const char *lemma, int argc, char **argv) {
    if (argc < 6) return 2;
    int k = atoi(argv[1]), n = atoi(argv[2]), restarts = atoi(argv[3]);
    long iters = atol(argv[4]);
    if (n < 3 || n > MAXN || k < 2 || k > MAXF / 2) { fprintf(stderr, "bad k or n\n"); return 2; }
    rng_state = (uint64_t)atoll(argv[5]) * 0x9E3779B97F4A7C15ULL + 13;
    double gbest = 1e300, gv[MAXF / 2][2], gu[MAXN];
    for (int r = 0; r < restarts; r++) {
        double v[MAXF / 2][2], cv[MAXF / 2][2], u[MAXN], cu[MAXN], cur = BIG + 1;
        for (int tries = 0; tries < 1000 && cur > BIG; tries++) {
            for (int i = 0; i < k; i++) {
                double t = M_PI * (i + 0.6 * (urand() - 0.5)) / k, len = 0.7 + 0.6 * urand();
                v[i][0] = len * cos(t); v[i][1] = len * sin(t);
            }
            for (int i = 0; i < n; i++) u[i] = (i % 2 == 0) ? urand() : fmod(u[i - 1] + 0.5 + 0.09 * (urand() - 0.5) + 1, 1);
            cur = joint_margin(k, (const double(*)[2])v, n, u, arr, 0, 0, 0);
        }
        if (cur > BIG) continue;
        double sigma = 0.05;
        for (long it = 0; it < iters; it++) {
            memcpy(cv, v, sizeof(v));
            memcpy(cu, u, sizeof(double) * n);
            if (urand() < 0.2) { int i = (int)(urand() * k); cv[i][0] += 0.5 * sigma * nrand(); cv[i][1] += 0.5 * sigma * nrand(); }
            else { int i = (int)(urand() * n); cu[i] = fmod(cu[i] + sigma * nrand() + 2, 1); }
            double val = joint_margin(k, (const double(*)[2])cv, n, cu, arr, 0, 0, 0);
            if (val <= cur) { cur = val; memcpy(v, cv, sizeof(v)); memcpy(u, cu, sizeof(double) * n); }
            if (it % 500 == 499) { sigma *= 0.7; if (sigma < 1e-6) sigma = 0.05; }
        }
        if (cur < gbest) { gbest = cur; memcpy(gv, v, sizeof(v)); memcpy(gu, u, sizeof(double) * n); }
    }
    if (gbest > BIG) { printf("no start found\n"); return 1; }
    double L, lam, s[MAXN];
    joint_margin(k, (const double(*)[2])gv, n, gu, arr, &L, &lam, s);
    printf("# nsearch %s k=%d n=%d: best true %s margin %+.9e  L=%.9f Lambda=%.9f g1=%.9f\n", lemma, k, n, lemma,
           gbest, L, lam, 2 * lam - L - 2);
    printf("norm %d\n", k);
    for (int i = 0; i < k; i++) printf("%.17g %.17g\n", gv[i][0], gv[i][1]);
    printf("s");
    for (int i = 0; i < n; i++) printf(" %.17g", s[i]);
    printf("\n");
    return 0;
}

static int cmd_local(ServerArrival arr, int argc, char **argv) {
    Norm nm;
    if (argc < 6 || !load_norm(argv[1], &nm)) return 2;
    rng_state = (uint64_t)atoll(argv[2]) * 0x9E3779B97F4A7C15ULL + 11;
    long rounds = atol(argv[3]);
    int n = argc - 4;
    if (n > MAXN) return 2;
    Arcs A;
    arcs_build(&nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(&nm), s[MAXN], cs[MAXN], pt[MAXN][2], cpt[MAXN][2];
    for (int i = 0; i < n; i++) { s[i] = atof(argv[4 + i]); arcs_point(&A, s[i], &pt[i][0], &pt[i][1]); }
    double cur = set_margin(&nm, L, lam, n, s, (const double(*)[2])pt, arr);
    printf("start %+.12e  S fails everywhere %d\n", cur, s_fails_everywhere(L, lam, n, s));
    for (long r = 0; r < rounds; r++) {
        double sc = pow(10.0, -2.0 - 6.0 * urand());
        for (int i = 0; i < n; i++) { cs[i] = fmod(s[i] + sc * nrand() + 4 * L, 2 * L); arcs_point(&A, cs[i], &cpt[i][0], &cpt[i][1]); }
        if (!s_fails_everywhere(L, lam, n, cs)) continue;
        double v = set_margin(&nm, L, lam, n, cs, (const double(*)[2])cpt, arr);
        if (v < cur) { cur = v; memcpy(s, cs, sizeof(double) * n); memcpy(pt, cpt, sizeof(pt)); }
    }
    printf("end %+.12e at s", cur);
    for (int i = 0; i < n; i++) printf(" %.17g", s[i]);
    printf("\n");
    return 0;
}

static int cmd_eval(ServerArrival arr, int argc, char **argv) {
    Norm nm;
    if (argc < 3 || !load_norm(argv[1], &nm)) return 2;
    int n = argc - 2;
    if (n > MAXN) return 2;
    Arcs A;
    arcs_build(&nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(&nm), s[MAXN], pt[MAXN][2];
    for (int i = 0; i < n; i++) { s[i] = atof(argv[2 + i]); arcs_point(&A, s[i], &pt[i][0], &pt[i][1]); }
    printf("L %.9f Lambda %.9f beta %.9f g1 %.9f  S fails everywhere %d\n", L, lam, L - lam, 2 * lam - L - 2,
           s_fails_everywhere(L, lam, n, s));
    for (int p = 0; p < n; p++) {
        Geo g = {&nm, (const double(*)[2])pt, p};
        printf("p %2d s %.9f:", p, s[p]);
        for (int side = 0; side < 2; side++) {
            Side sd = build_side(&g, L, lam, n, s, side);
            int jb;
            double v = side_margin(&g, &sd, lam, arr, &jb);
            printf("  side %c |A| %d |C| %d margin %+.6f walker takes %d", side ? '-' : '+', sd.na, sd.nw, v, jb);
        }
        printf("  -> %+.6f\n", point_margin(&nm, L, lam, n, s, (const double(*)[2])pt, p, arr));
    }
    printf("set margin %+.12e\n", set_margin(&nm, L, lam, n, s, (const double(*)[2])pt, arr));
    return 0;
}

#ifndef TRUE_MARGIN_NO_MAIN
int main(int argc, char **argv) {
    if (argc > 2) {
        ServerArrival arr = lemma_rule(argv[2]);
        if (!arr) return 2;
        if (strcmp(argv[1], "search") == 0) return cmd_search_fixed(arr, argv[2], argc - 2, argv + 2);
        if (strcmp(argv[1], "nsearch") == 0) return cmd_search_joint(arr, argv[2], argc - 2, argv + 2);
        if (strcmp(argv[1], "local") == 0) return cmd_local(arr, argc - 2, argv + 2);
        if (strcmp(argv[1], "eval") == 0) return cmd_eval(arr, argc - 2, argv + 2);
    }
    fprintf(stderr, "usage: true_margin search|nsearch|local|eval <w3|w4> ... (see the header)\n");
    return 2;
}
#endif
