/*
 * Freeze-tag wake-up time in a normed plane: exact optimum by dynamic
 * programming over subsets, and a randomized search for point sets with a
 * large optimum (candidate counterexamples to Conjecture 6 of Bonichon,
 * Casteigts, Gavoille, Hanusse, arXiv 2402.03258).
 *
 * Model. One awake robot sits at the origin, n sleeping robots sit in the
 * unit disk of a norm eta. Awake robots move at unit speed; a robot that is
 * reached wakes up and moves too. The makespan of a schedule is the time when
 * the last robot wakes up. Equivalently: a wake-up tree rooted at the origin,
 * root with one child, every other node with at most two children, makespan =
 * longest weighted root-leaf path.
 *
 * Recurrences (p is a position, S a set of sleeping robots, p not in S):
 *   one(p, S) = min_{q in S} d(p, q) + two(q, S \ {q}),  one(p, {}) = 0
 *   two(p, S) = min over splits S = T + U of max(one(p, T), one(p, U))
 * The optimum for an instance is one(origin, all).
 *
 * Norms: "l2", or a centrally symmetric polygon given by facet normals a_i
 * with unit disk {x : a_i . x <= 1}, so eta(x) = max_i a_i . x.
 *
 * Usage:
 *   ftp lambda <norm>          print Lambda(eta)
 *   ftp eval <norm>            read n, then n lines "x y"; print optimum and tree
 *   ftp unif <norm> <n>        optimum for n points equally spaced on the boundary
 *   ftp search <norm> <n> <seed> <restarts> <iters>
 *                              print the best configuration found
 * <norm> is l2, l1, linf, hex (max(|x|,|y|,|x-y|), affine regular hexagon),
 * or poly:<k> for a regular 2k-gon inscribed in the unit circle.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 20
#define MAXF 64

typedef struct {
    int is_l2;
    int nf;              /* number of facet normals */
    double a[MAXF][2];   /* facet normals */
} Norm;

static double norm_eval(const Norm *nm, double x, double y) {
    if (nm->is_l2) return sqrt(x * x + y * y);
    double m = -1e300;
    for (int i = 0; i < nm->nf; i++) {
        double v = nm->a[i][0] * x + nm->a[i][1] * y;
        if (v > m) m = v;
    }
    return m;
}

static void add_facet(Norm *nm, double ax, double ay) {
    if (nm->nf + 2 > MAXF) { fprintf(stderr, "too many facets\n"); exit(2); }
    nm->a[nm->nf][0] = ax; nm->a[nm->nf][1] = ay; nm->nf++;
    nm->a[nm->nf][0] = -ax; nm->a[nm->nf][1] = -ay; nm->nf++;
}

static Norm parse_norm(const char *s) {
    Norm nm;
    memset(&nm, 0, sizeof nm);
    if (strcmp(s, "l2") == 0) { nm.is_l2 = 1; return nm; }
    if (strcmp(s, "l1") == 0) { add_facet(&nm, 1, 1); add_facet(&nm, 1, -1); return nm; }
    if (strcmp(s, "linf") == 0) { add_facet(&nm, 1, 0); add_facet(&nm, 0, 1); return nm; }
    if (strcmp(s, "hex") == 0) { add_facet(&nm, 1, 0); add_facet(&nm, 0, 1); add_facet(&nm, 1, -1); return nm; }
    if (strncmp(s, "poly:", 5) == 0) {
        int k = atoi(s + 5);
        if (k < 2 || 2 * k > MAXF) { fprintf(stderr, "bad polygon size\n"); exit(2); }
        double h = cos(M_PI / (2 * k));   /* inradius of the 2k-gon */
        for (int j = 0; j < k; j++) {
            double t = (j + 0.5) * M_PI / k;
            add_facet(&nm, cos(t) / h, sin(t) / h);
        }
        return nm;
    }
    fprintf(stderr, "unknown norm %s\n", s);
    exit(2);
}

/* Half-perimeter of the largest inscribed parallelogram:
 * sup over u, v in the unit disk of eta(u+v) + eta(u-v). For a polygon the
 * function is convex in u and in v, so the sup is attained at vertices. For
 * l2 the value is 2*sqrt(2). */
static double lambda_norm(const Norm *nm) {
    if (nm->is_l2) return 2.0 * sqrt(2.0);
    int nf = nm->nf, nv = 0;
    double vx[MAXF * MAXF], vy[MAXF * MAXF];
    /* vertices: intersections of facet lines that lie in the disk
     * (normals may be redundant, so consecutive ones need not meet at a vertex) */
    for (int i = 0; i < nf; i++)
        for (int j = i + 1; j < nf; j++) {
            const double *p = nm->a[i], *q = nm->a[j];
            double det = p[0] * q[1] - p[1] * q[0];
            if (fabs(det) < 1e-12) continue;
            double x = (q[1] - p[1]) / det, y = (p[0] - q[0]) / det;
            if (norm_eval(nm, x, y) <= 1 + 1e-9) { vx[nv] = x; vy[nv] = y; nv++; }
        }
    double best = 0;
    for (int i = 0; i < nv; i++)
        for (int j = 0; j < nv; j++) {
            double v = norm_eval(nm, vx[i] + vx[j], vy[i] + vy[j]) +
                       norm_eval(nm, vx[i] - vx[j], vy[i] - vy[j]);
            if (v > best) best = v;
        }
    return best;
}

typedef struct {
    int n;
    double d[MAXN + 1][MAXN + 1];  /* index n is the origin */
    double *one;                   /* (n+1) * 2^n */
    double *two;
} Solver;

static void solver_alloc(Solver *s, int n) {
    size_t sz = (size_t)(n + 1) << n;
    s->n = n;
    s->one = malloc(sz * sizeof(double));
    s->two = malloc(sz * sizeof(double));
    if (!s->one || !s->two) { fprintf(stderr, "out of memory\n"); exit(2); }
}

static void solver_set_points(Solver *s, const Norm *nm, const double (*pt)[2]) {
    int n = s->n;
    for (int i = 0; i <= n; i++) {
        double xi = i < n ? pt[i][0] : 0, yi = i < n ? pt[i][1] : 0;
        for (int j = 0; j <= n; j++) {
            double xj = j < n ? pt[j][0] : 0, yj = j < n ? pt[j][1] : 0;
            s->d[i][j] = norm_eval(nm, xj - xi, yj - yi);
        }
    }
}

/* Fills the tables and returns one(origin, all). */
static double solver_run(Solver *s) {
    int n = s->n;
    uint32_t full = (1u << n) - 1;
    size_t stride = (size_t)1 << n;
    for (int p = 0; p <= n; p++) { s->one[p * stride] = 0; s->two[p * stride] = 0; }
    for (uint32_t S = 1; S <= full; S++) {
        uint32_t low = S & (~S + 1), rest = S ^ low;
        for (int p = 0; p <= n; p++) {
            if (p < n && (S >> p & 1)) continue;
            if (p == n && S != full) continue;   /* the origin is used only at the start */
            double best = 1e300;
            for (uint32_t R = S; R; R &= R - 1) {
                int q = __builtin_ctz(R);
                double v = s->d[p][q] + s->two[q * stride + (S ^ (1u << q))];
                if (v < best) best = v;
            }
            s->one[p * stride + S] = best;
        }
        for (int p = 0; p < n; p++) {
            if (S >> p & 1) continue;
            const double *op = s->one + p * stride;
            double best = op[S];                 /* split with an empty part */
            if (rest) {
                /* T = sub | low, U = rest ^ sub, sub over proper submasks of rest */
                for (uint32_t sub = (rest - 1) & rest;; sub = (sub - 1) & rest) {
                    double a = op[sub | low], b = op[rest ^ sub];
                    double v = a > b ? a : b;
                    if (v < best) best = v;
                    if (sub == 0) break;
                }
            }
            s->two[p * stride + S] = best;
        }
    }
    return s->one[n * stride + full];
}

static void print_one(const Solver *s, int p, uint32_t S, double t0);

static void print_two(const Solver *s, int p, uint32_t S, double t0) {
    if (!S) return;
    size_t stride = (size_t)1 << s->n;
    const double *op = s->one + p * stride;
    double target = s->two[p * stride + S];
    uint32_t low = S & (~S + 1), rest = S ^ low;
    for (uint32_t sub = rest;; sub = (sub - 1) & rest) {
        double a = op[sub | low], b = sub == rest ? 0 : op[rest ^ sub];
        double v = a > b ? a : b;
        if (fabs(v - target) < 1e-12) {
            print_one(s, p, sub | low, t0);
            if (sub != rest) print_one(s, p, rest ^ sub, t0);
            return;
        }
        if (sub == 0) break;
    }
}

static void print_one(const Solver *s, int p, uint32_t S, double t0) {
    size_t stride = (size_t)1 << s->n;
    double target = s->one[p * stride + S];
    for (uint32_t R = S; R; R &= R - 1) {
        int q = __builtin_ctz(R);
        double v = s->d[p][q] + s->two[q * stride + (S ^ (1u << q))];
        if (fabs(v - target) < 1e-12) {
            if (p == s->n) printf("  O -> %d  at %.6f\n", q, t0 + s->d[p][q]);
            else printf("  %d -> %d  at %.6f\n", p, q, t0 + s->d[p][q]);
            print_two(s, q, S ^ (1u << q), t0 + s->d[p][q]);
            return;
        }
    }
}

/* xorshift64* */
static uint64_t rng_state;
static double urand(void) {
    rng_state ^= rng_state >> 12; rng_state ^= rng_state << 25; rng_state ^= rng_state >> 27;
    return (double)((rng_state * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
}
static double nrand(void) {
    double u = urand(), v = urand();
    if (u < 1e-300) u = 1e-300;
    return sqrt(-2 * log(u)) * cos(2 * M_PI * v);
}

static void clamp_to_disk(const Norm *nm, double *x, double *y) {
    double r = norm_eval(nm, *x, *y);
    if (r > 1) { *x /= r; *y /= r; }
}

static void random_point(const Norm *nm, double *x, double *y, int on_boundary) {
    double t = 2 * M_PI * urand();
    double cx = cos(t), cy = sin(t);
    double r = norm_eval(nm, cx, cy);
    double rad = on_boundary ? 1.0 : sqrt(urand());
    *x = cx / r * rad; *y = cy / r * rad;
}

static void init_points(const Norm *nm, int n, double (*pt)[2]);

/* Random-restart (1+1) local search maximizing the optimal makespan. */
static int cmd_search(const Norm *nm, int n, uint64_t seed, int restarts, long iters) {
    Solver s;
    solver_alloc(&s, n);
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 1;
    double lam = lambda_norm(nm);
    double best_all = 0;
    double pt[MAXN][2], cand[MAXN][2], bestpt[MAXN][2];
    for (int r = 0; r < restarts; r++) {
        int mode = r % 3;  /* 0: all on the boundary, 1: uniform in the disk, 2: vertices or mixed */
        if (mode == 2) init_points(nm, n, pt);
        else
            for (int i = 0; i < n; i++) random_point(nm, &pt[i][0], &pt[i][1], mode == 0);
        solver_set_points(&s, nm, (const double(*)[2])pt);
        double cur = solver_run(&s);
        double sigma = 0.2;
        long accepted = 0, tried = 0;
        for (long it = 0; it < iters; it++) {
            memcpy(cand, pt, sizeof(double) * 2 * n);
            int k = urand() < 0.7 ? 1 : n;   /* move one point or all of them */
            for (int m = 0; m < k; m++) {
                int i = k == 1 ? (int)(urand() * n) : m;
                if (urand() < 0.05) {
                    random_point(nm, &cand[i][0], &cand[i][1], urand() < 0.5);
                } else {
                    cand[i][0] += sigma * nrand();
                    cand[i][1] += sigma * nrand();
                    clamp_to_disk(nm, &cand[i][0], &cand[i][1]);
                }
            }
            solver_set_points(&s, nm, (const double(*)[2])cand);
            double v = solver_run(&s);
            tried++;
            if (v >= cur) {
                if (v > cur) accepted++;
                cur = v;
                memcpy(pt, cand, sizeof(double) * 2 * n);
            }
            if (tried == 200) {   /* 1/5 rule on strict improvements */
                if (accepted * 5 > tried) sigma *= 1.5; else sigma *= 0.7;
                if (sigma < 1e-7) sigma = 0.2;
                if (sigma > 1) sigma = 1;
                tried = accepted = 0;
            }
        }
        printf("restart %d best %.12f target %.12f gap %+.3e\n", r, cur, 1 + lam, cur - 1 - lam);
        if (cur > best_all) { best_all = cur; memcpy(bestpt, pt, sizeof(double) * 2 * n); }
        fflush(stdout);
    }
    printf("BEST %.12f target %.12f\n", best_all, 1 + lam);
    printf("%d\n", n);
    for (int i = 0; i < n; i++) printf("%.17g %.17g\n", bestpt[i][0], bestpt[i][1]);
    return 0;
}

static void norm_from_vectors(Norm *nm, int k, const double (*v)[2]) {
    memset(nm, 0, sizeof *nm);
    for (int i = 0; i < k; i++) add_facet(nm, v[i][0], v[i][1]);
}

/* Normalize the vectors so that the disk is not degenerate: rescale by the
 * largest Euclidean length; returns 0 when the vectors do not span the plane. */
static int norm_vectors_ok(int k, const double (*v)[2]) {
    double m = 0;
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++) {
            double det = fabs(v[i][0] * v[j][1] - v[i][1] * v[j][0]);
            double li = hypot(v[i][0], v[i][1]), lj = hypot(v[j][0], v[j][1]);
            if (li > 0 && lj > 0 && det / (li * lj) > m) m = det / (li * lj);
        }
    return m > 0.05;   /* keep the disk from becoming a thin strip */
}

static void clamp_all(const Norm *nm, int n, double (*pt)[2]) {
    for (int i = 0; i < n; i++) clamp_to_disk(nm, &pt[i][0], &pt[i][1]);
}

/* Boundary vertices of a polygonal disk (deduplicated). */
static int norm_vertices(const Norm *nm, double (*out)[2]) {
    int nv = 0;
    for (int i = 0; i < nm->nf; i++)
        for (int j = i + 1; j < nm->nf; j++) {
            const double *p = nm->a[i], *q = nm->a[j];
            double det = p[0] * q[1] - p[1] * q[0];
            if (fabs(det) < 1e-12) continue;
            double x = (q[1] - p[1]) / det, y = (p[0] - q[0]) / det;
            if (norm_eval(nm, x, y) > 1 + 1e-9) continue;
            int dup = 0;
            for (int m = 0; m < nv; m++)
                if (fabs(out[m][0] - x) + fabs(out[m][1] - y) < 1e-9) dup = 1;
            if (!dup && nv < MAXF) { out[nv][0] = x; out[nv][1] = y; nv++; }
        }
    return nv;
}

/* Initial points: with probability 1/2 a random subset of the disk vertices
 * (slightly jittered), the rest random on the boundary or inside. */
static void init_points(const Norm *nm, int n, double (*pt)[2]) {
    double vert[MAXF][2];
    int nv = nm->is_l2 ? 0 : norm_vertices(nm, vert);
    int use_vert = nv > 0 && urand() < 0.5;
    for (int i = 0; i < n; i++) {
        if (use_vert && urand() < 0.8) {
            int j = (int)(urand() * nv);
            pt[i][0] = vert[j][0] * (1 - 0.01 * urand()) + 0.01 * nrand();
            pt[i][1] = vert[j][1] * (1 - 0.01 * urand()) + 0.01 * nrand();
            clamp_to_disk(nm, &pt[i][0], &pt[i][1]);
        } else {
            random_point(nm, &pt[i][0], &pt[i][1], urand() < 0.6);
        }
    }
}

static void print_config(int k, const double (*v)[2], int n, const double (*pt)[2]) {
    printf("norm %d\n", k);
    for (int i = 0; i < k; i++) printf("%.17g %.17g\n", v[i][0], v[i][1]);
    printf("%d\n", n);
    for (int i = 0; i < n; i++) printf("%.17g %.17g\n", pt[i][0], pt[i][1]);
}

/* Joint search over norms eta(x) = max_i |a_i . x| (k vectors) and n points,
 * maximizing optimum(points) - 1 - Lambda(eta). A positive gap is a candidate
 * counterexample to Conjecture 6. */
static int boundary_only = 0;   /* nsearch ... boundary: keep every point on the unit circle of eta */

static void push_to_boundary(const Norm *nm, int n, double (*pt)[2]) {
    for (int i = 0; i < n; i++) {
        double r = norm_eval(nm, pt[i][0], pt[i][1]);
        if (r < 1e-12) { pt[i][0] = 1; pt[i][1] = 0; r = norm_eval(nm, 1, 0); }
        pt[i][0] /= r; pt[i][1] /= r;
    }
}

static int cmd_nsearch(int n, int k, uint64_t seed, int restarts, long iters) {
    Solver s;
    solver_alloc(&s, n);
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 7;
    double best_all = -1e300;
    double v[MAXF / 2][2], cv[MAXF / 2][2], bv[MAXF / 2][2];
    double pt[MAXN][2], cand[MAXN][2], bestpt[MAXN][2];
    for (int r = 0; r < restarts; r++) {
        do {
            for (int i = 0; i < k; i++) {
                double t = M_PI * (i + 0.6 * (urand() - 0.5)) / k, len = 0.7 + 0.6 * urand();
                v[i][0] = len * cos(t); v[i][1] = len * sin(t);
            }
        } while (!norm_vectors_ok(k, (const double(*)[2])v));
        Norm nm;
        norm_from_vectors(&nm, k, (const double(*)[2])v);
        init_points(&nm, n, pt);
        if (boundary_only) push_to_boundary(&nm, n, pt);
        solver_set_points(&s, &nm, (const double(*)[2])pt);
        double cur = solver_run(&s) - 1 - lambda_norm(&nm);
        double sigma = 0.2;
        long accepted = 0, tried = 0;
        for (long it = 0; it < iters; it++) {
            memcpy(cand, pt, sizeof(double) * 2 * n);
            memcpy(cv, v, sizeof(double) * 2 * k);
            double u = urand();
            if (u < 0.25) {          /* move the norm */
                int i = (int)(urand() * k);
                cv[i][0] += 0.5 * sigma * nrand();
                cv[i][1] += 0.5 * sigma * nrand();
                if (!norm_vectors_ok(k, (const double(*)[2])cv)) continue;
            } else {                 /* move points */
                int all = u > 0.85;
                for (int m = 0; m < (all ? n : 1); m++) {
                    int i = all ? m : (int)(urand() * n);
                    cand[i][0] += sigma * nrand();
                    cand[i][1] += sigma * nrand();
                }
            }
            Norm cn;
            norm_from_vectors(&cn, k, (const double(*)[2])cv);
            if (boundary_only) push_to_boundary(&cn, n, cand);
            else clamp_all(&cn, n, cand);
            solver_set_points(&s, &cn, (const double(*)[2])cand);
            double val = solver_run(&s) - 1 - lambda_norm(&cn);
            tried++;
            if (val >= cur) {
                if (val > cur) accepted++;
                cur = val;
                memcpy(pt, cand, sizeof(double) * 2 * n);
                memcpy(v, cv, sizeof(double) * 2 * k);
            }
            if (tried == 200) {
                if (accepted * 5 > tried) sigma *= 1.5; else sigma *= 0.7;
                if (sigma < 1e-7) sigma = 0.2;
                if (sigma > 1) sigma = 1;
                tried = accepted = 0;
            }
        }
        printf("restart %d gap %+.6e\n", r, cur);
        if (cur > best_all) {
            best_all = cur;
            memcpy(bestpt, pt, sizeof(double) * 2 * n);
            memcpy(bv, v, sizeof(double) * 2 * k);
        }
        fflush(stdout);
    }
    printf("BEST gap %+.12e\n", best_all);
    print_config(k, (const double(*)[2])bv, n, (const double(*)[2])bestpt);
    return 0;
}

/* Half-arc claim: one awake robot at a boundary point v, sleeping robots on the
 * counterclockwise half of the unit circle from v to -v (directions theta_v ..
 * theta_v + pi). Searches norms, v and the points, maximizing optimum - Lambda.
 * A positive value refutes the claim "one robot at v wakes any such set by Lambda". */
static void boundary_point(const Norm *nm, double t, double *x, double *y) {
    double cx = cos(t), cy = sin(t), r = norm_eval(nm, cx, cy);
    *x = cx / r; *y = cy / r;
}

static double half_arc_value(Solver *s, const Norm *nm, double tv, int n, const double *phi) {
    double vx, vy, pt[MAXN][2];
    boundary_point(nm, tv, &vx, &vy);
    for (int i = 0; i < n; i++) {
        double x, y;
        boundary_point(nm, tv + phi[i], &x, &y);
        pt[i][0] = x - vx; pt[i][1] = y - vy;   /* root (index n) sits at v */
    }
    solver_set_points(s, nm, (const double(*)[2])pt);
    return solver_run(s) - lambda_norm(nm);
}

static int cmd_hsearch(int n, int k, uint64_t seed, int restarts, long iters) {
    Solver s;
    solver_alloc(&s, n);
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 11;
    double best_all = -1e300, bv[MAXF / 2][2], btv = 0, bphi[MAXN];
    for (int r = 0; r < restarts; r++) {
        double v[MAXF / 2][2], cv[MAXF / 2][2], phi[MAXN], cphi[MAXN], tv, ctv;
        do {
            for (int i = 0; i < k; i++) {
                double t = M_PI * (i + 0.6 * (urand() - 0.5)) / k, len = 0.7 + 0.6 * urand();
                v[i][0] = len * cos(t); v[i][1] = len * sin(t);
            }
        } while (!norm_vectors_ok(k, (const double(*)[2])v));
        tv = 2 * M_PI * urand();
        for (int i = 0; i < n; i++) phi[i] = M_PI * urand();
        if (urand() < 0.3) phi[n - 1] = M_PI;   /* often include -v itself */
        Norm nm;
        norm_from_vectors(&nm, k, (const double(*)[2])v);
        double cur = half_arc_value(&s, &nm, tv, n, phi), sigma = 0.3;
        long acc = 0, tried = 0;
        for (long it = 0; it < iters; it++) {
            memcpy(cv, v, sizeof(double) * 2 * k);
            memcpy(cphi, phi, sizeof(double) * n);
            ctv = tv;
            double u = urand();
            if (u < 0.2) {
                int i = (int)(urand() * k);
                cv[i][0] += 0.5 * sigma * nrand(); cv[i][1] += 0.5 * sigma * nrand();
                if (!norm_vectors_ok(k, (const double(*)[2])cv)) continue;
            } else if (u < 0.3) {
                ctv += sigma * nrand();
            } else {
                int all = u > 0.85;
                for (int m = 0; m < (all ? n : 1); m++) {
                    int i = all ? m : (int)(urand() * n);
                    cphi[i] += sigma * nrand();
                    if (cphi[i] < 0) cphi[i] = 0;
                    if (cphi[i] > M_PI) cphi[i] = M_PI;
                }
            }
            Norm cn;
            norm_from_vectors(&cn, k, (const double(*)[2])cv);
            double val = half_arc_value(&s, &cn, ctv, n, cphi);
            tried++;
            if (val >= cur) {
                if (val > cur) acc++;
                cur = val; tv = ctv;
                memcpy(v, cv, sizeof(double) * 2 * k);
                memcpy(phi, cphi, sizeof(double) * n);
            }
            if (tried == 200) {
                if (acc * 5 > tried) sigma *= 1.5; else sigma *= 0.7;
                if (sigma < 1e-7) sigma = 0.3;
                if (sigma > 1.5) sigma = 1.5;
                tried = acc = 0;
            }
        }
        printf("restart %d value %+.6e\n", r, cur);
        fflush(stdout);
        if (cur > best_all) {
            best_all = cur; btv = tv;
            memcpy(bv, v, sizeof(double) * 2 * k);
            memcpy(bphi, phi, sizeof(double) * n);
        }
    }
    printf("BEST value %+.12e\n", best_all);
    printf("norm %d\n", k);
    for (int i = 0; i < k; i++) printf("%.17g %.17g\n", bv[i][0], bv[i][1]);
    printf("theta_v %.17g\nphi", btv);
    for (int i = 0; i < n; i++) printf(" %.17g", bphi[i]);
    printf("\n");
    return 0;
}

/* Split strategy on the boundary: points at angles th[0..n-1] on the unit circle.
 * For a first point p, one robot takes the open ccw half (p, -p], the other the
 * cw half; value(p) = max of the two one-robot optima. Returns
 * min_p value(p) - Lambda, i.e. how far the best "half-arc split" stays below Lambda. */
static Solver split_solvers[MAXN + 1];
static int split_ready[MAXN + 1];

static double one_robot_from(const Norm *nm, double px, double py, int m, const double (*pts)[2]) {
    if (m == 0) return 0;
    if (!split_ready[m]) { solver_alloc(&split_solvers[m], m); split_ready[m] = 1; }
    double rel[MAXN][2];
    for (int i = 0; i < m; i++) { rel[i][0] = pts[i][0] - px; rel[i][1] = pts[i][1] - py; }
    solver_set_points(&split_solvers[m], nm, (const double(*)[2])rel);
    return solver_run(&split_solvers[m]);
}

/* first-point rule for split_value: 0 = best p (oracle); 1 = ccw endpoint of the
 * largest chord gap; 2 = cw endpoint of it; 3 = point angularly closest to the
 * antipode of the middle of the largest gap (in the norm's boundary parameter). */
static int split_rule = 0;

static int rule_point(const Norm *nm, int n, const double *th, const double (*pt)[2]) {
    int ord[MAXN];
    for (int i = 0; i < n; i++) ord[i] = i;
    double a[MAXN];
    for (int i = 0; i < n; i++) { a[i] = fmod(th[i], 2 * M_PI); if (a[i] < 0) a[i] += 2 * M_PI; }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (a[ord[j]] < a[ord[i]]) { int t = ord[i]; ord[i] = ord[j]; ord[j] = t; }
    int gi = 0; double g = -1;
    for (int i = 0; i < n; i++) {
        int x = ord[i], y = ord[(i + 1) % n];
        double c = norm_eval(nm, pt[y][0] - pt[x][0], pt[y][1] - pt[x][1]);
        if (c > g) { g = c; gi = i; }
    }
    int x = ord[gi], y = ord[(gi + 1) % n];   /* gap from x (cw end) to y (ccw end) */
    if (split_rule == 1) return y;
    if (split_rule == 2) return x;
    double ax = a[x], ay = a[y];
    if (ay <= ax) ay += 2 * M_PI;
    double target = fmod(0.5 * (ax + ay) + M_PI, 2 * M_PI);
    int best = 0; double bd = 1e300;
    for (int i = 0; i < n; i++) {
        double d = fabs(fmod(a[i] - target + 3 * M_PI, 2 * M_PI) - M_PI);
        if (d < bd) { bd = d; best = i; }
    }
    return best;
}

static double split_value(const Norm *nm, int n, const double *th) {
    double pt[MAXN][2];
    for (int i = 0; i < n; i++) boundary_point(nm, th[i], &pt[i][0], &pt[i][1]);
    double best = 1e300;
    int only = split_rule ? rule_point(nm, n, th, (const double(*)[2])pt) : -1;
    for (int p = 0; p < n; p++) {
        if (only >= 0 && p != only) continue;
        double hp[MAXN][2], hm[MAXN][2];
        int a = 0, b = 0;
        for (int j = 0; j < n; j++) {
            if (j == p) continue;
            double d = fmod(th[j] - th[p], 2 * M_PI);
            if (d < 0) d += 2 * M_PI;
            if (d > 0 && d <= M_PI) { hp[a][0] = pt[j][0]; hp[a][1] = pt[j][1]; a++; }
            else { hm[b][0] = pt[j][0]; hm[b][1] = pt[j][1]; b++; }
        }
        double va = one_robot_from(nm, pt[p][0], pt[p][1], a, (const double(*)[2])hp);
        double vb = one_robot_from(nm, pt[p][0], pt[p][1], b, (const double(*)[2])hm);
        double v = va > vb ? va : vb;
        if (v < best) best = v;
    }
    return best - lambda_norm(nm);
}

static int cmd_ssearch(int n, int k, uint64_t seed, int restarts, long iters) {
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 13;
    double best_all = -1e300, bv[MAXF / 2][2], bth[MAXN];
    for (int r = 0; r < restarts; r++) {
        double v[MAXF / 2][2], cv[MAXF / 2][2], th[MAXN], cth[MAXN];
        do {
            for (int i = 0; i < k; i++) {
                double t = M_PI * (i + 0.6 * (urand() - 0.5)) / k, len = 0.7 + 0.6 * urand();
                v[i][0] = len * cos(t); v[i][1] = len * sin(t);
            }
        } while (!norm_vectors_ok(k, (const double(*)[2])v));
        for (int i = 0; i < n; i++) th[i] = 2 * M_PI * urand();
        Norm nm;
        norm_from_vectors(&nm, k, (const double(*)[2])v);
        double cur = split_value(&nm, n, th), sigma = 0.3;
        long acc = 0, tried = 0;
        for (long it = 0; it < iters; it++) {
            memcpy(cv, v, sizeof(double) * 2 * k);
            memcpy(cth, th, sizeof(double) * n);
            double u = urand();
            if (u < 0.2) {
                int i = (int)(urand() * k);
                cv[i][0] += 0.5 * sigma * nrand(); cv[i][1] += 0.5 * sigma * nrand();
                if (!norm_vectors_ok(k, (const double(*)[2])cv)) continue;
            } else {
                int all = u > 0.85;
                for (int m = 0; m < (all ? n : 1); m++) {
                    int i = all ? m : (int)(urand() * n);
                    cth[i] += sigma * nrand();
                }
            }
            Norm cn;
            norm_from_vectors(&cn, k, (const double(*)[2])cv);
            double val = split_value(&cn, n, cth);
            tried++;
            if (val >= cur) {
                if (val > cur) acc++;
                cur = val;
                memcpy(v, cv, sizeof(double) * 2 * k);
                memcpy(th, cth, sizeof(double) * n);
            }
            if (tried == 200) {
                if (acc * 5 > tried) sigma *= 1.5; else sigma *= 0.7;
                if (sigma < 1e-7) sigma = 0.3;
                if (sigma > 1.5) sigma = 1.5;
                tried = acc = 0;
            }
        }
        printf("restart %d value %+.6e\n", r, cur);
        fflush(stdout);
        if (cur > best_all) { best_all = cur; memcpy(bv, v, sizeof(double) * 2 * k); memcpy(bth, th, sizeof(double) * n); }
    }
    printf("BEST value %+.12e\n", best_all);
    printf("norm %d\n", k);
    for (int i = 0; i < k; i++) printf("%.17g %.17g\n", bv[i][0], bv[i][1]);
    printf("theta");
    for (int i = 0; i < n; i++) printf(" %.17g", bth[i]);
    printf("\n");
    return 0;
}

/* Half-perimeter of the unit disk measured in its own norm. */
static double half_perimeter(const Norm *nm) {
    double vert[MAXF][2];
    int nv = norm_vertices(nm, vert);
    double ang[MAXF];
    int idx[MAXF];
    for (int i = 0; i < nv; i++) { ang[i] = atan2(vert[i][1], vert[i][0]); idx[i] = i; }
    for (int i = 0; i < nv; i++)
        for (int j = i + 1; j < nv; j++)
            if (ang[idx[j]] < ang[idx[i]]) { int t = idx[i]; idx[i] = idx[j]; idx[j] = t; }
    double per = 0;
    for (int i = 0; i < nv; i++) {
        const double *a = vert[idx[i]], *b = vert[idx[(i + 1) % nv]];
        per += norm_eval(nm, b[0] - a[0], b[1] - a[1]);
    }
    return per / 2;
}

/* Search norms minimizing g0 = 3 Lambda - 2 L - 2 (Case I threshold). */
static int cmd_gsearch(int k, uint64_t seed, int restarts, long iters) {
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 17;
    double best = 1e300, bL = 0, bLam = 0, bv[MAXF / 2][2];
    for (int r = 0; r < restarts; r++) {
        double v[MAXF / 2][2], cv[MAXF / 2][2];
        do {
            for (int i = 0; i < k; i++) {
                double t = M_PI * (i + 0.6 * (urand() - 0.5)) / k, len = 0.7 + 0.6 * urand();
                v[i][0] = len * cos(t); v[i][1] = len * sin(t);
            }
        } while (!norm_vectors_ok(k, (const double(*)[2])v));
        Norm nm;
        norm_from_vectors(&nm, k, (const double(*)[2])v);
        double cur = 3 * lambda_norm(&nm) - 2 * half_perimeter(&nm) - 2, sigma = 0.2;
        for (long it = 0; it < iters; it++) {
            memcpy(cv, v, sizeof(double) * 2 * k);
            int i = (int)(urand() * k);
            cv[i][0] += sigma * nrand(); cv[i][1] += sigma * nrand();
            if (!norm_vectors_ok(k, (const double(*)[2])cv)) continue;
            Norm cn;
            norm_from_vectors(&cn, k, (const double(*)[2])cv);
            double val = 3 * lambda_norm(&cn) - 2 * half_perimeter(&cn) - 2;
            if (val <= cur) { cur = val; memcpy(v, cv, sizeof(double) * 2 * k); }
            if (it % 500 == 499) sigma *= 0.8;
        }
        if (cur < best) {
            best = cur;
            Norm nm2; norm_from_vectors(&nm2, k, (const double(*)[2])v);
            bL = half_perimeter(&nm2); bLam = lambda_norm(&nm2);
            memcpy(bv, v, sizeof(double) * 2 * k);
        }
    }
    printf("k=%d min g0 %.6f  (L %.6f, Lambda %.6f, beta %.6f)\n", k, best, bL, bLam, bL - bLam);
    for (int i = 0; i < k; i++) printf("%.12g %.12g\n", bv[i][0], bv[i][1]);
    return 0;
}

/* ---- Arc coordinates on a polygonal unit circle ---- */
typedef struct {
    int nv;
    double v[MAXF][2];    /* vertices, counterclockwise from angle -pi */
    double cum[MAXF + 1]; /* eta-arc coordinate of each vertex; cum[nv] = 2L */
} Arcs;

static void arcs_build(const Norm *nm, Arcs *A) {
    double vert[MAXF][2];
    int nv = norm_vertices(nm, vert), idx[MAXF];
    double ang[MAXF];
    for (int i = 0; i < nv; i++) { ang[i] = atan2(vert[i][1], vert[i][0]); idx[i] = i; }
    for (int i = 0; i < nv; i++)
        for (int j = i + 1; j < nv; j++)
            if (ang[idx[j]] < ang[idx[i]]) { int t = idx[i]; idx[i] = idx[j]; idx[j] = t; }
    A->nv = nv;
    for (int i = 0; i < nv; i++) { A->v[i][0] = vert[idx[i]][0]; A->v[i][1] = vert[idx[i]][1]; }
    A->cum[0] = 0;
    for (int i = 0; i < nv; i++) {
        const double *a = A->v[i], *b = A->v[(i + 1) % nv];
        A->cum[i + 1] = A->cum[i] + norm_eval(nm, b[0] - a[0], b[1] - a[1]);
    }
}

/* arc coordinate in [0, 2L) of a boundary point */
static double arcs_coord(const Norm *nm, const Arcs *A, double x, double y) {
    double t = atan2(y, x);
    for (int i = 0; i < A->nv; i++) {
        const double *a = A->v[i], *b = A->v[(i + 1) % A->nv];
        double ta = atan2(a[1], a[0]), tb = atan2(b[1], b[0]);
        if (i == A->nv - 1) tb += 2 * M_PI;
        double tt = t;
        if (tt < ta) tt += 2 * M_PI;
        if (tt >= ta - 1e-15 && tt <= tb + 1e-15)
            return A->cum[i] + norm_eval(nm, x - a[0], y - a[1]);
    }
    return 0;
}

/* Schedule S1 (skeleton of Lemma CT) for first point p, points given by arc
 * coordinates s[] and positions pt[]. Returns its makespan. */
static double s1_schedule(const Norm *nm, double L, double lam, int n, const double *s,
                          const double (*pt)[2], int p) {
    int ia[MAXN], ib[MAXN], icp[MAXN], icm[MAXN], na = 0, nb = 0, ncp = 0, ncm = 0;
    double c[MAXN];
    for (int j = 0; j < n; j++) {
        if (j == p) continue;
        double d = fmod(s[j] - s[p] + 4 * L, 2 * L);   /* in [0, 2L) */
        if (d > L) d -= 2 * L;                           /* in (-L, L] */
        c[j] = d;
        if (d >= 0 && d <= lam) ia[na++] = j;   /* a point coinciding with p joins A+ at no cost */
        else if (d < 0 && d >= -lam) ib[nb++] = j;
        else if (d > lam) icp[ncp++] = j;
        else icm[ncm++] = j;
    }
    /* sort: A ascending, B descending, C+ ascending, C- descending */
#define SORTBY(arr, cnt, cmp) for (int i = 0; i < cnt; i++) for (int k = i + 1; k < cnt; k++) if (cmp) { int t = arr[i]; arr[i] = arr[k]; arr[k] = t; }
    SORTBY(ia, na, c[ia[k]] < c[ia[i]]);
    SORTBY(ib, nb, c[ib[k]] > c[ib[i]]);
    SORTBY(icp, ncp, c[icp[k]] < c[icp[i]]);
    SORTBY(icm, ncm, c[icm[k]] > c[icm[i]]);
#undef SORTBY
    double best = 1.0;
    double ta0 = 1, tb0 = 1;
    double cx = pt[p][0], cy = pt[p][1], t = 1;
    for (int i = 0; i < na; i++) {
        t += norm_eval(nm, pt[ia[i]][0] - cx, pt[ia[i]][1] - cy);
        cx = pt[ia[i]][0]; cy = pt[ia[i]][1];
        if (i == 0) ta0 = t;
    }
    if (t > best) best = t;
    cx = pt[p][0]; cy = pt[p][1]; t = 1;
    for (int i = 0; i < nb; i++) {
        t += norm_eval(nm, pt[ib[i]][0] - cx, pt[ib[i]][1] - cy);
        cx = pt[ib[i]][0]; cy = pt[ib[i]][1];
        if (i == 0) tb0 = t;
    }
    if (t > best) best = t;
    /* server for C+: from the first A point (or p), visiting C+ ascending or descending */
    for (int side = 0; side < 2; side++) {
        int *ic = side ? icm : icp, nc = side ? ncm : ncp;
        if (!nc) continue;
        int from = side ? (nb ? ib[0] : p) : (na ? ia[0] : p);
        double t0 = side ? (nb ? tb0 : 1) : (na ? ta0 : 1), bestc = 1e300;
        for (int dir = 0; dir < 2; dir++) {
            double tt = t0, x = pt[from][0], y = pt[from][1];
            for (int i = 0; i < nc; i++) {
                int j = dir ? ic[nc - 1 - i] : ic[i];
                tt += norm_eval(nm, pt[j][0] - x, pt[j][1] - y);
                x = pt[j][0]; y = pt[j][1];
            }
            if (tt < bestc) bestc = tt;
        }
        if (bestc > best) best = bestc;
    }
    return best;
}

static double s1_value(const Norm *nm, int n, const double *th, int need_case2, double *g1_out) {
    Arcs A;
    arcs_build(nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(nm), g1 = 2 * lam - L - 2;
    if (g1_out) *g1_out = g1;
    double pt[MAXN][2], s[MAXN];
    for (int i = 0; i < n; i++) {
        boundary_point(nm, th[i], &pt[i][0], &pt[i][1]);
        s[i] = arcs_coord(nm, &A, pt[i][0], pt[i][1]);
    }
    if (need_case2) {   /* reject configurations with a close triple (Lemma CT applies) */
        for (int p = 0; p < n; p++) {
            double up = 1e300, dn = 1e300;
            for (int j = 0; j < n; j++) {
                if (j == p) continue;
                double d = fmod(s[j] - s[p] + 4 * L, 2 * L);
                if (d < up) up = d;
                if (2 * L - d < dn) dn = 2 * L - d;
            }
            if (up <= g1 && dn <= g1) return -1e9;
        }
    }
    if (need_case2 == 3) {   /* reject if Lemma W (chord version) applies at some p */
        for (int p = 0; p < n; p++) {
            int served = 0;
            for (int side = 0; side < 2; side++) {
                int win = 0; double nearest = 1e300; int jn = -1;
                for (int j = 0; j < n; j++) {
                    if (j == p) continue;
                    double d = fmod(s[j] - s[p] + 4 * L, 2 * L);
                    if (d > L) d -= 2 * L;
                    double c = side ? -d : d;   /* side 0: ccw (+), side 1: cw (-) */
                    if (side == 0 ? (c > lam && c <= L) : (c > lam && c < L)) win++;
                    if ((side == 0 ? (c >= 0) : (c > 0)) && c <= lam && c < nearest) { nearest = c; jn = j; }
                }
                int ok = win <= 1 || jn < 0;
                if (!ok && g1 >= 0) {
                    double ch = norm_eval(nm, pt[jn][0] - pt[p][0], pt[jn][1] - pt[p][1]);
                    if (ch <= g1) ok = 1;
                }
                served += ok;
            }
            if (served == 2) return -1e9;
        }
    }
    if (need_case2 == 2) {   /* hard core: every window also holds a point other than -p */
        double lam_ = lam;
        for (int p = 0; p < n; p++) {
            int ok = 0;
            for (int j = 0; j < n; j++) {
                if (j == p) continue;
                double d = fmod(s[j] - s[p] + 4 * L, 2 * L);
                if (d > lam_ && d < 2 * L - lam_ && fabs(d - L) > 1e-3) ok = 1;
            }
            if (!ok) return -1e9;
        }
    }
    double best = 1e300;
    for (int p = 0; p < n; p++) {
        double v = s1_schedule(nm, L, lam, n, s, (const double(*)[2])pt, p);
        if (v < best) best = v;
    }
    return best - 1 - lam;
}

/* ftp s1search <n> <k> <seed> <restarts> <iters> <case2 0|1> */
static int cmd_s1search(int n, int k, uint64_t seed, int restarts, long iters, int case2) {
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 19;
    double best_all = -1e300, bv[MAXF / 2][2], bth[MAXN];
    for (int r = 0; r < restarts; r++) {
        double v[MAXF / 2][2], cv[MAXF / 2][2], th[MAXN], cth[MAXN];
        double cur;
        int tries = 0;
        do {
            do {
                for (int i = 0; i < k; i++) {
                    double t = M_PI * (i + 0.6 * (urand() - 0.5)) / k, len = 0.7 + 0.6 * urand();
                    v[i][0] = len * cos(t); v[i][1] = len * sin(t);
                }
            } while (!norm_vectors_ok(k, (const double(*)[2])v));
            for (int i = 0; i < n; i++) th[i] = 2 * M_PI * urand();
            Norm nm;
            norm_from_vectors(&nm, k, (const double(*)[2])v);
            cur = s1_value(&nm, n, th, case2, 0);
        } while (cur < -1e8 && ++tries < 100000);
        if (cur < -1e8) continue;
        double sigma = 0.3;
        long acc = 0, tried = 0;
        for (long it = 0; it < iters; it++) {
            memcpy(cv, v, sizeof(double) * 2 * k);
            memcpy(cth, th, sizeof(double) * n);
            double u = urand();
            if (u < 0.2) {
                int i = (int)(urand() * k);
                cv[i][0] += 0.5 * sigma * nrand(); cv[i][1] += 0.5 * sigma * nrand();
                if (!norm_vectors_ok(k, (const double(*)[2])cv)) continue;
            } else {
                int all = u > 0.85;
                for (int m = 0; m < (all ? n : 1); m++) {
                    int i = all ? m : (int)(urand() * n);
                    cth[i] += sigma * nrand();
                }
            }
            Norm cn;
            norm_from_vectors(&cn, k, (const double(*)[2])cv);
            double val = s1_value(&cn, n, cth, case2, 0);
            tried++;
            if (val >= cur) {
                if (val > cur) acc++;
                cur = val;
                memcpy(v, cv, sizeof(double) * 2 * k);
                memcpy(th, cth, sizeof(double) * n);
            }
            if (tried == 200) {
                if (acc * 5 > tried) sigma *= 1.5; else sigma *= 0.7;
                if (sigma < 1e-7) sigma = 0.3;
                if (sigma > 1.5) sigma = 1.5;
                tried = acc = 0;
            }
        }
        printf("restart %d value %+.6e\n", r, cur);
        fflush(stdout);
        if (cur > best_all) { best_all = cur; memcpy(bv, v, sizeof(double) * 2 * k); memcpy(bth, th, sizeof(double) * n); }
    }
    printf("BEST value %+.12e\n", best_all);
    printf("norm %d\n", k);
    for (int i = 0; i < k; i++) printf("%.17g %.17g\n", bv[i][0], bv[i][1]);
    printf("theta");
    for (int i = 0; i < n; i++) printf(" %.17g", bth[i]);
    printf("\n");
    return 0;
}

/* Lemma W coverage margin with chords: f = max_p min_side margin(side); f < 0 means
 * no p has both sides served. margin(side) = +1 if the side's A set is empty,
 * otherwise max(offset of the 2nd window point from the window edge, g1 - chord to the
 * first A point); the window offset is (distance of the 2nd nearest window point to
 * -p) - beta, negative while two points sit in that window half. */
static double w_margin(const Norm *nm, int n, const double *th, double *s1_out) {
    Arcs A;
    arcs_build(nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(nm), beta = L - lam, g1 = 2 * lam - L - 2;
    double pt[MAXN][2], s[MAXN];
    for (int i = 0; i < n; i++) {
        boundary_point(nm, th[i], &pt[i][0], &pt[i][1]);
        s[i] = arcs_coord(nm, &A, pt[i][0], pt[i][1]);
    }
    double f = -1e300;
    for (int p = 0; p < n; p++) {
        double side_m[2];
        for (int side = 0; side < 2; side++) {
            double off1 = 1e300, off2 = 1e300, nearest = 1e300;
            int jn = -1;
            for (int j = 0; j < n; j++) {
                if (j == p) continue;
                double d = fmod(s[j] - s[p] + 4 * L, 2 * L);
                if (d > L) d -= 2 * L;
                double c = side ? -d : d;
                int on_side = side == 0 ? (c > 0 && c <= L) : (c > 0 && c < L);
                if (on_side) {
                    double o = L - c;   /* distance to -p along this half */
                    if (o < off1) { off2 = off1; off1 = o; } else if (o < off2) off2 = o;
                }
                if ((side == 0 ? (c >= 0) : (c > 0)) && c < nearest) { nearest = c; jn = j; }
            }
            double wm = off2 - beta;              /* < 0: two points inside the window half */
            double em = nearest - lam;            /* > 0: the A set of this side is empty */
            double cm = -1e300;
            if (jn >= 0 && nearest <= lam) cm = g1 - norm_eval(nm, pt[jn][0] - pt[p][0], pt[jn][1] - pt[p][1]);
            double m3 = wm > em ? wm : em;
            side_m[side] = m3 > cm ? m3 : cm;
        }
        double m = side_m[0] < side_m[1] ? side_m[0] : side_m[1];
        if (m > f) f = m;
    }
    if (s1_out) {
        double best = 1e300;
        for (int p = 0; p < n; p++) {
            double v = s1_schedule(nm, L, lam, n, s, (const double(*)[2])pt, p);
            if (v < best) best = v;
        }
        *s1_out = best - 1 - lam;
    }
    return f;
}

/* ftp wsearch <n> <k> <seed> <restarts> <iters>: minimize the Lemma W margin */
static int w2_mode = 0, w2_doubly = 0, w3_mode = 0, w2_noct = 0;
static double w2_margin(const Norm *nm, int n, const double *th, double *s1_out);
static int cmd_wsearch(int n, int k, uint64_t seed, int restarts, long iters) {
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 23;
    double best_all = 1e300, bs1 = 0, bv[MAXF / 2][2], bth[MAXN];
    for (int r = 0; r < restarts; r++) {
        double v[MAXF / 2][2], cv[MAXF / 2][2], th[MAXN], cth[MAXN];
        do {
            for (int i = 0; i < k; i++) {
                double t = M_PI * (i + 0.6 * (urand() - 0.5)) / k, len = 0.7 + 0.6 * urand();
                v[i][0] = len * cos(t); v[i][1] = len * sin(t);
            }
        } while (!norm_vectors_ok(k, (const double(*)[2])v));
        /* near-symmetric start: pairs of nearly antipodal directions */
        for (int i = 0; i < n; i++) {
            if (i % 2 == 0) th[i] = 2 * M_PI * urand();
            else th[i] = th[i - 1] + M_PI + 0.2 * nrand();
        }
        Norm nm;
        norm_from_vectors(&nm, k, (const double(*)[2])v);
        double cur = w2_mode ? w2_margin(&nm, n, th, 0) : w_margin(&nm, n, th, 0), sigma = 0.2;
        for (long it = 0; it < iters; it++) {
            memcpy(cv, v, sizeof(double) * 2 * k);
            memcpy(cth, th, sizeof(double) * n);
            if (urand() < 0.2) {
                int i = (int)(urand() * k);
                cv[i][0] += 0.5 * sigma * nrand(); cv[i][1] += 0.5 * sigma * nrand();
                if (!norm_vectors_ok(k, (const double(*)[2])cv)) continue;
            } else {
                int i = (int)(urand() * n);
                cth[i] += sigma * nrand();
            }
            Norm cn;
            norm_from_vectors(&cn, k, (const double(*)[2])cv);
            double val = w2_mode ? w2_margin(&cn, n, cth, 0) : w_margin(&cn, n, cth, 0);
            if (val <= cur) { cur = val; memcpy(v, cv, sizeof(double) * 2 * k); memcpy(th, cth, sizeof(double) * n); }
            if (it % 400 == 399) { sigma *= 0.8; if (sigma < 1e-5) sigma = 0.2; }
        }
        Norm fin;
        norm_from_vectors(&fin, k, (const double(*)[2])v);
        double s1v;
        double fv = w2_mode ? w2_margin(&fin, n, th, &s1v) : w_margin(&fin, n, th, &s1v);
        printf("restart %d W-margin %+.6e  S1-best - (1+Lambda) %+.6e\n", r, fv, s1v);
        fflush(stdout);
        if (fv < best_all) { best_all = fv; bs1 = s1v; memcpy(bv, v, sizeof(double) * 2 * k); memcpy(bth, th, sizeof(double) * n); }
    }
    printf("BEST W-margin %+.12e  S1 %+.6e\n", best_all, bs1);
    printf("norm %d\n", k);
    for (int i = 0; i < k; i++) printf("%.17g %.17g\n", bv[i][0], bv[i][1]);
    printf("theta");
    for (int i = 0; i < n; i++) printf(" %.17g", bth[i]);
    printf("\n");
    return 0;
}

/* Lemma W2 margin (chords). Side + of p: if the A side is empty the margin is
 * nearest - Lambda (> 0); otherwise slack(q) - walk, where slack(q) = Lambda -
 * eta(q-p) - eta(q+p) and walk = min over window points x_k of the longer of the two
 * monotone chord walks from x_k to the ends of the window half (0 for <= 1 point). */
static double chordwalk(const Norm *nm, const double (*pt)[2], const int *idx, int from, int to) {
    double w = 0;
    int st = from < to ? 1 : -1;
    for (int i = from; i != to; i += st)
        w += norm_eval(nm, pt[idx[i + st]][0] - pt[idx[i]][0], pt[idx[i + st]][1] - pt[idx[i]][1]);
    return w;
}

/* W2 / W3 margin for given arc coordinates s[] and positions pt[]; dbl[p] is set
 * when some window half of p holds at least two points. */
/* signed arc offset of s_j from s_p in (-L, L] (s in [0, 2L)) */
static double rel_offset(double sj, double sp, double L) {
    double d = fmod(sj - sp + 4 * L, 2 * L);
    return d > L ? d - 2 * L : d;
}

/* window half of p on the given side, in terms of c = +-offset: (Lambda, L] on side 0
   (it holds -p), (Lambda, L) on side 1 */
static int in_window(double c, int side, double lam, double L) {
    return side == 0 ? (c > lam && c <= L) : (c > lam && c < L);
}

/* 1 if Lemma S applies at no p, i.e. every p has a window half with at least two points
   (the same test as dbl[] in wcore) */
static int s_fails_everywhere(double L, double lam, int n, const double *s) {
    for (int p = 0; p < n; p++) {
        int w0 = 0, w1 = 0;
        for (int j = 0; j < n; j++) {
            if (j == p) continue;
            double d = rel_offset(s[j], s[p], L);
            w0 += in_window(d, 0, lam, L);
            w1 += in_window(-d, 1, lam, L);
        }
        if (w0 < 2 && w1 < 2) return 0;
    }
    return 1;
}

static double wcore(const Norm *nm, double L, double lam, int n, const double *s,
                    const double (*pt)[2], int *dbl) {
    double f = -1e300;
    for (int p = 0; p < n; p++) dbl[p] = 0;
    for (int p = 0; p < n; p++) {
        double side_m[2];
        for (int side = 0; side < 2; side++) {
            int win[MAXN], nw = 0, jn = -1, aset[MAXN], na = 0;
            double cw[MAXN], ca[MAXN], nearest = 1e300;
            for (int j = 0; j < n; j++) {
                if (j == p) continue;
                double d = rel_offset(s[j], s[p], L);
                double c = side ? -d : d;
                if (in_window(c, side, lam, L)) { win[nw] = j; cw[nw] = c; nw++; }
                if ((side == 0 ? (c >= 0) : (c > 0)) && c <= lam) { aset[na] = j; ca[na] = c; na++; }
                if ((side == 0 ? (c >= 0) : (c > 0)) && c < nearest) { nearest = c; jn = j; }
            }
            for (int i = 0; i < na; i++)
                for (int m = i + 1; m < na; m++)
                    if (ca[m] < ca[i]) { double t = ca[i]; ca[i] = ca[m]; ca[m] = t; int u = aset[i]; aset[i] = aset[m]; aset[m] = u; }
            for (int i = 0; i < nw; i++)
                for (int m = i + 1; m < nw; m++)
                    if (cw[m] < cw[i]) { double t = cw[i]; cw[i] = cw[m]; cw[m] = t; int u = win[i]; win[i] = win[m]; win[m] = u; }
            if (nw >= 2) dbl[p] = 1;
            /* jw = number of leading window points taken by the walker of the A side (W3);
               W2 is jw = 0 only. The rest win[jw..nw-1] goes to the server. */
            double bestm = -1e300;
            double tw = 1, wx = pt[p][0], wy = pt[p][1];
            for (int i = 0; i < na; i++) {   /* walker time at the end of the A set */
                tw += norm_eval(nm, pt[aset[i]][0] - wx, pt[aset[i]][1] - wy);
                wx = pt[aset[i]][0]; wy = pt[aset[i]][1];
            }
            int jmax = w3_mode ? nw : 0;
            for (int jw = 0; jw <= jmax; jw++) {
                /* with an empty A set the walker is the free robot at p, which cannot also
                   serve the rest: allow only jw = 0 (W2) or jw = nw (it takes everything) */
                int a_empty = (na == 0);
                if (jw > 0) {
                    tw += norm_eval(nm, pt[win[jw - 1]][0] - wx, pt[win[jw - 1]][1] - wy);
                    wx = pt[win[jw - 1]][0]; wy = pt[win[jw - 1]][1];
                }
                if (a_empty && jw > 0 && jw < nw) continue;
                double walker_m = 1 + lam - tw;   /* only matters when jw > 0 */
                int rest = nw - jw;
                double walk = 0;
                if (rest >= 2) {
                    walk = 1e300;
                    for (int kx = jw; kx < nw; kx++) {
                        double a = chordwalk(nm, (const double(*)[2])pt, win, kx, jw);
                        double b = chordwalk(nm, (const double(*)[2])pt, win, kx, nw - 1);
                        double w = a > b ? a : b;
                        if (w < walk) walk = w;
                    }
                }
                double server_m;
                /* an empty remainder keeps a finite margin (the W2 value with walk = 0), so the
                   search has no plateau; the sign is unchanged */
                if (jn < 0 || nearest > lam) server_m = lam - 2 - walk;   /* free robot at p */
                else {
                    double qx = pt[jn][0], qy = pt[jn][1], px = pt[p][0], py = pt[p][1];
                    server_m = lam - norm_eval(nm, qx - px, qy - py) - norm_eval(nm, qx + px, qy + py) - walk;
                }
                double m = jw > 0 && walker_m < server_m ? walker_m : server_m;
                if (jw == 0) m = server_m;
                if (m > bestm) bestm = m;
            }
            side_m[side] = bestm;
        }
        double m = side_m[0] < side_m[1] ? side_m[0] : side_m[1];
        if (m > f) f = m;
    }
    return f;
}

/* number of points p at which Lemma CT (chord version) applies: the nearest point on
   each side lies within arc Lambda and within norm distance g1 = 2 Lambda - L - 2 */
static int ct_count(const Norm *nm, double L, double lam, int n, const double *s,
                    const double (*pt)[2]) {
    double g1 = 2 * lam - L - 2;
    int ct = 0;
    for (int p = 0; p < n && g1 > 0; p++) {
        double up = 1e300, dn = 1e300; int ju = -1, jd = -1;
        for (int j = 0; j < n; j++) {
            if (j == p) continue;
            double d = fmod(s[j] - s[p] + 4 * L, 2 * L);
            if (d < up) { up = d; ju = j; }
            if (2 * L - d < dn) { dn = 2 * L - d; jd = j; }
        }
        if (up <= lam && dn <= lam &&
            norm_eval(nm, pt[ju][0] - pt[p][0], pt[ju][1] - pt[p][1]) <= g1 &&
            norm_eval(nm, pt[jd][0] - pt[p][0], pt[jd][1] - pt[p][1]) <= g1) ct++;
    }
    return ct;
}

static double w2_margin(const Norm *nm, int n, const double *th, double *s1_out) {
    Arcs A;
    arcs_build(nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(nm);
    double pt[MAXN][2], s[MAXN];
    for (int i = 0; i < n; i++) {
        boundary_point(nm, th[i], &pt[i][0], &pt[i][1]);
        s[i] = arcs_coord(nm, &A, pt[i][0], pt[i][1]);
    }
    int dbl[MAXN];
    double f = wcore(nm, L, lam, n, s, (const double(*)[2])pt, dbl);
    if (w2_doubly) {   /* restrict to sets where every p has a doubly occupied window half */
        int miss = 0;
        for (int p = 0; p < n; p++) miss += !dbl[p];
        if (miss) f = 1 + miss;   /* outside the class: push the search back into it */
    }
    if (w2_noct) {     /* also exclude sets where Lemma CT (chord version) applies at some p */
        int ct = ct_count(nm, L, lam, n, s, (const double(*)[2])pt);
        if (ct) f = 1 + ct + (f > 0 ? f : 0);
    }
    if (s1_out) {
        double best = 1e300;
        for (int p = 0; p < n; p++) {
            double v = s1_schedule(nm, L, lam, n, s, (const double(*)[2])pt, p);
            if (v < best) best = v;
        }
        *s1_out = best - 1 - lam;
    }
    return f;
}

/* boundary point at arc coordinate s in [0, 2L) */
static void arcs_point(const Arcs *A, double s, double *x, double *y) {
    int nv = A->nv;
    double tot = A->cum[nv];
    s = fmod(s, tot);
    if (s < 0) s += tot;
    for (int j = 0; j < nv; j++) {
        if (s <= A->cum[j + 1] || j == nv - 1) {
            const double *a = A->v[j], *b = A->v[(j + 1) % nv];
            double len = A->cum[j + 1] - A->cum[j];
            double t = len > 0 ? (s - A->cum[j]) / len : 0;
            *x = a[0] + t * (b[0] - a[0]); *y = a[1] + t * (b[1] - a[1]);
            return;
        }
    }
}

static int read_norm_file(const char *path, Norm *nm) {
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    char tok[256]; int k = 0; double v[MAXF / 2][2];
    while (fscanf(fp, "%255s", tok) == 1)
        if (strcmp(tok, "norm") == 0) {
            if (fscanf(fp, "%d", &k) != 1 || k < 2 || k > MAXF / 2) { fclose(fp); return 0; }
            for (int i = 0; i < k; i++) if (fscanf(fp, "%lf %lf", &v[i][0], &v[i][1]) != 2) { fclose(fp); return 0; }
            break;
        }
    fclose(fp);
    if (k < 2) return 0;
    norm_from_vectors(nm, k, (const double(*)[2])v);
    return 1;
}

/* ftp wgrid <normspec> <n> <M> <i0_from> <i0_to>
 * Exhaustive search over all n-subsets of an M-point grid of arc coordinates
 * (step 2L/M, M even so that antipodes are grid points) whose smallest index lies in
 * [i0_from, i0_to). Sets covered by Lemma S (some p with at most one point in each
 * window half) or by Lemma CT (chords) are skipped; for the rest the W2 and W3
 * margins are computed. normspec: poly:<k> (regular 2k-gon) or file:<path>. */
static int cmd_wgrid(const char *spec, int n, int M, int i0a, int i0b) {
    Norm nm;
    if (strncmp(spec, "file:", 5) == 0) { if (!read_norm_file(spec + 5, &nm)) { fprintf(stderr, "bad norm file\n"); return 2; } }
    else nm = parse_norm(spec);
    if (nm.is_l2) { fprintf(stderr, "wgrid needs a polygonal norm\n"); return 2; }
    if (M > 1024 || M % 2 || n < 3 || n > MAXN || n > M || i0a < 0) { fprintf(stderr, "need even M <= 1024, 3 <= n <= %d, n <= M, i0 >= 0\n", MAXN); return 2; }
    Arcs A;
    arcs_build(&nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(&nm), g1 = 2 * lam - L - 2, h = 2 * L / M;
    static double gp[1024][2];
    for (int i = 0; i < M; i++) arcs_point(&A, i * h, &gp[i][0], &gp[i][1]);
    printf("norm %s L=%.6f Lambda=%.6f beta=%.6f g1=%.6f n=%d M=%d i0 in [%d,%d)\n", spec, L, lam, L - lam, g1, n, M, i0a, i0b);
    int idx[MAXN];
    long long total = 0, afterS = 0, afterCT = 0, neg2 = 0, neg3 = 0;
    double min2 = 1e300, min3 = 1e300;
    int arg2[MAXN], arg3[MAXN];
    for (int i0 = i0a; i0 < i0b && i0 <= M - n; i0++) {
        /* enumerate idx[1..n-1] strictly increasing in (i0, M) */
        idx[0] = i0;
        for (int a = 1; a < n; a++) idx[a] = i0 + a;
        while (1) {
            total++;
            int coveredS = 0;
            for (int a = 0; a < n && !coveredS; a++) {
                int wp = 0, wm = 0;
                for (int b = 0; b < n; b++) {
                    if (b == a) continue;
                    int d = ((idx[b] - idx[a]) % M + M) % M;
                    double c = d * h;
                    if (c > lam && 2 * d <= M) wp++;               /* (Lambda, L] */
                    else if (2 * d > M && c < 2 * L - lam) wm++;   /* (L, 2L - Lambda) */
                }
                if (wp <= 1 && wm <= 1) coveredS = 1;
            }
            if (!coveredS) {
                afterS++;
                double s[MAXN], pt[MAXN][2];
                for (int a = 0; a < n; a++) { s[a] = idx[a] * h; pt[a][0] = gp[idx[a]][0]; pt[a][1] = gp[idx[a]][1]; }
                int ct = 0;
                for (int a = 0; a < n && !ct && g1 > 0; a++) {
                    int up = M, dn = M, ju = -1, jd = -1;
                    for (int b = 0; b < n; b++) {
                        if (b == a) continue;
                        int d = ((idx[b] - idx[a]) % M + M) % M;
                        if (d < up) { up = d; ju = b; }
                        if (M - d < dn) { dn = M - d; jd = b; }
                    }
                    if (up * h <= lam && dn * h <= lam &&
                        norm_eval(&nm, pt[ju][0] - pt[a][0], pt[ju][1] - pt[a][1]) <= g1 &&
                        norm_eval(&nm, pt[jd][0] - pt[a][0], pt[jd][1] - pt[a][1]) <= g1) ct = 1;
                }
                if (!ct) {
                    afterCT++;
                    int dbl[MAXN];
                    w3_mode = 0;
                    double m2 = wcore(&nm, L, lam, n, s, (const double(*)[2])pt, dbl);
                    w3_mode = 1;
                    double m3 = wcore(&nm, L, lam, n, s, (const double(*)[2])pt, dbl);
                    if (m2 < -1e-9) neg2++;   /* within 1e-9 of 0: rounding at ties */
                    if (m3 < -1e-9) neg3++;
                    if (m2 < min2) { min2 = m2; memcpy(arg2, idx, sizeof(int) * n); }
                    if (m3 < min3) { min3 = m3; memcpy(arg3, idx, sizeof(int) * n); }
                }
            }
            /* next combination of idx[1..n-1] */
            int a = n - 1;
            while (a >= 1 && idx[a] == M - n + a) a--;
            if (a < 1) break;
            idx[a]++;
            for (int b = a + 1; b < n; b++) idx[b] = idx[b - 1] + 1;
        }
    }
    printf("total %lld  after S %lld  after CT %lld  W2<0 %lld  W3<0 %lld\n", total, afterS, afterCT, neg2, neg3);
    if (afterCT) {
        printf("min W2 %+.6e at", min2);
        for (int a = 0; a < n; a++) printf(" %d", arg2[a]);
        printf("\nmin W3 %+.6e at", min3);
        for (int a = 0; a < n; a++) printf(" %d", arg3[a]);
        printf("\n");
    }
    return 0;
}

/* Margin (W3 if w3_mode, else W2) of the configuration with arc coordinates ss[];
 * *in_core = 1 when it lies in the hard core (Lemma S and Lemma CT apply at no p). */
static double core_eval(const Norm *nm, const Arcs *A, double L, double lam, int n,
                        const double *ss, int *in_core) {
    double sm[MAXN], pt[MAXN][2];
    int dbl[MAXN];
    for (int a = 0; a < n; a++) {
        sm[a] = fmod(ss[a], 2 * L);
        if (sm[a] < 0) sm[a] += 2 * L;
        arcs_point(A, sm[a], &pt[a][0], &pt[a][1]);
    }
    double m = wcore(nm, L, lam, n, sm, (const double(*)[2])pt, dbl);
    int miss = 0;
    for (int a = 0; a < n; a++) miss += !dbl[a];
    *in_core = !miss && !ct_count(nm, L, lam, n, sm, (const double(*)[2])pt);
    return m;
}

/* Fast path of core_eval: returns 1 and sets *m when ss[] lies in the hard core; the
   cheap S test runs first, the margin is computed only inside the core. */
static int core_margin(const Norm *nm, const Arcs *A, double L, double lam, int n,
                       const double *ss, double *m) {
    double sm[MAXN], pt[MAXN][2];
    int dbl[MAXN];
    for (int a = 0; a < n; a++) {
        sm[a] = fmod(ss[a], 2 * L);
        if (sm[a] < 0) sm[a] += 2 * L;
    }
    if (!s_fails_everywhere(L, lam, n, sm)) return 0;
    for (int a = 0; a < n; a++) arcs_point(A, sm[a], &pt[a][0], &pt[a][1]);
    if (ct_count(nm, L, lam, n, sm, (const double(*)[2])pt)) return 0;
    *m = wcore(nm, L, lam, n, sm, (const double(*)[2])pt, dbl);
    return 1;
}

typedef struct {
    double sample_best;      /* smallest margin over the base and the samples in the core */
    double best;             /* after the descent; 1e300 if nothing was in the core */
    double best_s[MAXN];
    long in_core, neg;       /* samples in the core, and those with margin < -1e-12 */
} BoxResult;

/* Search the box base[a] +- eps * h: <trials> uniform samples, then a greedy descent of
 * <iters> single-coordinate steps from the best one, both restricted to the hard core. */
static BoxResult box_search(const Norm *nm, const Arcs *A, double L, double lam, double h, int n,
                            const double *base, double eps, long trials, long iters) {
    BoxResult r;
    double s[MAXN], m0, m;
    r.best = core_margin(nm, A, L, lam, n, base, &m0) ? m0 : 1e300;
    r.in_core = 0; r.neg = 0;
    memcpy(r.best_s, base, sizeof(double) * n);
    for (long t = 0; t < trials; t++) {
        for (int a = 0; a < n; a++) s[a] = base[a] + (2 * urand() - 1) * eps * h;
        if (!core_margin(nm, A, L, lam, n, s, &m)) continue;
        r.in_core++;
        if (m < -1e-12) r.neg++;
        if (m < r.best) { r.best = m; memcpy(r.best_s, s, sizeof(double) * n); }
    }
    r.sample_best = r.best;
    if (r.best < 1e299) {
        double step = eps * h / 4;
        for (long it = 0; it < iters; it++) {
            memcpy(s, r.best_s, sizeof(double) * n);
            int a = (int)(urand() * n);
            s[a] += (2 * urand() - 1) * step;
            if (it % 2000 == 1999 && step > 1e-12) step *= 0.7;
            if (fabs(s[a] - base[a]) > eps * h) continue;
            if (core_margin(nm, A, L, lam, n, s, &m) && m < r.best) { r.best = m; memcpy(r.best_s, s, sizeof(double) * n); }
        }
    }
    return r;
}

static int load_norm(const char *spec, Norm *nm) {
    if (strncmp(spec, "file:", 5) == 0) {
        if (!read_norm_file(spec + 5, nm)) { fprintf(stderr, "bad norm file\n"); return 0; }
    } else *nm = parse_norm(spec);
    if (nm->is_l2) { fprintf(stderr, "need a polygonal norm\n"); return 0; }
    return 1;
}

/* ftp wpert <normspec> <M> <eps> <trials> <iters> <seed> <i_1> ... <i_n>
 * (ftp wpert2 ...: the same for the W2 margin, used to calibrate the method on the
 * known W2 counterexample.)
 * Stability of a grid configuration (arc coordinates i_a * 2L/M): box_search with box
 * +- eps * h. A negative value is a configuration outside Lemma W3. */
static int cmd_wpert(const char *spec, int M, double eps, long trials, long iters, uint64_t seed,
                     int n, const int *idx) {
    Norm nm;
    if (!load_norm(spec, &nm)) return 2;
    if (M < 2 || M % 2 || n < 3 || n > MAXN) { fprintf(stderr, "need even M, 3 <= n <= %d\n", MAXN); return 2; }
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 29;
    Arcs A;
    arcs_build(&nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(&nm), h = 2 * L / M;
    double base[MAXN];
    for (int a = 0; a < n; a++) base[a] = idx[a] * h;
    const char *lab = w3_mode ? "W3" : "W2";
    int c0;
    double m0 = core_eval(&nm, &A, L, lam, n, base, &c0);
    printf("base %s margin %+.6e  in hard core %d  (h = %.6e, box = +-%.3g h)\n", lab, m0, c0, h, eps);
    for (int a = 0; a < n; a++) {
        double x, y;
        arcs_point(&A, base[a], &x, &y);
        printf("point %.17g %.17g\n", x, y);
    }
    BoxResult r = box_search(&nm, &A, L, lam, h, n, base, eps, trials, iters);
    printf("samples %ld  in hard core %ld  %s<0 %ld  min %s %+.6e\n", trials, r.in_core, lab, r.neg, lab, r.sample_best);
    if (r.best < 1e299) {
        printf("after descent min %s %+.6e at offsets (units of h):", lab, r.best);
        for (int a = 0; a < n; a++) printf(" %+.4f", (r.best_s[a] - base[a]) / h);
        printf("\n");
    }
    return 0;
}

/* next n-subset of {0..M-1} in lexicographic order with idx[0] fixed; 0 when done */
static int next_comb(int *idx, int n, int M) {
    int a = n - 1;
    while (a >= 1 && idx[a] == M - n + a) a--;
    if (a < 1) return 0;
    idx[a]++;
    for (int b = a + 1; b < n; b++) idx[b] = idx[b - 1] + 1;
    return 1;
}

/* 1 if the box i_a * h +- h can be skipped (Lemma B' in proofs/disk_strategy.md; needs
 * 2h <= g1): for some p, Lemma S applies at p in every configuration of the box, or Lemma
 * CT applies at p in every order-preserving one. Each point moves by arc at most h, so
 * relative arc offsets and (Fact M) distances change by at most 2h. S: at most one point
 * can enter each window half. CT: both grid neighbours of p stay within arc Lambda and
 * distance g1; the distance bound is checked for every point that could become the
 * nearest one (offset up to the nearest + 4h, or within 2h behind), which is stricter. */
static int box_covered(const Norm *nm, double L, double lam, double h, int n, int M,
                       const int *idx, const double (*pt)[2]) {
    double g1 = 2 * lam - L - 2;
    for (int p = 0; p < n; p++) {
        int wp = 0, wm = 0;
        double up = 1e300, dn = 1e300, c[MAXN];
        for (int j = 0; j < n; j++) {
            if (j == p) continue;
            c[j] = (((idx[j] - idx[p]) % M + M) % M) * h;
            if (c[j] > lam - 2 * h && c[j] <= L + 2 * h) wp++;
            if (c[j] > L - 2 * h && c[j] < 2 * L - lam + 2 * h) wm++;
            if (c[j] < up) up = c[j];
            if (2 * L - c[j] < dn) dn = 2 * L - c[j];
        }
        if (wp <= 1 && wm <= 1) return 1;
        if (g1 <= 0 || up + 2 * h > lam || dn + 2 * h > lam) continue;
        int ok = 1;
        for (int j = 0; j < n && ok; j++) {
            if (j == p) continue;
            int cand = c[j] <= up + 4 * h || 2 * L - c[j] <= 2 * h ||
                       2 * L - c[j] <= dn + 4 * h || c[j] <= 2 * h;
            if (cand && norm_eval(nm, pt[j][0] - pt[p][0], pt[j][1] - pt[p][1]) + 2 * h > g1) ok = 0;
        }
        if (ok) return 1;
    }
    return 0;
}

/* Smallest grid shift d (d | M) under which all distances between points of the fine grid
 * of 4M points are unchanged: the arc shift by d*h is then a symmetry of the norm and maps
 * boxes to boxes with the same margins. d = M/2 always qualifies (Fact H: x -> -x). For a
 * regular 2k-gon d = M/(2k) when 2k divides M. */
static int symmetry_step(const Norm *nm, const Arcs *A, int M) {
    double L = A->cum[A->nv] / 2, f = 2 * L / (4 * M);
    int F = 4 * M;
    static double fp[4096][2];
    for (int i = 0; i < F; i++) arcs_point(A, i * f, &fp[i][0], &fp[i][1]);
    for (int d = 1; d < M; d++) {
        if (M % d) continue;
        int ok = 1;
        for (int i = 0; i < F && ok; i++)
            for (int j = 0; j < F && ok; j++) {
                int i2 = (i + 4 * d) % F, j2 = (j + 4 * d) % F;
                double a = norm_eval(nm, fp[i][0] - fp[j][0], fp[i][1] - fp[j][1]);
                double b = norm_eval(nm, fp[i2][0] - fp[j2][0], fp[i2][1] - fp[j2][1]);
                if (fabs(a - b) > 1e-9) ok = 0;
            }
        if (ok) return d;
    }
    return M;
}

/* 1 if the sorted set idx[] is the lexicographically smallest among its shifts by
 * multiples of d (mod M), i.e. the representative of its symmetry orbit */
static int orbit_representative(const int *idx, int n, int M, int d) {
    for (int r = d; r < M; r += d) {
        int rot[MAXN], k = 0, start = 0;
        for (int a = 0; a < n; a++) if ((idx[a] + r) % M < (idx[start] + r) % M) start = a;
        for (int a = 0; a < n; a++) rot[k++] = (idx[(start + a) % n] + r) % M;
        for (int a = 0; a < n; a++) {
            if (rot[a] < idx[a]) return 0;
            if (rot[a] > idx[a]) break;
        }
    }
    return 1;
}

/* ftp wbox <normspec> <n> <M> <i0_from> <i0_to> <trials> <iters> <seed> <shards> <shard>
 * (ftp wbox2 ...: the same for the W2 margin, for calibration.)
 * Boxes i_a * h +- h around all n-subsets of the M-point arc grid (h = 2L/M) with smallest
 * index in [i0_from, i0_to). The command requires 2h <= g1; then these boxes cover every
 * configuration at which Lemma CT applies nowhere (proofs/disk_strategy.md, Lemma B).
 * Boxes skipped by box_covered (Lemma B') contain no hard-core configuration; in the
 * others box_search looks for a configuration in the hard core with a negative margin.
 * Only one box per orbit of the symmetry shift d = symmetry_step is searched (the
 * lexicographically smallest one); its smallest index is below d, so chunks with
 * i0 >= d are counted but not enumerated. With shards K > 1 the job takes only the subsets whose
 * position in the enumeration of their chunk is = shard (mod K), and only shard 0 counts the chunks
 * with i0 >= d, so the K jobs together give the same totals as one job with K = 1. */
static int cmd_wbox(const char *spec, int n, int M, int i0a, int i0b, long trials, long iters, uint64_t seed,
                    long long shards, long long shard) {
    Norm nm;
    if (!load_norm(spec, &nm)) return 2;
    if (M > 1024 || M % 2 || n < 3 || n > MAXN || n > M || i0a < 0) { fprintf(stderr, "need even M <= 1024, 3 <= n <= %d, n <= M, i0 >= 0\n", MAXN); return 2; }
    if (shards < 1 || shard < 0 || shard >= shards) { fprintf(stderr, "need shards >= 1 and 0 <= shard < shards\n"); return 2; }
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 31;
    Arcs A;
    arcs_build(&nm, &A);
    double L = A.cum[A.nv] / 2, lam = lambda_norm(&nm), g1 = 2 * lam - L - 2, h = 2 * L / M;
    if (g1 <= 0 || 2 * h > g1) { fprintf(stderr, "wbox needs g1 > 0 and 2h <= g1 (Lemma B): g1 = %g, 2h = %g\n", g1, 2 * h); return 2; }
    const char *lab = w3_mode ? "W3" : "W2";
    static double gp[1024][2];
    for (int i = 0; i < M; i++) arcs_point(&A, i * h, &gp[i][0], &gp[i][1]);
    int sym = symmetry_step(&nm, &A, M);
    printf("norm %s L=%.6f Lambda=%.6f g1=%.6f n=%d M=%d h=%.6f 2h<=g1 %d i0 in [%d,%d) trials %ld iters %ld margin %s sym %d shard %lld/%lld\n",
           spec, L, lam, g1, n, M, h, 2 * h <= g1, i0a, i0b, trials, iters, lab, sym, shard, shards);
    int idx[MAXN], arg[MAXN];
    long long total = 0, reps = 0, open = 0, with_core = 0, negbox = 0;
    double min = 1e300, argoff[MAXN];
    for (int i0 = i0a; i0 < i0b && i0 <= M - n; i0++) {
        if (i0 >= sym) {   /* no orbit representative here: count the chunk, C(M - 1 - i0, n - 1) */
            long long c = 1;
            for (int k = 1; k <= n - 1; k++) c = c * (M - 1 - i0 - (n - 1) + k) / k;
            if (shard == 0) total += c;
            continue;
        }
        idx[0] = i0;
        for (int a = 1; a < n; a++) idx[a] = i0 + a;
        long long pos = 0;
        do {
            if (pos++ % shards != shard) continue;
            total++;
            if (!orbit_representative(idx, n, M, sym)) continue;
            reps++;
            double pt[MAXN][2], base[MAXN];
            for (int a = 0; a < n; a++) { pt[a][0] = gp[idx[a]][0]; pt[a][1] = gp[idx[a]][1]; base[a] = idx[a] * h; }
            if (box_covered(&nm, L, lam, h, n, M, idx, (const double(*)[2])pt)) continue;
            open++;
            BoxResult r = box_search(&nm, &A, L, lam, h, n, base, 1.0, trials, iters);
            if (r.best > 1e299) continue;
            with_core++;
            if (r.best < -1e-9) negbox++;
            if (r.best < min) {
                min = r.best;
                memcpy(arg, idx, sizeof(int) * n);
                for (int a = 0; a < n; a++) argoff[a] = (r.best_s[a] - base[a]) / h;
            }
        } while (next_comb(idx, n, M));
    }
    printf("total %lld  open boxes %lld  with hard core %lld  %s<0 %lld  orbit representatives %lld\n", total, open, with_core, lab, negbox, reps);
    if (with_core) {
        printf("min %s %+.6e at", lab, min);
        for (int a = 0; a < n; a++) printf(" %d", arg[a]);
        printf(" offsets");
        for (int a = 0; a < n; a++) printf(" %+.6f", argoff[a]);
        printf("\n");
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: see the header of ftp.c\n"); return 2; }
    if (strcmp(argv[1], "wgrid") == 0) {
        if (argc < 7) return 2;
        return cmd_wgrid(argv[2], atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), atoi(argv[6]));
    }
    if (strcmp(argv[1], "wbox") == 0) w3_mode = 1;
    if (strcmp(argv[1], "wbox2") == 0) { w3_mode = 0; argv[1] = "wbox"; }
    if (strcmp(argv[1], "wbox") == 0) {
        if (argc < 12) { fprintf(stderr, "usage: ftp wbox <norm> <n> <M> <i0_from> <i0_to> <trials> <iters> <seed> <shards> <shard>\n"); return 2; }
        return cmd_wbox(argv[2], atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), atoi(argv[6]),
                        atol(argv[7]), atol(argv[8]), strtoull(argv[9], 0, 10), atoll(argv[10]), atoll(argv[11]));
    }
    if (strcmp(argv[1], "wpert") == 0) w3_mode = 1;
    if (strcmp(argv[1], "wpert2") == 0) { w3_mode = 0; argv[1] = "wpert"; }
    if (strcmp(argv[1], "wpert") == 0) {
        if (argc < 11) return 2;
        int n = argc - 8, idx[MAXN];
        if (n > MAXN) return 2;
        for (int a = 0; a < n; a++) idx[a] = atoi(argv[8 + a]);
        return cmd_wpert(argv[2], atoi(argv[3]), atof(argv[4]), atol(argv[5]), atol(argv[6]),
                         strtoull(argv[7], 0, 10), n, idx);
    }
    if (strcmp(argv[1], "weval") == 0) {
        /* ftp weval <file>: file in the format printed by wsearch (BEST line optional,
           "norm k", k vector lines, "theta ..."); prints W2 and W3 margins and S1 */
        FILE *fp = fopen(argv[2], "r");
        if (!fp) { fprintf(stderr, "cannot open %s\n", argv[2]); return 2; }
        char tok[256]; int k = 0, n = 0; double v[MAXF / 2][2], th[MAXN];
        while (fscanf(fp, "%255s", tok) == 1) {
            if (strcmp(tok, "norm") == 0) {
                if (fscanf(fp, "%d", &k) != 1 || k < 2 || k > MAXF / 2) return 2;
                for (int i = 0; i < k; i++) if (fscanf(fp, "%lf %lf", &v[i][0], &v[i][1]) != 2) return 2;
            } else if (strcmp(tok, "theta") == 0) {
                while (n < MAXN && fscanf(fp, "%lf", &th[n]) == 1) n++;
            }
        }
        fclose(fp);
        Norm nm; norm_from_vectors(&nm, k, (const double(*)[2])v);
        double s1v, m2, m3;
        w3_mode = 0; m2 = w2_margin(&nm, n, th, &s1v);
        w3_mode = 1; m3 = w2_margin(&nm, n, th, 0);
        printf("n=%d k=%d  W2 margin %+.6e  W3 margin %+.6e  S1-best %+.6e\n", n, k, m2, m3, s1v);
        return 0;
    }
    if (strcmp(argv[1], "w2search") == 0) { w2_mode = 1; argv[1] = "wsearch"; }
    if (strcmp(argv[1], "w2dsearch") == 0) { w2_mode = 1; w2_doubly = 1; argv[1] = "wsearch"; }
    if (strcmp(argv[1], "w3search") == 0) { w2_mode = 1; w3_mode = 1; argv[1] = "wsearch"; }
    if (strcmp(argv[1], "w3dsearch") == 0) { w2_mode = 1; w3_mode = 1; w2_doubly = 1; argv[1] = "wsearch"; }
    if (strcmp(argv[1], "w3hsearch") == 0) { w2_mode = 1; w3_mode = 1; w2_doubly = 1; w2_noct = 1; argv[1] = "wsearch"; }
    if (strcmp(argv[1], "w2hsearch") == 0) { w2_mode = 1; w2_doubly = 1; w2_noct = 1; argv[1] = "wsearch"; }
    if (strcmp(argv[1], "wsearch") == 0) {
        if (argc < 7) return 2;
        int n = atoi(argv[2]), k = atoi(argv[3]);
        if (n < 1 || n > MAXN || k < 2 || 2 * k > MAXF) { fprintf(stderr, "bad n or k\n"); return 2; }
        return cmd_wsearch(n, k, strtoull(argv[4], 0, 10), atoi(argv[5]), atol(argv[6]));
    }
    if (strcmp(argv[1], "s1search") == 0) {
        if (argc < 8) return 2;
        int n = atoi(argv[2]), k = atoi(argv[3]);
        if (n < 1 || n > MAXN || k < 2 || 2 * k > MAXF) { fprintf(stderr, "bad n or k\n"); return 2; }
        return cmd_s1search(n, k, strtoull(argv[4], 0, 10), atoi(argv[5]), atol(argv[6]), atoi(argv[7]));
    }
    if (strcmp(argv[1], "gsearch") == 0) {
        /* ftp gsearch <k> <seed> <restarts> <iters> */
        if (argc < 6) return 2;
        return cmd_gsearch(atoi(argv[2]), strtoull(argv[3], 0, 10), atoi(argv[4]), atol(argv[5]));
    }
    if (strcmp(argv[1], "ssearch") == 0) {
        /* ftp ssearch <n> <k> <seed> <restarts> <iters> [rule] */
        if (argc < 7) return 2;
        split_rule = argc > 7 ? atoi(argv[7]) : 0;
        int n = atoi(argv[2]), k = atoi(argv[3]);
        if (n < 1 || n > MAXN || k < 2 || 2 * k > MAXF) { fprintf(stderr, "bad n or k\n"); return 2; }
        return cmd_ssearch(n, k, strtoull(argv[4], 0, 10), atoi(argv[5]), atol(argv[6]));
    }
    if (strcmp(argv[1], "hsearch") == 0) {
        /* ftp hsearch <n> <k> <seed> <restarts> <iters> */
        if (argc < 7) return 2;
        int n = atoi(argv[2]), k = atoi(argv[3]);
        if (n < 1 || n > MAXN || k < 2 || 2 * k > MAXF) { fprintf(stderr, "bad n or k\n"); return 2; }
        return cmd_hsearch(n, k, strtoull(argv[4], 0, 10), atoi(argv[5]), atol(argv[6]));
    }
    if (strcmp(argv[1], "nsearch") == 0) {
        /* ftp nsearch <n> <k> <seed> <restarts> <iters> [boundary] */
        if (argc < 7) return 2;
        boundary_only = argc > 7 && strcmp(argv[7], "boundary") == 0;
        int n = atoi(argv[2]), k = atoi(argv[3]);
        if (n < 1 || n > MAXN || k < 2 || 2 * k > MAXF) { fprintf(stderr, "bad n or k\n"); return 2; }
        return cmd_nsearch(n, k, strtoull(argv[4], 0, 10), atoi(argv[5]), atol(argv[6]));
    }
    Norm nm = parse_norm(argv[2]);
    if (strcmp(argv[1], "lambda") == 0) {
        printf("%.15f\n", lambda_norm(&nm));
        return 0;
    }
    if (strcmp(argv[1], "eval") == 0) {
        int n;
        if (scanf("%d", &n) != 1 || n < 1 || n > MAXN) { fprintf(stderr, "bad n\n"); return 2; }
        double pt[MAXN][2];
        for (int i = 0; i < n; i++)
            if (scanf("%lf %lf", &pt[i][0], &pt[i][1]) != 2) { fprintf(stderr, "bad point %d\n", i); return 2; }
        for (int i = 0; i < n; i++)
            if (norm_eval(&nm, pt[i][0], pt[i][1]) > 1 + 1e-12) { fprintf(stderr, "point %d outside the disk\n", i); return 2; }
        Solver s;
        solver_alloc(&s, n);
        solver_set_points(&s, &nm, (const double(*)[2])pt);
        double v = solver_run(&s);
        printf("makespan %.12f  1+Lambda %.12f\n", v, 1 + lambda_norm(&nm));
        print_one(&s, n, (1u << n) - 1, 0);
        return 0;
    }
    if (strcmp(argv[1], "unif") == 0) {
        if (argc < 4) return 2;
        int n = atoi(argv[3]);
        if (n < 1 || n > MAXN) { fprintf(stderr, "bad n\n"); return 2; }
        double pt[MAXN][2];
        for (int i = 0; i < n; i++) {
            double t = 2 * M_PI * i / n, cx = cos(t), cy = sin(t), r = norm_eval(&nm, cx, cy);
            pt[i][0] = cx / r; pt[i][1] = cy / r;
        }
        Solver s;
        solver_alloc(&s, n);
        solver_set_points(&s, &nm, (const double(*)[2])pt);
        printf("%d %.6f\n", n, solver_run(&s));
        return 0;
    }
    if (strcmp(argv[1], "search") == 0) {
        if (argc < 7) return 2;
        int n = atoi(argv[3]);
        if (n < 1 || n > MAXN) { fprintf(stderr, "bad n\n"); return 2; }
        return cmd_search(&nm, n, strtoull(argv[4], 0, 10), atoi(argv[5]), atol(argv[6]));
    }
    fprintf(stderr, "unknown command %s\n", argv[1]);
    return 2;
}
