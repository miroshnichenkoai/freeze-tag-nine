/* Certified bound beta = L - Lambda <= B for Lambda in [LAM_LO, LAM_HI], by the method of Proposition G
 * (proofs/disk_strategy.md): with the extremal pair, A + B = Lambda and L <= Per_gamma(R)/2, so it suffices that
 * (A + B) + B > (the upper bound of Per_gamma(R)/2) on every feasible box with A + B in [LAM_LO, LAM_HI].
 * The same branch and bound and interval arithmetic (outward rounding with nextafter) as checks/g1_certify.c.
 * Build: cc -O2 -o beta_certify beta_certify.c -lm   (no -ffast-math)
 * Usage: ./beta_certify <minimum box width> <LAM_LO> <LAM_HI> <B> */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { double lo, hi; } Iv;

static double dn(double x) { return nextafter(x, -INFINITY); }
static double up(double x) { return nextafter(x, INFINITY); }
static Iv iv(double x) { Iv r = {x, x}; return r; }
static Iv add(Iv a, Iv b) { Iv r = {dn(a.lo + b.lo), up(a.hi + b.hi)}; return r; }
static Iv sub(Iv a, Iv b) { Iv r = {dn(a.lo - b.hi), up(a.hi - b.lo)}; return r; }
static Iv mul(Iv a, Iv b) {
    double c[4] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi}, mn = c[0], mx = c[0];
    for (int i = 1; i < 4; i++) { if (c[i] < mn) mn = c[i]; if (c[i] > mx) mx = c[i]; }
    Iv r = {dn(mn), up(mx)}; return r;
}
static int dvd(Iv a, Iv b, Iv *r) {
    if (b.lo <= 0 && 0 <= b.hi) return 0;
    double c[4] = {a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi}, mn = c[0], mx = c[0];
    for (int i = 1; i < 4; i++) { if (c[i] < mn) mn = c[i]; if (c[i] > mx) mx = c[i]; }
    r->lo = dn(mn); r->hi = up(mx); return 1;
}
static Iv absv(Iv a) {
    if (a.lo >= 0) return a;
    if (a.hi <= 0) { Iv r = {-a.hi, -a.lo}; return r; }
    Iv r = {0, fmax(-a.lo, a.hi)}; return r;
}
static Iv det(const Iv *p, const Iv *q) { return sub(mul(p[0], q[1]), mul(p[1], q[0])); }

static double gauge_upper(Iv pts[4][2], double d0, double d1) {
    Iv d[2] = {iv(d0), iv(d1)};
    double best = INFINITY;
    for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 4; j++) {
            Iv dpq = det(pts[i], pts[j]), lam, mu;
            if (!dvd(det(d, pts[j]), dpq, &lam) || !dvd(det(pts[i], d), dpq, &mu)) continue;
            double v = up(absv(lam).hi + absv(mu).hi);
            if (v < best) best = v;
        }
    return best;
}

/* 0 = infeasible everywhere, 1 = verified, 2 = split */
static double LAM_LO = 0, LAM_HI = 0, BBOUND = 0;
/* the bin edges are decimal inputs read with atof; the tests use edges padded by 1e-9, far more than the
   conversion error, so the certified Lambda range contains the decimal bin */
static double LAM_LO_PAD = 0, LAM_HI_PAD = 0;
static int status(const Iv *box) {
    const double TWO_SQRT2_LOW = 2.8284271247461;   /* below 2 sqrt 2 */
    Iv A = box[0], B = box[1], a1 = box[2], b1 = box[3], half = iv(0.5);
    if (A.hi + B.hi < TWO_SQRT2_LOW) return 0;
    if (up(A.hi + B.hi) < LAM_LO_PAD || dn(A.lo + B.lo) > LAM_HI_PAD) return 0;
    if (absv(a1).lo > B.hi || absv(b1).lo > A.hi) return 0;
    Iv ua = mul(add(A, a1), half), ub = mul(add(b1, B), half), va = mul(sub(A, a1), half), vb = mul(sub(b1, B), half);
    Iv t4[4] = {ua, ub, va, vb};
    for (int i = 0; i < 4; i++) if (t4[i].lo > 1 || t4[i].hi < -1) return 0;
    Iv su = add(ua, ub), sv = sub(va, vb);
    if (su.hi <= 0 || sv.hi <= 0) return 0;
    Iv bA, aB;
    if (!dvd(b1, A, &bA) || !dvd(a1, B, &aB)) return 2;
    Iv pts[4][2] = {{ua, ub}, {va, vb}, {iv(1), bA}, {aB, iv(1)}};
    for (int i = 0; i < 4; i++) {
        if (sub(absv(add(pts[i][0], pts[i][1])), su).lo > 0) return 0;
        if (sub(absv(sub(pts[i][0], pts[i][1])), sv).lo > 0) return 0;
    }
    double ell_hi = up(fmin(1.0, up(su.hi - 1)) - fmax(-1.0, dn(1 - sv.hi)));
    double cut_u = fmax(0.0, up(2 - su.lo)), cut_v = fmax(0.0, up(2 - sv.lo));
    double g10 = gauge_upper(pts, 1, 0), g01 = gauge_upper(pts, 0, 1), g1m = gauge_upper(pts, 1, -1), g11 = gauge_upper(pts, 1, 1);
    if (isinf(g10) || isinf(g01) || (cut_u > 0 && isinf(g1m)) || (cut_v > 0 && isinf(g11))) return 2;
    double rhs = ell_hi * (g10 + g01) + (cut_u > 0 ? cut_u * g1m : 0) + (cut_v > 0 ? cut_v * g11 : 0);
    rhs = up(rhs * (1 + 1e-12));
    /* lambda + B with lambda >= max(A.lo + B.lo, LAM_LO); the factor (1 - 1e-12) absorbs the rounding of the
       decimal inputs (atof) */
    double lam_lo = fmax(dn(A.lo + B.lo), LAM_LO_PAD);
    double lhs = dn(lam_lo + BBOUND) * (1 - 1e-12);
    return lhs > rhs ? 1 : 2;
}

int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: beta_certify <min width> <LAM_LO> <LAM_HI> <B>\n"); return 3; }
    double min_width = atof(argv[1]);
    LAM_LO = atof(argv[2]); LAM_HI = atof(argv[3]); BBOUND = atof(argv[4]);
    LAM_LO_PAD = LAM_LO - 1e-9; LAM_HI_PAD = LAM_HI + 1e-9;
    if (!(min_width > 0) || !(LAM_HI >= LAM_LO) || !(BBOUND >= 0)) { fprintf(stderr, "bad arguments\n"); return 3; }
    size_t cap = 1 << 20, n = 0;
    Iv (*stack)[4] = malloc(sizeof(Iv[4]) * cap);
    if (!stack) { fprintf(stderr, "out of memory\n"); return 2; }
    Iv init[4] = {{0.82, 2.0}, {0.82, 2.0}, {-2.0, 2.0}, {-2.0, 2.0}};
    for (int i = 0; i < 4; i++) stack[0][i] = init[i];
    n = 1;
    long cnt[3] = {0, 0, 0}, unresolved = 0;
    while (n > 0) {
        Iv box[4];
        n--;
        for (int i = 0; i < 4; i++) box[i] = stack[n][i];
        int s = status(box);
        cnt[s]++;
        if (s != 2) continue;
        int k = 0;
        for (int i = 1; i < 4; i++) if (box[i].hi - box[i].lo > box[k].hi - box[k].lo) k = i;
        if (box[k].hi - box[k].lo < min_width) {
            if (unresolved < 5) printf("unresolved [%g,%g] [%g,%g] [%g,%g] [%g,%g]\n", box[0].lo, box[0].hi, box[1].lo, box[1].hi, box[2].lo, box[2].hi, box[3].lo, box[3].hi);
            unresolved++;
            continue;
        }
        if (n + 2 > cap) {
            cap *= 2;
            Iv (*grown)[4] = realloc(stack, sizeof(Iv[4]) * cap);
            if (!grown) { fprintf(stderr, "out of memory\n"); return 2; }
            stack = grown;
        }
        double mid = (box[k].lo + box[k].hi) / 2;
        for (int h = 0; h < 2; h++) {
            for (int i = 0; i < 4; i++) stack[n][i] = box[i];
            if (h == 0) stack[n][k].hi = mid; else stack[n][k].lo = mid;
            n++;
        }
    }
    printf("Lambda in [%.12g, %.12g] (padded), beta <= %g: boxes: verified %ld, infeasible %ld, split %ld, unresolved %ld\n", LAM_LO_PAD, LAM_HI_PAD, BBOUND, cnt[1], cnt[0], cnt[2], unresolved);
    return unresolved ? 1 : 0;
}
