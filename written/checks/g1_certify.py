"""Certified check of the finite-dimensional inequality behind Proposition G (proofs/disk_strategy.md,
"g1 > 0 in every norm"), at margin 0; checks/g1_certify.c is the same algorithm with a margin argument, in C.

In coordinates (a, b) = (f+(x), f-(x)) the inscribed and circumscribed octagons depend on four numbers:
A = eta(u+v), B = eta(u-v), a1 = f+(u-v), b1 = f-(u+v). With u = ((A+a1)/2, (b1+B)/2), v = ((A-a1)/2, (b1-B)/2),
su = u_a + u_b, sv = v_a - v_b, K' = conv(+-u, +-v, +-(1, b1/A), +-(a1/B, 1)) and
R = {|a| <= 1, |b| <= 1, |a+b| <= su, |a-b| <= sv}, the claim is, on the feasible set
(A + B >= 2 sqrt 2, A, B <= 2, |a1| <= B, |b1| <= A, |coordinates of u, v| <= 1, K' inside R, su, sv > 0):

    2 (A + B) - 2  >  l (g(1,0) + g(0,1)) + (2 - su)_+ g(1,-1) + (2 - sv)_+ g(1,1)  (half the K'-perimeter of R),

where l = min(1, su - 1) - max(-1, 1 - sv) and g is the gauge of K'. For each direction d and each pair {p, q} of
the four points, g(d) <= |lambda| + |mu| with d = lambda p + mu q (Cramer), and g is the minimum over pairs.

Branch and bound over boxes with interval arithmetic rounded outward (math.nextafter after every operation):
a box is discarded when one constraint fails at all its points, verified when the lower bound of the left side
exceeds the upper bound of the right side, and split along its widest side otherwise.
Usage: python3 -I checks/g1_certify.py <minimum box width>
"""
import math
import sys
from dataclasses import dataclass

DOWN, UP = -math.inf, math.inf


@dataclass(frozen=True)
class Iv:
    lo: float
    hi: float

    def __add__(self, o: "Iv") -> "Iv":
        return Iv(math.nextafter(self.lo + o.lo, DOWN), math.nextafter(self.hi + o.hi, UP))

    def __sub__(self, o: "Iv") -> "Iv":
        return Iv(math.nextafter(self.lo - o.hi, DOWN), math.nextafter(self.hi - o.lo, UP))

    def __mul__(self, o: "Iv") -> "Iv":
        c = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Iv(math.nextafter(min(c), DOWN), math.nextafter(max(c), UP))

    def __truediv__(self, o: "Iv") -> "Iv":
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError("divisor interval contains 0")
        c = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi]
        return Iv(math.nextafter(min(c), DOWN), math.nextafter(max(c), UP))

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def absval(self) -> "Iv":
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return Iv(0.0, max(-self.lo, self.hi))


def c(x: float) -> Iv:
    return Iv(x, x)


HALF, ONE, TWO = c(0.5), c(1.0), c(2.0)
TWO_SQRT2_LOW = 2.8284271247461  # below 2 sqrt 2 = 2.82842712474619...


def det(p: tuple[Iv, Iv], q: tuple[Iv, Iv]) -> Iv:
    return p[0] * q[1] - p[1] * q[0]


def gauge_upper(pts: list[tuple[Iv, Iv]], d: tuple[float, float]) -> float:
    dd = (c(d[0]), c(d[1]))
    best = math.inf
    for i in range(4):
        for j in range(i + 1, 4):
            p, q = pts[i], pts[j]
            dpq = det(p, q)
            if dpq.lo <= 0 <= dpq.hi:
                continue
            lam, mu = det(dd, q) / dpq, det(p, dd) / dpq
            best = min(best, math.nextafter(lam.absval().hi + mu.absval().hi, UP))
    return best


def status(box: tuple[Iv, Iv, Iv, Iv]) -> str:
    """'out' (infeasible everywhere), 'ok' (inequality verified on the box) or 'split'."""
    A, B, a1, b1 = box
    if A.hi + B.hi < TWO_SQRT2_LOW:
        return "out"
    if a1.absval().lo > B.hi or b1.absval().lo > A.hi:
        return "out"
    ua, ub = (A + a1) * HALF, (b1 + B) * HALF
    va, vb = (A - a1) * HALF, (b1 - B) * HALF
    for t in (ua, ub, va, vb):
        if t.lo > 1 or t.hi < -1:
            return "out"
    su, sv = ua + ub, va - vb
    if su.hi <= 0 or sv.hi <= 0:
        return "out"
    P, N = (ONE, b1 / A), (a1 / B, ONE)
    pts = [(ua, ub), (va, vb), P, N]
    for x in pts:   # K' inside R: |x_a + x_b| <= su, |x_a - x_b| <= sv
        if ((x[0] + x[1]).absval() - su).lo > 0 or ((x[0] - x[1]).absval() - sv).lo > 0:
            return "out"
    ell_hi = math.nextafter(min(1.0, math.nextafter(su.hi - 1, UP)) - max(-1.0, math.nextafter(1 - sv.hi, DOWN)), UP)
    cut_u = max(0.0, math.nextafter(2 - su.lo, UP))
    cut_v = max(0.0, math.nextafter(2 - sv.lo, UP))
    g10, g01 = gauge_upper(pts, (1.0, 0.0)), gauge_upper(pts, (0.0, 1.0))
    g1m, g11 = gauge_upper(pts, (1.0, -1.0)), gauge_upper(pts, (1.0, 1.0))
    if math.inf in (g10, g01) or (cut_u > 0 and g1m == math.inf) or (cut_v > 0 and g11 == math.inf):
        return "split"
    rhs = ell_hi * (g10 + g01) + (cut_u * g1m if cut_u > 0 else 0.0) + (cut_v * g11 if cut_v > 0 else 0.0)
    rhs = math.nextafter(rhs * (1 + 1e-12), UP)   # cover the rounding of this last float expression
    lhs = math.nextafter(2 * (A.lo + B.lo) - 2, DOWN) * (1 - 1e-12)
    return "ok" if lhs > rhs else "split"


def main() -> None:
    min_width = float(sys.argv[1])
    stack = [(Iv(0.82, 2.0), Iv(0.82, 2.0), Iv(-2.0, 2.0), Iv(-2.0, 2.0))]
    counts = {"out": 0, "ok": 0, "split": 0}
    unresolved: list[tuple[Iv, Iv, Iv, Iv]] = []
    while stack:
        box = stack.pop()
        s = status(box)
        counts[s] += 1
        if s != "split":
            continue
        widths = [b.hi - b.lo for b in box]
        k = max(range(4), key=lambda i: widths[i])
        if widths[k] < min_width:
            unresolved.append(box)
            continue
        mid = (box[k].lo + box[k].hi) / 2
        for half in (Iv(box[k].lo, mid), Iv(mid, box[k].hi)):
            nb = list(box)
            nb[k] = half
            stack.append(tuple(nb))
    print(f"boxes: verified {counts['ok']}, infeasible {counts['out']}, split {counts['split']}, unresolved {len(unresolved)}")
    for b in unresolved[:5]:
        print("  unresolved", [(round(x.lo, 6), round(x.hi, 6)) for x in b])
    sys.exit(1 if unresolved else 0)


if __name__ == "__main__":
    main()
