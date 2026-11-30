"""Evaluate the arc forms of Lemmas W2 and W3 (proofs/disk_strategy.md, "Six to eight points") at one arc set.

Independent of checks/arc_exact.py: it works from the definitions, in exact rationals. The input is beta
and the cyclic gaps g_0..g_{n-1} between consecutive points (sum 2L); point k has coordinate
g_0 + ... + g_{k-1}. For every point and side it prints the number of points in A and in the window half C,
the gap d to the next point on that side and the verdict of Lemma W2a: "S" (|C| <= 1), "empty A"
(d > Lambda) or the margin Lambda - 2 - d - w(C) (served iff >= 0); when |A| = 1 and |C| >= 2 also the
verdict of Lemma W3a ("two" if |C| = 2, else the margin Lambda - 2 - d - w(C minus its first point)).
It prints whether some point has both sides served by W2a, and by W2a or W3a, and the smallest distance
of a relative coordinate (in (0, 2L)) to the window boundaries Lambda, L, 2L - Lambda and of a gap d to
Lambda: if it and the smallest |margin| exceed 2n times the largest change of a gap or of beta, the verdicts
do not change under that change.
Usage: python3 -I checks/arc_w2_eval.py <beta> <g_0> ... <g_{n-1}>   (rationals such as 2609/1000)
"""
import sys
from fractions import Fraction as Fr


def split_walk(offsets: list[Fr]) -> Fr:
    """min over k of max(x_k - x_first, x_last - x_k) for sorted coordinates."""
    return min(max(x - offsets[0], offsets[-1] - x) for x in offsets)


def w2a_margin(window: list[Fr], d: Fr, lam: Fr) -> Fr | None:
    """None if served without a margin (|C| <= 1 or empty A), else Lambda - 2 - d - w(C)."""
    if len(window) <= 1 or d > lam:
        return None
    return lam - 2 - d - split_walk(sorted(window))


def w3a_margin(window: list[Fr], d: Fr, n_a: int, lam: Fr) -> Fr | None:
    """None if W3a does not apply (|A| != 1 or |C| <= 1) or serves with two window points; else its margin."""
    if n_a != 1 or len(window) <= 2:
        return None
    return lam - 2 - d - split_walk(sorted(window)[1:])


def main() -> None:
    beta = Fr(sys.argv[1])
    gaps = [Fr(s) for s in sys.argv[2:]]
    n = len(gaps)
    L = sum(gaps) / 2
    lam = L - beta
    g1 = lam - beta - 2
    print(f"n {n}, L {L} = {float(L):.9f}, Lambda {float(lam):.9f}, beta {float(beta):.9f}, g1 {float(g1):.9f}")
    coords = [sum(gaps[:k], Fr(0)) for k in range(n)]
    covered_w2a = False
    covered_w3a = False
    boundary_gap = None
    margins: list[Fr] = []
    for i in range(n):
        rel = [(coords[j] - coords[i]) % (2 * L) for j in range(n) if j != i]
        for c in rel:
            for edge in (lam, L, 2 * L - lam):
                boundary_gap = abs(c - edge) if boundary_gap is None else min(boundary_gap, abs(c - edge))
        verdicts = []
        served = []
        for name, dists in (("+", rel), ("-", [2 * L - c for c in rel])):
            window = [x for x in dists if lam < x <= L] if name == "+" else [x for x in dists if lam < x < L]
            n_a = sum(1 for x in dists if x <= lam)
            d = min(dists)
            boundary_gap = min(boundary_gap, abs(d - lam))
            m2 = w2a_margin(window, d, lam)
            m3 = w3a_margin(window, d, n_a, lam)
            ok2 = m2 is None or m2 >= 0
            two = n_a == 1 and len(window) == 2
            ok3 = ok2 or two or (m3 is not None and m3 >= 0)
            margins += [m for m in (m2, m3) if m is not None]
            text = f"side {name}: |A| {n_a}, |C| {len(window)}, d {float(d):.6f}, W2a "
            text += ("S" if len(window) <= 1 else "empty A") if m2 is None else f"{float(m2):+.6f}"
            if two:
                text += ", W3a two"
            elif m3 is not None:
                text += f", W3a {float(m3):+.6f}"
            verdicts.append(text)
            served.append((ok2, ok3))
        covered_w2a = covered_w2a or (served[0][0] and served[1][0])
        covered_w3a = covered_w3a or (served[0][1] and served[1][1])
        print(f"point {i}: " + "; ".join(verdicts))
    print(f"W2a: {'covered' if covered_w2a else 'uncovered'}; W2a or W3a: {'covered' if covered_w3a else 'uncovered'}")
    print(f"smallest distance to a window boundary or of a gap to Lambda: {float(boundary_gap):.6f}; "
          f"smallest |margin|: {f'{float(min(abs(m) for m in margins)):.6f}' if margins else 'none'}")


if __name__ == "__main__":
    main()
