"""Chord margins of the 9-point arc set of w3a_n9_octagon_values_eval on the unit circle of the regular octagon,
for 400 rotations spread over one eighth of the circle (a symmetry period) and for the reflected set.

1. The true margins of Lemmas W3 and W4 (any number j of window points for the walker), from ./true_margin eval
   with the norm poly:4.
2. The same schedules as W2a and W3a, with chords in place of arcs: a side is served by the server alone
   (Lemma W2: eta(q - p) + eta(q + p) + w <= Lambda with the chord walk w, or 2 + w <= Lambda if A is empty, or
   at most one window point), or, if A holds one point, by the walker taking the first window point and the
   server the rest (Lemma W3 with j = 1). Computed here directly in the octagon norm.
Numerical (double precision). Run from the repository root after building ./true_margin:
python3 -I runs/arc/octagon_n9_true.py
"""
import math
import subprocess
from fractions import Fraction as Fr

GAPS = ("1079609542682699/449079843750000 18105582986301657/40716572500000000 206785351463097/5089571562500000 "
        "154229934668957/381717867187500 18105582986301657/40716572500000000 5089587844075581/2544785781250000 "
        "18105582986301657/40716572500000000 154229934668957/381717867187500 206785351463097/5089571562500000")
TWO_L = 2 * (8 * math.sqrt(2) - 8)
STEPS = 400


def margin(mode: str, coords: list[float]) -> float:
    out = subprocess.run(["./true_margin", "eval", mode, "poly:4"] + [repr(c) for c in coords],
                         capture_output=True, text=True, check=True).stdout
    last = out.strip().splitlines()[-1]
    if not last.startswith("set margin"):
        raise RuntimeError(f"unexpected output of true_margin: {last}")
    return float(last.split()[-1])


OCT = [(math.cos(k * math.pi / 4), math.sin(k * math.pi / 4)) for k in range(8)]
FACETS = []
for _i in range(8):
    _a, _b = OCT[_i], OCT[(_i + 1) % 8]
    _nx, _ny = _b[1] - _a[1], _a[0] - _b[0]
    _h = _nx * _a[0] + _ny * _a[1]
    FACETS.append((_nx / _h, _ny / _h))
EDGE = max(f[0] * (OCT[1][0] - OCT[0][0]) + f[1] * (OCT[1][1] - OCT[0][1]) for f in FACETS)
LAM = 2 * math.sqrt(2)


def eta(x: tuple[float, float]) -> float:
    return max(f[0] * x[0] + f[1] * x[1] for f in FACETS)


def on_circle(s: float) -> tuple[float, float]:
    """The point at arc coordinate s (eta-length from the vertex (1, 0), counterclockwise)."""
    s %= 8 * EDGE
    k = min(int(s // EDGE), 7)
    t = (s - k * EDGE) / EDGE
    a, b = OCT[k], OCT[(k + 1) % 8]
    return (a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1]))


def chord(x: tuple[float, float], y: tuple[float, float]) -> float:
    return eta((x[0] - y[0], x[1] - y[1]))


def split_walk(pts: list[tuple[float, float]]) -> float:
    hops = [chord(pts[k + 1], pts[k]) for k in range(len(pts) - 1)]
    return min(max(sum(hops[:k]), sum(hops[k:])) for k in range(len(pts)))


def side_margin(p, a_pts: list, c_pts: list) -> float:
    """Best margin of the W2a/W3a schedules with chords; a_pts, c_pts in order away from p."""
    if not c_pts:
        return 10.0
    if len(c_pts) == 1:
        return LAM - 2 if not a_pts else LAM - chord(a_pts[0], p) - eta((a_pts[0][0] + p[0], a_pts[0][1] + p[1]))
    if not a_pts:
        return LAM - 2 - split_walk(c_pts)
    q = a_pts[0]
    sigma = chord(q, p) + eta((q[0] + p[0], q[1] + p[1]))
    best = LAM - sigma - split_walk(c_pts)
    if len(a_pts) == 1:
        walker = LAM - chord(q, p) - chord(c_pts[0], q)
        server = LAM - sigma - split_walk(c_pts[1:])
        best = max(best, min(walker, server))
    return best


def restricted_margin(coords: list[float]) -> float:
    two_l = 8 * EDGE
    lam_arc, half = LAM, two_l / 2
    pts = [on_circle(c) for c in coords]
    best = -10.0
    for i, c in enumerate(coords):
        sides = []
        for sign in (1, -1):
            rel = sorted(((sign * (cj - c)) % two_l, j) for j, cj in enumerate(coords) if j != i)
            a_pts = [pts[j] for r, j in rel if r <= lam_arc]
            if sign == 1:
                c_pts = [pts[j] for r, j in rel if lam_arc < r <= half]
            else:
                c_pts = [pts[j] for r, j in rel if lam_arc < r < half]
            sides.append(side_margin(pts[i], a_pts, c_pts))
        best = max(best, min(sides))
    return best


def main() -> None:
    gaps = [Fr(g) for g in GAPS.split()]
    base = [float(sum(gaps[:k], Fr(0))) for k in range(len(gaps))]
    print(f"sum of gaps {float(sum(gaps)):.9f}, 2L of the regular octagon {TWO_L:.9f}")
    for name, pts in (("direct", base), ("reflected", [(-c) % TWO_L for c in base])):
        for mode in ("w3", "w4"):
            vals = []
            for t in range(STEPS):
                off = t * (TWO_L / 8) / STEPS
                vals.append((margin(mode, [(c + off) % TWO_L for c in pts]), off))
            lo, hi = min(vals), max(vals)
            print(f"{name} {mode}: smallest set margin {lo[0]:+.6f} at rotation {lo[1]:.5f}, largest {hi[0]:+.6f}")
        vals = []
        for t in range(STEPS):
            off = t * (TWO_L / 8) / STEPS
            vals.append((restricted_margin([(c + off) % TWO_L for c in pts]), off))
        lo, hi = min(vals), max(vals)
        print(f"{name} W2a/W3a schedules with chords: smallest set margin {lo[0]:+.6f} at rotation {lo[1]:.5f}, "
              f"largest {hi[0]:+.6f}")


if __name__ == "__main__":
    main()
