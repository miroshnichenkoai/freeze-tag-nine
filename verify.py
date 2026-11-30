"""Independent exact check of the boundary form OPT(P) <= 1 + Lambda for at most nine points.

The check does not use the Lean proof or its certificates. It works with polygonal norms
eta(x) = max_i |a_i . x| with integer vectors a_i, where every quantity is rational:

* the optimal makespan OPT(P) by dynamic programming over subsets (one robot from a point wakes a
  set; two robots at a point split a set), exact in fractions;
* Lambda = sup of eta(u + v) + eta(u - v) over the unit ball, attained at pairs of vertices because
  the function is convex;
* the perimeter of the unit circle in its own norm (sum of the norms of the edges of the unit
  polygon), which Golab's theorem places in [6, 8].

Part 1 recomputes two tight examples where OPT = 1 + Lambda: the six vertices of the hexagonal unit
ball (OPT = 4) and the four vertices of the l1 unit ball (OPT = 5).
Part 2 draws random norms from a fixed seed and, for each set size from 1 to 9, runs a local search
for a bad set of distinct rational points on the unit circle: one point at a time moves to a nearby
rational direction, and the move is kept when the slack 1 + Lambda - OPT does not grow. Every visited
set is checked for OPT <= 1 + Lambda, and every norm for 6 <= perimeter <= 8. The output reports the
smallest slack found per set size.

Usage: python3 -I verify.py <seed> <norms per size> <search steps per norm>
"""

import random
import sys
from dataclasses import dataclass
from fractions import Fraction

Vec = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class Norm:
    vectors: tuple[Vec, ...]


@dataclass(frozen=True)
class SizeSummary:
    size: int
    instances: int
    min_slack: Fraction
    tight: int


def eta(norm: Norm, x: Fraction, y: Fraction) -> Fraction:
    return max(abs(a * x + b * y) for a, b in norm.vectors)


def unit_vertices(norm: Norm) -> list[Vec]:
    """Vertices of the unit polygon {x : |a_i . x| <= 1}."""
    lines: list[Vec] = list(norm.vectors) + [(-a, -b) for a, b in norm.vectors]
    found: set[Vec] = set()
    for i in range(len(lines)):
        for j in range(i + 1, len(lines)):
            (a1, b1), (a2, b2) = lines[i], lines[j]
            det: Fraction = a1 * b2 - b1 * a2
            if det == 0:
                continue
            x: Fraction = (b2 - b1) / det
            y: Fraction = (a1 - a2) / det
            if eta(norm, x, y) == 1:
                found.add((x, y))
    if len(found) < 4:
        raise ValueError(f"degenerate norm {norm.vectors}: {len(found)} unit vertices")
    return sorted(found, key=lambda v: angle_key(v))


def angle_key(v: Vec) -> tuple[int, Fraction]:
    """Exact sort key for the angle of a nonzero vector in [0, 2 pi)."""
    x, y = v
    if y == 0 and x > 0:
        return (0, Fraction(0))
    if y > 0:
        return (1, -x / (abs(x) + y))
    if y == 0:
        return (2, Fraction(0))
    return (3, x / (abs(x) - y))


def big_lambda(norm: Norm, verts: list[Vec]) -> Fraction:
    return max(
        eta(norm, ux + vx, uy + vy) + eta(norm, ux - vx, uy - vy)
        for ux, uy in verts
        for vx, vy in verts
    )


def perimeter(norm: Norm, verts: list[Vec]) -> Fraction:
    k: int = len(verts)
    return sum(
        (eta(norm, verts[(i + 1) % k][0] - verts[i][0], verts[(i + 1) % k][1] - verts[i][1]) for i in range(k)),
        Fraction(0),
    )


def optimum(dist: list[list[Fraction]], n: int) -> Fraction:
    """Optimal makespan of a wake-up tree; index n in dist is the origin."""
    full: int = (1 << n) - 1
    one: dict[tuple[int, int], Fraction] = {}
    two: dict[tuple[int, int], Fraction] = {}
    zero: Fraction = Fraction(0)
    for p in range(n + 1):
        one[(p, 0)] = zero
        two[(p, 0)] = zero
    for s in range(1, full + 1):
        low: int = s & -s
        rest: int = s ^ low
        members: list[int] = [q for q in range(n) if s >> q & 1]
        for p in range(n + 1):
            if (p < n and s >> p & 1) or (p == n and s != full):
                continue
            one[(p, s)] = min(dist[p][q] + two[(q, s ^ (1 << q))] for q in members)
        for p in range(n):
            if s >> p & 1:
                continue
            best: Fraction = one[(p, s)]
            sub: int = (rest - 1) & rest
            while rest:
                best = min(best, max(one[(p, sub | low)], one[(p, rest ^ sub)]))
                if sub == 0:
                    break
                sub = (sub - 1) & rest
            two[(p, s)] = best
    return one[(n, full)]


def makespan(norm: Norm, points: list[Vec]) -> Fraction:
    pts: list[Vec] = points + [(Fraction(0), Fraction(0))]
    dist: list[list[Fraction]] = [[eta(norm, xj - xi, yj - yi) for xj, yj in pts] for xi, yi in pts]
    return optimum(dist, len(points))


def random_norm(rng: random.Random) -> Norm:
    while True:
        k: int = rng.randint(2, 6)
        vecs: tuple[Vec, ...] = tuple(
            (Fraction(rng.randint(-6, 6)), Fraction(rng.randint(-6, 6))) for _ in range(k)
        )
        if any(a == 0 and b == 0 for a, b in vecs):
            continue
        if all(vecs[0][0] * b - vecs[0][1] * a == 0 for a, b in vecs):
            continue
        return Norm(vecs)


def point_of(norm: Norm, d: tuple[int, int]) -> Vec:
    r: Fraction = eta(norm, Fraction(d[0]), Fraction(d[1]))
    return (Fraction(d[0]) / r, Fraction(d[1]) / r)


def random_direction(rng: random.Random) -> tuple[int, int]:
    while True:
        d: tuple[int, int] = (rng.randint(-60, 60), rng.randint(-60, 60))
        if d != (0, 0):
            return d


def distinct(norm: Norm, dirs: list[tuple[int, int]]) -> bool:
    return len({point_of(norm, d) for d in dirs}) == len(dirs)


def slack_of(norm: Norm, lam: Fraction, dirs: list[tuple[int, int]]) -> Fraction:
    pts: list[Vec] = [point_of(norm, d) for d in dirs]
    slack: Fraction = 1 + lam - makespan(norm, pts)
    if slack < 0:
        raise AssertionError(f"COUNTEREXAMPLE: norm {norm.vectors}, points {pts}, slack {slack}")
    return slack


def int_points(pairs: list[tuple[int, int]]) -> list[Vec]:
    return [(Fraction(x), Fraction(y)) for x, y in pairs]


def check_tight(name: str, norm: Norm, pts: list[Vec], opt_expected: Fraction, lam_expected: Fraction) -> None:
    verts: list[Vec] = unit_vertices(norm)
    opt: Fraction = makespan(norm, pts)
    lam: Fraction = big_lambda(norm, verts)
    if opt != opt_expected or lam != lam_expected:
        raise AssertionError(f"{name}: OPT = {opt}, Lambda = {lam}, expected {opt_expected} and {lam_expected}")
    print(f"tight example ({name}, {len(pts)} points): OPT = {opt} = 1 + Lambda")


def check_tight_examples() -> None:
    hexagon: Norm = Norm(tuple(int_points([(1, 0), (0, 1), (1, -1)])))
    check_tight(
        "hexagonal norm, the six vertices",
        hexagon,
        int_points([(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]),
        Fraction(4),
        Fraction(3),
    )
    l1: Norm = Norm(tuple(int_points([(1, 1), (1, -1)])))
    check_tight(
        "l1 norm, the four vertices",
        l1,
        int_points([(1, 0), (0, 1), (-1, 0), (0, -1)]),
        Fraction(5),
        Fraction(4),
    )


def check_size(rng: random.Random, size: int, norms: int, steps: int) -> SizeSummary:
    min_slack: Fraction | None = None
    tight: int = 0
    visited: int = 0
    for _ in range(norms):
        norm: Norm = random_norm(rng)
        verts: list[Vec] = unit_vertices(norm)
        per: Fraction = perimeter(norm, verts)
        if not (6 <= per <= 8):
            raise AssertionError(f"Golab bound fails: norm {norm.vectors}, perimeter {per}")
        lam: Fraction = big_lambda(norm, verts)
        dirs: list[tuple[int, int]] = [random_direction(rng) for _ in range(size)]
        while not distinct(norm, dirs):
            dirs = [random_direction(rng) for _ in range(size)]
        cur: Fraction = slack_of(norm, lam, dirs)
        visited += 1
        for _ in range(steps):
            i: int = rng.randrange(size)
            step: int = rng.choice([1, 2, 4, 8, 16])
            cand_d: tuple[int, int] = (dirs[i][0] + rng.randint(-step, step), dirs[i][1] + rng.randint(-step, step))
            if cand_d == (0, 0):
                continue
            cand: list[tuple[int, int]] = dirs[:i] + [cand_d] + dirs[i + 1 :]
            if not distinct(norm, cand):
                continue
            val: Fraction = slack_of(norm, lam, cand)
            visited += 1
            if val <= cur:
                dirs, cur = cand, val
        tight += cur == 0
        min_slack = cur if min_slack is None else min(min_slack, cur)
    if min_slack is None:
        raise ValueError(f"no instances for size {size}")
    return SizeSummary(size, visited, min_slack, tight)


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit("usage: python3 -I verify.py <seed> <norms per size> <search steps per norm>")
    seed: int = int(sys.argv[1])
    norms: int = int(sys.argv[2])
    steps: int = int(sys.argv[3])
    check_tight_examples()
    rng: random.Random = random.Random(seed)
    total: int = 0
    for size in range(1, 10):
        s: SizeSummary = check_size(rng, size, norms, steps)
        total += s.instances
        print(f"n = {s.size}: {s.instances} sets checked, min slack {float(s.min_slack):.6f}, at slack 0: {s.tight} norms")
    print(f"PASS: OPT <= 1 + Lambda on {total} point sets, 6 <= perimeter <= 8 on {9 * norms} norms (seed {seed})")


if __name__ == "__main__":
    main()
