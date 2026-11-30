"""Numerical check of the projection lemma for arbitrary polygonal norms.

Lemma (see proofs/projection.md). Let eta be a norm on R^2 with unit disk B and
P a finite set in strictly convex position inside B. For each p in P choose a
direction d_p with d_p . n >= 0 for every outer normal n of a supporting line of
B at a direction p - q (q in P, q != p). Moving every p along d_p to the
boundary of B does not decrease any distance eta(p - q), and the distances to
the origin become 1.

The check draws random norms eta(x) = max_i |a_i . x|, random convex point sets
(hull vertices of random points in B), builds the directions d_p from the
facet normals hit by the directions p - q, projects, and asserts that no
pairwise distance decreased.

Usage: python3 projection_check.py <trials> <seed>
"""

import math
import random
import sys
from dataclasses import dataclass

Vec = tuple[float, float]


@dataclass(frozen=True)
class PolyNorm:
    normals: tuple[Vec, ...]  # both signs included

    def value(self, x: Vec) -> float:
        return max(a[0] * x[0] + a[1] * x[1] for a in self.normals)

    def facet(self, x: Vec) -> Vec:
        """Outer normal of the facet hit by direction x (unique for generic x)."""
        return max(self.normals, key=lambda a: a[0] * x[0] + a[1] * x[1])


def random_norm(rng: random.Random, k: int) -> PolyNorm:
    vecs: list[Vec] = []
    for i in range(k):
        t: float = math.pi * (i + 0.8 * (rng.random() - 0.5)) / k
        r: float = 0.5 + rng.random()
        vecs.append((r * math.cos(t), r * math.sin(t)))
    return PolyNorm(tuple(vecs) + tuple((-a, -b) for a, b in vecs))


def convex_hull(pts: list[Vec]) -> list[Vec]:
    pts = sorted(set(pts))
    if len(pts) < 3:
        return pts

    def cross(o: Vec, a: Vec, b: Vec) -> float:
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower: list[Vec] = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 1e-12:
            lower.pop()
        lower.append(p)
    upper: list[Vec] = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 1e-12:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def random_point_in_disk(rng: random.Random, nm: PolyNorm) -> Vec:
    t: float = 2 * math.pi * rng.random()
    u: Vec = (math.cos(t), math.sin(t))
    r: float = math.sqrt(rng.random()) / nm.value(u)
    return (u[0] * r, u[1] * r)


def direction_for(nm: PolyNorm, p: Vec, others: list[Vec]) -> Vec:
    """Unit Euclidean direction d with d . n >= 0 for the facet normals n at p - q."""
    angles: list[float] = []
    for q in others:
        n: Vec = nm.facet((p[0] - q[0], p[1] - q[1]))
        angles.append(math.atan2(n[1], n[0]))
    # the normals lie on an arc of length <= pi; find its midpoint by the largest gap
    angles.sort()
    gaps: list[float] = [angles[(i + 1) % len(angles)] - angles[i] for i in range(len(angles))]
    gaps[-1] += 2 * math.pi
    i_gap: int = max(range(len(gaps)), key=lambda i: gaps[i])
    start: float = angles[(i_gap + 1) % len(angles)]
    span: float = 2 * math.pi - gaps[i_gap]
    if span > math.pi + 1e-9:
        raise AssertionError(f"normals span {span:.6f} > pi at p = {p}")
    mid: float = start + span / 2
    return (math.cos(mid), math.sin(mid))


def to_boundary(nm: PolyNorm, p: Vec, d: Vec) -> Vec:
    """p + s d with s >= 0 and eta(p + s d) = 1 (p inside the disk)."""
    s: float = min(
        (1 - (a[0] * p[0] + a[1] * p[1])) / (a[0] * d[0] + a[1] * d[1])
        for a in nm.normals
        if a[0] * d[0] + a[1] * d[1] > 1e-15
    )
    return (p[0] + s * d[0], p[1] + s * d[1])


def main() -> None:
    trials: int = int(sys.argv[1])
    rng: random.Random = random.Random(int(sys.argv[2]))
    worst: float = math.inf
    checked: int = 0
    for _ in range(trials):
        nm: PolyNorm = random_norm(rng, rng.randint(2, 8))
        pts: list[Vec] = convex_hull([random_point_in_disk(rng, nm) for _ in range(rng.randint(3, 12))])
        if len(pts) < 3:
            continue
        proj: list[Vec] = [
            to_boundary(nm, p, direction_for(nm, p, [q for q in pts if q != p])) for p in pts
        ]
        for i in range(len(pts)):
            assert abs(nm.value(proj[i]) - 1) < 1e-9, "projection is not on the boundary"
            for j in range(i + 1, len(pts)):
                before: float = nm.value((pts[i][0] - pts[j][0], pts[i][1] - pts[j][1]))
                after: float = nm.value((proj[i][0] - proj[j][0], proj[i][1] - proj[j][1]))
                worst = min(worst, after - before)
                checked += 1
                if after < before - 1e-9:
                    raise AssertionError(f"distance decreased: {before} -> {after}, norm {nm}, points {pts}")
    print(f"ok: {checked} pairs in {trials} trials, smallest change {worst:+.3e}")


if __name__ == "__main__":
    main()
