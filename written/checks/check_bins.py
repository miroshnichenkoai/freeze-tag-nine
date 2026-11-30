"""Checks that the exact chord DFS covers every Lambda bin of the n = 9 proof.

Usage: python3 check_bins.py <bins file> <output dir> [<output dir> ...]

The bins file has one line "<lo> <hi> <beta>" per Lambda bin. A bin may be split into several output files
dfs_exact_<lo>_<hi>[_partK].txt (the TASKS environment variable of chord_exact.py). A bin passes when its files
have headers with n 9, g1 >= 9/100, mode exact, the bin's beta and Lambda range, and together report every task
id 0..55, each report with leaves_open 0. A task computed twice (on two machines, to shorten the tail) is listed
but not an error, as long as every report of it is clean. Files without a final "done:" line (a run that was
stopped or crashed) are listed: their task lines are still complete, since a task line is printed only after the
task has returned. Prints one line per bin (LP and level-2 counts once per task id) and exits with 1 if any bin fails.
"""
import ast
import re
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

TASKS_PER_BIN = 56
HEADER = re.compile(r"^n (\d+), g1 >= (\S+), beta <= (\S+), Lambda in \[(\S+), (\S+)\], mode (\w+),")
TASK = re.compile(r"^task (\d+) \([^)]*\): (\{.*\})$")


@dataclass(frozen=True)
class Bin:
    lo: str
    hi: str
    beta: str


@dataclass(frozen=True)
class TaskResult:
    task: int
    lp: int
    kept_uncertified: int
    leaves_open: int
    closed_level2: int
    source: Path


def read_bins(path: Path) -> list[Bin]:
    bins: list[Bin] = []
    for line in path.read_text().splitlines():
        if line.strip():
            lo, hi, beta = line.split()
            bins.append(Bin(lo, hi, beta))
    return bins


def bin_files(b: Bin, dirs: list[Path]) -> list[Path]:
    stem = "dfs_exact_" + b.lo.replace("/", "_") + "_" + b.hi.replace("/", "_")
    pattern = re.compile(re.escape(stem) + r"(_part\d+)?\.txt$")
    return sorted(p for d in dirs for p in d.iterdir() if pattern.fullmatch(p.name))


def header_errors(b: Bin, path: Path, first_line: str) -> list[str]:
    m = HEADER.match(first_line)
    if m is None:
        return [f"{path.name}: no header line"]
    n, g1, beta, lo, hi, mode = m.groups()
    expected = (9, Fraction(9, 100), Fraction(b.beta), Fraction(b.lo), Fraction(b.hi), "exact")
    found = (int(n), Fraction(g1), Fraction(beta), Fraction(lo), Fraction(hi), mode)
    if found != expected:
        return [f"{path.name}: header {found} differs from the bin {expected}"]
    return []


def read_tasks(path: Path) -> list[TaskResult]:
    results: list[TaskResult] = []
    for line in path.read_text().splitlines():
        m = TASK.match(line)
        if m is not None:
            stats: dict[str, int] = ast.literal_eval(m.group(2))
            results.append(TaskResult(int(m.group(1)), stats["lp"], stats["kept_uncertified"],
                                      stats["leaves_open"], stats.get("closed_level2", 0), path))
    return results


@dataclass(frozen=True)
class BinReport:
    errors: list[str]
    repeated: list[int]
    lp: int
    kept_uncertified: int
    closed_level2: int
    without_done: list[str]


def first_reports(tasks: list[TaskResult]) -> list[TaskResult]:
    """One report per task id (the first one found), so that totals do not count a task computed twice."""
    seen: dict[int, TaskResult] = {}
    for t in tasks:
        seen.setdefault(t.task, t)
    return list(seen.values())


def check_bin(b: Bin, dirs: list[Path]) -> BinReport:
    files = bin_files(b, dirs)
    if not files:
        return BinReport(["no output files"], [], 0, 0, 0, [])
    errors: list[str] = []
    tasks: list[TaskResult] = []
    for path in files:
        errors += header_errors(b, path, path.read_text().split("\n", 1)[0])
        tasks += read_tasks(path)
    ids = [t.task for t in tasks]
    missing = sorted(set(range(TASKS_PER_BIN)) - set(ids))
    repeated = sorted({i for i in ids if ids.count(i) > 1})
    extra = sorted(set(ids) - set(range(TASKS_PER_BIN)))
    if missing:
        errors.append(f"missing tasks {missing}")
    if extra:
        errors.append(f"unknown task ids {extra}")
    errors += [f"task {t.task} in {t.source.name} has {t.leaves_open} open leaves" for t in tasks if t.leaves_open]
    once = first_reports(tasks)
    without_done = [p.name for p in files if not re.search(r"^done: ", p.read_text(), re.MULTILINE)]
    return BinReport(errors, repeated, sum(t.lp for t in once), sum(t.kept_uncertified for t in tasks),
                     sum(t.closed_level2 for t in once), without_done)


def main() -> None:
    if len(sys.argv) < 3:
        print(__doc__)
        sys.exit(2)
    bins = read_bins(Path(sys.argv[1]))
    dirs = [Path(d) for d in sys.argv[2:]]
    failed = 0
    total_lp = 0
    for b in bins:
        rep = check_bin(b, dirs)
        total_lp += rep.lp
        verdict = "pass" if not rep.errors else "FAIL " + "; ".join(rep.errors)
        twice = f", computed twice {rep.repeated}" if rep.repeated else ""
        twice += f", no done line in {rep.without_done}" if rep.without_done else ""
        print(f"Lambda [{b.lo}, {b.hi}] beta <= {b.beta}: {len(bin_files(b, dirs))} files, lp {rep.lp}, "
              f"closed_level2 {rep.closed_level2}, kept_uncertified {rep.kept_uncertified}{twice}: {verdict}")
        failed += bool(rep.errors)
    print(f"{len(bins) - failed} of {len(bins)} bins pass, lp {total_lp}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
