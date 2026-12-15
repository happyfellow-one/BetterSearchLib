"""Run from the repository root with Lean, Lake and Git on PATH."""
import csv
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import median

BASE = "e5c288efb2e8d4c18fbeb0d4da056f7b78a9e92d"  # original SearchLib import
SIZES = (1_000, 10_000, 50_000, 100_000, 500_000, 1_000_000)


def build(directory):
    subprocess.run(["lake", "build", "bench"], cwd=directory, check=True,
                   stdout=sys.stderr)
    return directory / ".lake/build/bin/bench"


def measure(binary, size):
    run = subprocess.run([binary, str(size)], capture_output=True, check=True)
    timing = re.fullmatch(r"load (\d+) µs, 60 edits (\d+) µs", run.stderr.decode().strip())
    if not timing or not run.stdout.strip():
        raise RuntimeError(f"Unexpected benchmark output from {binary}: {run.stderr!r}")
    return tuple(map(int, timing.groups())), run.stdout


def compare(base):
    archive = subprocess.check_output(["git", "archive", BASE])
    subprocess.run(["tar", "-xf", "-"], input=archive, cwd=base, check=True)
    (base / "Bench.lean").write_bytes(Path("Bench.lean").read_bytes())
    with (base / "lakefile.lean").open("a") as config:
        config.write("\nlean_exe bench where\n  root := `Bench\n")
    binaries = [build(base), build(Path.cwd())]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["items", "trial", "list_load_us", "list_edits_us",
                     "array_load_us", "array_edits_us"])
    for size in SIZES:
        rows = []
        for trial in range(1, 6):
            order = [0, 1] if trial % 2 else [1, 0]
            pair = {i: measure(binaries[i], size) for i in order}
            if pair[0][1] != pair[1][1]:
                raise RuntimeError(f"Screen IDs differ at {size} items, trial {trial}")
            rows.append(pair[0][0] + pair[1][0])
            writer.writerow([size, trial, *rows[-1]])
            sys.stdout.flush()
        a, b, c, d = [median(col) / 1000 for col in zip(*rows)]
        print(f"| {size:,} | {a:,.2f} | {c:,.2f} | {a/c:.2f}× | "
              f"{b:,.2f} | {d:,.2f} | **{b/d:.2f}×** |", file=sys.stderr)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        compare(Path(temp))
