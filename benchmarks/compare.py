"""Run from the repository root with Lean, Lake and Git on PATH."""
import csv
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import median

BASE = "e5c288efb2e8d4c18fbeb0d4da056f7b78a9e92d"
PREVIOUS = "8372f1de237d7ccdc233772647ab6e3ad1b021b3"
SIZES = (1_000, 10_000, 50_000, 100_000, 500_000, 1_000_000)


def build(directory, revision=None):
    if revision:
        directory.mkdir()
        archive = subprocess.check_output(["git", "archive", revision])
        subprocess.run(["tar", "-xf", "-"], input=archive, cwd=directory, check=True)
        (directory / "Bench.lean").write_bytes(Path("Bench.lean").read_bytes())
        if revision == BASE:
            with (directory / "lakefile.lean").open("a") as config:
                config.write("\nlean_exe bench where\n  root := `Bench\n")
    subprocess.run(["lake", "build", "bench"], cwd=directory, check=True,
                   stdout=sys.stderr)
    return directory / ".lake/build/bin/bench"


def measure(binary, size):
    run = subprocess.run([binary, str(size)], capture_output=True, check=True)
    timing = re.fullmatch(r"load (\d+) µs, first 12 (\d+) µs, 60 edits (\d+) µs",
                          run.stderr.decode().strip())
    if not timing or run.stdout.count(b"[") != 60:
        raise RuntimeError(f"Unexpected benchmark output from {binary}: {run.stderr!r}")
    return tuple(map(int, timing.groups())), run.stdout


def compare(base):
    binaries = [build(base / "list", BASE), build(base / "previous", PREVIOUS),
                build(Path.cwd())]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["items", "trial"] + [f"{version}_{metric}_us"
                    for version in ("list", "previous", "current")
                    for metric in ("load", "first12", "edits60")])
    for size in SIZES:
        rows = []
        for trial in range(3):
            order = [(trial + offset) % 3 for offset in range(3)]
            runs = {i: measure(binaries[i], size) for i in order}
            if len({trace for _, trace in runs.values()}) != 1:
                raise RuntimeError(f"Screen IDs differ at {size} items, trial {trial+1}")
            rows.append([v for i in range(3) for v in runs[i][0]])
            writer.writerow([size, trial + 1, *rows[-1]])
            sys.stdout.flush()
        a, b, c, d, e, f, g, h, i = [median(col) / 1000 for col in zip(*rows)]
        print(f"| {size:,} | {c:,.2f} | {f:,.2f} | {i:,.2f} | {f/i:.2f}× | **{c/i:.2f}×** |",
              file=sys.stderr)
        print(f"| {size:,} | {b:,.2f} | {e:,.2f} | {h:,.2f} | {e/h:.2f}× | {b/h:.2f}× |",
              file=sys.stderr)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        compare(Path(temp))
