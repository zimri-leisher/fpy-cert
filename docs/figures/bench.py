#!/usr/bin/env python3
"""Times ./fpyc and the Fpy compiler on the same sequences, for the benchmark figure of the report.

    python3 docs/figures/bench.py [FPY]

FPY is a checkout of Fpy with its virtualenv and LLVM backend installed (default: ../fpy, next to
this project). Run `make fpyc` first.

A sequence of size n is a sum of n I64 terms which alternate between a telemetry read and a
constant. Each compiler is run on it as a command, RUNS times, and the median time in seconds goes
to bench.dat, which main.tex plots. Fpy has nan where it rejects the sequence.
"""

import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
FPY = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT.parent / "fpy"

SIZES = [1, 2, 5, 10, 20, 50, 100, 200, 326, 500, 1000, 2000, 5000, 10000]
RUNS = 10

# The I64 telemetry channel of the dictionary in Fpy's tests
DICTIONARY = FPY / "test" / "fpy" / "RefTopologyDictionary.json"
CHANNEL_ID = 268455953
CHANNEL_NAME = "Ref.typeDemo.ScalarI64Ch"


def terms(n: int, channel: str) -> str:
    return " + ".join(channel if k % 2 == 0 else f"I64({k % 97 + 1})" for k in range(n))


def median_time(command: list[str]) -> float:
    """The median time of the command in seconds, or nan if it fails"""
    times = []
    for _ in range(RUNS):
        start = time.perf_counter()
        result = subprocess.run(command, capture_output=True)
        times.append(time.perf_counter() - start)
        if result.returncode != 0:
            return float("nan")
    return statistics.median(times)


def main() -> None:
    rows = ["n fpyc fpy"]
    with tempfile.TemporaryDirectory() as tmp:
        channels = Path(tmp) / "channels.txt"
        channels.write_text(f"{CHANNEL_ID} I64\n")
        fpye, fpy, out = Path(tmp) / "seq.fpye", Path(tmp) / "seq.fpy", Path(tmp) / "out.ll"
        for n in SIZES:
            fpye.write_text(terms(n, f"tlm({CHANNEL_ID})") + "\n")
            # Fpy has no result, so the sum goes out as a command argument
            fpy.write_text("Ref.typeDemo.SEND_SCALARS(Ref.ScalarStruct(0, 0, 0, "
                           + terms(n, CHANNEL_NAME) + ", 0, 0, 0, 0, 0.0, 0.0))\n")
            ours = median_time([str(ROOT / "fpyc"), "-c", str(channels), "-o", str(out), str(fpye)])
            theirs = median_time([str(FPY / ".venv" / "bin" / "fprime-fpyc"), "-d", str(DICTIONARY),
                                  "--emit", "llvm-ir", "-o", str(out), str(fpy)])
            rows.append(f"{n} {ours:.5f} {theirs:.5f}")
            print(rows[-1], flush=True)
    (HERE / "bench.dat").write_text("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
