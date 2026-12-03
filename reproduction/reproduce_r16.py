"""Run R16 in a project-local copy and optionally freeze its nodes as dyadics."""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import sys

from verify_r16 import ROOT_SCALE

# The archived values are the default. The marker isolates tuning to these two constants.
ARCHIVED_PARAMETERS = "    N=int(np.ceil(32/B)); k=0.02"
ROOT_CHECK = "    if np.max(np.abs(roots))>=1: raise ValueError('node outside disk')"
# These exact dampings are slightly below the corresponding archived floating targets.
DAMPING = {0.25: "1261/1000", 0.18: "2287/2000", 0.125: "10727/10000"}


def reproduce(output, multiplier, shift, freeze):
    """Execute the historical source with an output-only hook at the root check."""
    project = Path(__file__).resolve().parents[3]
    archive = project / "experiments" / "round16" / "numerical_check.py"
    output.mkdir(parents=True, exist_ok=False)
    script = output / archive.name
    source = archive.read_text(encoding="utf-8")
    if source.count(ARCHIVED_PARAMETERS) != 1 or source.count(ROOT_CHECK) != 1:
        raise ValueError("Unexpected R16 source; inspect the archived script before running.")
    if (multiplier, shift) == (32, 0.02):
        shutil.copy2(archive, script)
    else:
        source = source.replace(
            ARCHIVED_PARAMETERS, f"    N=int(np.ceil({multiplier!r}/B)); k={shift!r}"
        )
        script.write_text(source, encoding="utf-8")
    root_line = source[:source.index(ROOT_CHECK)].count("\n") + 1
    program = compile(source, str(script.resolve()), "exec")
    witnesses = []

    def capture(frame, event, _value):
        """Record the existing floating point nodes immediately before their radius test."""
        if event == "line" and frame.f_lineno == root_line:
            scale = frame.f_locals["s"]
            nodes = frame.f_locals["roots"]
            witnesses.append(
                {
                    "s": str(scale),
                    "a": DAMPING[scale],
                    "roots": [
                        [round(float(z.real) * ROOT_SCALE), round(float(z.imag) * ROOT_SCALE)]
                        for z in nodes
                    ],
                }
            )
        return capture

    def trace_program(frame, event, _value):
        """Trace only the archived program body."""
        return capture if event == "call" and frame.f_code is program else None

    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"
    previous_trace = sys.gettrace()
    sys.settrace(trace_program if freeze else previous_trace)
    try:
        exec(program, {"__file__": str(script.resolve()), "__name__": "__main__"})
    finally:
        sys.settrace(previous_trace)
    if freeze:
        if len(witnesses) != len(DAMPING):
            raise ValueError("The archive did not emit all three node lists.")
        with freeze.open("x", encoding="utf-8") as handle:
            rows = ",\n".join("  " + json.dumps(row, separators=(",", ":")) for row in witnesses)
            handle.write("[\n" + rows + "\n]\n")
    for row in json.loads(script.with_name("numerical_results.json").read_text(encoding="utf-8")):
        ratio = row["max_positive_error_over_smoothed_slack"]
        status = "PASS" if ratio <= Fraction(1, 2) else "FAIL"
        print(f"s={row['s']}: sampled half-slack target {status} (ratio {ratio:.9f})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="New run directory.")
    parser.add_argument("--multiplier", type=int, default=32, help="Use N=ceil(multiplier/B).")
    parser.add_argument("--shift", type=float, default=0.02, help="Use this mass-depth multiplier.")
    parser.add_argument("--freeze", type=Path, help="Write the dyadic nodes to a new JSON file.")
    args = parser.parse_args()
    if args.multiplier <= 0 or not 0 < args.shift < 1:
        parser.error("Require a positive multiplier and 0 < shift < 1.")
    reproduce(args.output, args.multiplier, args.shift, args.freeze)
