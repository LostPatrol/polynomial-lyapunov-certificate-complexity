"""Certify the R16 dyadic polynomial factors over the entire circle using integer bounds."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

# Node denominator, evaluation scale, and coarser distance scale for exact cubes.
ROOT_SCALE = 1 << 22
VALUE_SCALE = 1 << 16
DISTANCE_SCALE = 1 << 18
# Batch size bounds the working arrays for the largest saved factor list.
BATCH = 96


def ceil_div(num, den):
    """Compute exact ceilings for signed Python or NumPy integers."""
    return -((-num) // den)


def verify_case(row, grid):
    """Enclose the logarithmic Lie test for the two rational semicircle charts."""
    import numpy as np

    roots = row["roots"]
    n = len(roots)
    q = ROOT_SCALE
    v = VALUE_SCALE
    d = DISTANCE_SCALE
    if not 0 < n < 2**16 or any(
        len(pair) != 2 or any(type(a) is not int for a in pair) or sum(a*a for a in pair) >= q*q
        for pair in roots
    ):
        raise ValueError("Expected at most 65535 dyadic roots strictly inside the disk.")
    re, im = np.asarray(roots, dtype=np.int64).T
    point_upper = circle_upper = -(1 << 62)
    for sign in (1, -1):
        left = None
        for start in range(-grid, grid + 1, BATCH):
            j = np.arange(start, min(start + BATCH, grid + 1), dtype=np.int64)[:, None]
            den = grid*grid + j*j
            x = sign*q*(grid*grid - j*j) // den
            y = sign*q*(2*grid*j) // den

            # Each coordinate of beta*z is enclosed within 3/q of these fixed-point values.
            xz = (x*re - y*im) // q
            yz = (x*im + y*re) // q
            dx, dy = np.abs(q - xz), np.abs(yz)
            dx_low, dy_low = np.maximum(0, dx - 3), np.maximum(0, dy - 3)
            # Over the next cell the chord moves by at most 2/grid. The distance
            # floor also keeps the fixed-point kernel sums within signed int64.
            dist = np.maximum(dx_low, dy_low) // (q // d) - 2*d // grid
            if np.any(dist < 64):
                raise ValueError("Need a finer mesh to bound curvature with 64-bit integers.")
            den_low = dx_low**2 + dy_low**2
            den_high = (dx + 3)**2 + (dy + 3)**2
            num_high = 2*(yz + 3)*q*v
            ker = ceil_div(num_high, np.where(num_high >= 0, den_low, den_high))
            force = ceil_div(2*(x[:, 0] + y[:, 0] + 2)*v, q)
            values = (ceil_div(ker.sum(axis=1), n) + force).tolist()
            point_upper = max(point_upper, max(values))

            cubes = ceil_div(d**3, dist**3).sum(axis=1).tolist()
            for value, cube_sum in zip(values, cubes):
                if left is not None:
                    left_value, left_cubes = left
                    # Linear interpolation leaves an error bounded by max|g''|/(2*grid**2).
                    error = ceil_div(v*(4*n + 8*left_cubes), 2*n*grid*grid)
                    circle_upper = max(circle_upper, max(left_value, value) + error)
                left = value, cube_sum

    damping = Fraction(row["a"])
    bound = Fraction(circle_upper, v)
    result = {
        "s": row["s"], "degree": 2*n, "damping": str(damping),
        "mesh_cells": 4*grid, "grid_upper": str(Fraction(point_upper, v)),
        "circle_upper": str(bound), "certified_margin": str(damping - bound),
        "passed": bound < damping,
    }
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("--grid", type=int, default=8192, help="Half the cells on each semicircle.")
    args = parser.parse_args()
    if not 2 <= args.grid <= DISTANCE_SCALE or args.grid & (args.grid - 1):
        parser.error("Use a power-of-two grid between 2 and the distance scale.")
    rows = json.loads(args.witnesses.read_text(encoding="utf-8"))
    if not rows:
        parser.error("Provide at least one witness.")
    passed = True
    for row in rows:
        result = verify_case(row, args.grid)
        print(json.dumps(result), flush=True)
        passed &= result["passed"]
    raise SystemExit(0 if passed else 1)
