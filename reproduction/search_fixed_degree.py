"""Generate candidate dual parameters and positive Fourier numerators for exact checking."""

import argparse
from fractions import Fraction
import json
from math import lcm
from pathlib import Path

from mpmath import mp

from verify_fixed_degree import BASELINE_UPPER, TARGET, moment_columns

# These short rays give the inequalities 3 ± 2x > 0 for a positive dual matrix.
LEFT_RAY = (1, 1 + 1j)
RIGHT_RAY = (1, -1 - 1j)


def first_nonpositive_pivot(column):
    """Return a Rayleigh direction at the first nonpositive Toeplitz pivot."""
    pivot = column[0].real
    ray = [mp.mpc(1)]
    for m in range(1, len(column)):
        error = sum(column[m - j] * value for j, value in enumerate(ray))
        reflection = -error / pivot
        pivot -= (error.real**2 + error.imag**2) / pivot
        ray = [ray[0], *[ray[j] + reflection * ray[m - j].conjugate() for j in range(1, m)], reflection]
        if pivot <= 0:
            return pivot, ray
    return pivot, None


def moment_slope(ray, column):
    """Compute the coefficient of x in the ray's affine Toeplitz pairing."""
    return 2 * sum(
        (ray[i].conjugate() * ray[j] * column[i - j]).real
        for i in range(1, len(ray)) for j in range(i)
    )


def round_ray(ray, digits):
    """Round a scaled Rayleigh direction to a list of Gaussian integers."""
    ray = [mp.mpc(value) for value in ray]
    factor = 10**digits / max(max(abs(value.real), abs(value.imag)) for value in ray)
    return [[int(mp.nint(value.real * factor)), int(mp.nint(value.imag * factor))] for value in ray]


def classify(n, damping):
    """Seek a dual PD point or two rays whose linear inequalities are incompatible."""
    # The admissible interval in x can be far narrower than machine precision.
    with mp.workdps(60 + 3 * n):
        denominator, columns = moment_columns(n, damping)
        base, slope = [[mp.mpc(re, im) / denominator for re, im in column] for column in columns]
        left, right = mp.mpf(-3) / 2, mp.mpf(3) / 2
        ray_left, ray_right = LEFT_RAY, RIGHT_RAY
        for _ in range(10 * n + 150):
            x = (left + right) / 2
            if not left < x < right:
                break
            pivot, ray = first_nonpositive_pivot([u + x * v for u, v in zip(base, slope)])
            if ray is None:
                return mp.nstr(x, n + 24), None
            gradient = moment_slope(ray, slope)
            if gradient > 0:
                left, ray_left = x - pivot / gradient, ray
            elif gradient < 0:
                right, ray_right = x - pivot / gradient, ray
            else:
                break
            if left > right:
                return None, [round_ray(direction, n + 24) for direction in (ray_left, ray_right)]
    raise ArithmeticError(f"Search unresolved at half-degree {n}, damping {damping}.")


def witness(n, damping, rays):
    """Record the input to the exact Fourier reconstruction."""
    return {"half_degree": n, "construction_damping": str(damping), "rays": rays}


def scan(damping, start, limit):
    """Find candidate lower certificates consecutively, with no monotonicity in degree assumed."""
    excluded = []
    for n in range(start, limit + 1):
        parameter, rays = classify(n, damping)
        print(f"a={damping}, degree {2 * n}: {'dual parameter' if rays is None else 'positive numerator'}", flush=True)
        if rays is not None:
            return n, excluded, rays
        excluded.append(parameter)
    raise ValueError(f"No upper witness at a={damping} through degree {2 * limit}.")


def search_margin(n, feasible, digits):
    """Bracket the fixed-degree threshold using a rational damping grid."""
    scale = lcm(10**digits, feasible.denominator)  # Include the known feasible endpoint exactly.
    high = int(feasible * scale)
    _, rays = classify(n, feasible)
    if rays is None:
        raise ArithmeticError("Initial feasible damping failed the search.")
    # Expand away from the feasible endpoint until a dual parameter is available.
    step = max(1, scale // 1000)
    while True:
        low = max(scale, high - step)
        parameter, trial_rays = classify(n, Fraction(low, scale))
        if parameter is not None:
            break
        if low == scale:
            raise ArithmeticError("Expected an infeasible endpoint at a=1.")
        high, rays, step = low, trial_rays, 2 * step
    # Damping is monotone at a fixed degree because L_a p is affine in a with positive slope p.
    while high - low > 1:
        mid = (low + high) // 2
        trial_parameter, trial_rays = classify(n, Fraction(mid, scale))
        if trial_parameter is None:
            high, rays = mid, trial_rays
        else:
            low, parameter = mid, trial_parameter
    return witness(n, Fraction(high, scale), rays), {"damping": str(Fraction(low, scale)), "parameter": parameter}


def main():
    """Search the benchmark and save candidates for the separate integer/rational checker."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-half-degree", type=int, default=100)
    parser.add_argument("--margin-digits", type=int, default=8)
    args = parser.parse_args()
    n, strict_excluded, _ = scan(TARGET, 1, args.max_half_degree)
    m, baseline_excluded, _ = scan(BASELINE_UPPER, n, args.max_half_degree)
    strict_witness, margin_exclusion = search_margin(n, TARGET, args.margin_digits)
    baseline_witness, baseline_margin_exclusion = search_margin(m, TARGET, args.margin_digits)
    data = {
        "damping": str(TARGET), "baseline_upper": str(BASELINE_UPPER),
        "strict": {"exclusions": strict_excluded, "witness": strict_witness, "margin_exclusion": margin_exclusion},
        "baseline_margin": {"exclusions": baseline_excluded, "witness": baseline_witness,
                            "margin_exclusion": baseline_margin_exclusion},
    }
    with args.output.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2)
        stream.write("\n")
    print(f"Strict degree {2 * n}, construction a={strict_witness['construction_damping']}. "
          f"Baseline-margin degree {2 * m}, construction a={baseline_witness['construction_damping']}. "
          "Verify all candidates with verify_fixed_degree.py.")


if __name__ == "__main__":
    main()
