"""Check the exact full-circle Lyapunov witnesses and degree exclusions for b=2√2."""

import argparse
from fractions import Fraction
from functools import reduce
import json
from math import gcd
from pathlib import Path

# The rotated forcing is G z + conjugate(G) / z, and its damping is rational.
G = (1, -1)
G_BAR = (1, 1)
ZERO = (0, 0)
TARGET = Fraction(10727, 10000)
BASELINE_UPPER = Fraction(8769, 8192)


def add(u, v):
    """Add two Gaussian numbers stored as real and imaginary parts."""
    return u[0] + v[0], u[1] + v[1]


def scale(u, s):
    """Multiply a Gaussian number by a real scalar."""
    return u[0] * s, u[1] * s


def conjugate(u):
    """Conjugate a Gaussian number."""
    return u[0], -u[1]


def multiply(u, v):
    """Multiply Gaussian integers or Gaussian rationals exactly."""
    return u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]


def dot(u, v):
    """Return the real part of u times the conjugate of v."""
    return u[0] * v[0] + u[1] * v[1]


def moment_columns(n, damping):
    """Return the two Toeplitz moment columns with one common positive denominator."""
    a, b = damping.numerator, damping.denominator
    # Column entries are first generated at denominator step**k.
    step = 4 * b * n
    powers = [step**k for k in range(n + 2)]
    first = [(1, 0), (a * n, -a * n)]
    second = [ZERO, (step // 2, step // 2)]
    for column in (first, second):
        for k in range(1, n + 1):
            multiplier = (2 * (a * n + b * k), 2 * (b * k - a * n))
            older = scale((-column[k - 1][1], column[k - 1][0]), powers[2])
            column.append(add(multiply(multiplier, column[k]), older))
    return powers[-1], tuple(
        [scale(entry, powers[n + 1 - k]) for k, entry in enumerate(column)]
        for column in (first, second)
    )


def divide_integer(numerator, denominator):
    """Check a fraction-free determinant division before returning the quotient."""
    quotient, remainder = divmod(numerator, denominator)
    if remainder:
        raise ArithmeticError("Nonintegral division in the Toeplitz determinant recursion.")
    return quotient


def positive_leading_minors(column):
    """Count the initial positive leading minors of an integer Hermitian Toeplitz matrix."""
    previous, current = 1, column[0][0]
    if current <= 0 or column[0][1] != 0:
        return 0
    # At step m, vector = det(T_{m-1}) times the normalized prediction vector.
    vector = [(1, 0)]
    for m in range(1, len(column)):
        products = [multiply(column[m - j], value) for j, value in enumerate(vector)]
        error = sum(re for re, _ in products), sum(im for _, im in products)
        following = divide_integer(current * current - dot(error, error), previous)
        if following <= 0:
            return m
        if m + 1 == len(column):
            break
        padded = [*vector, ZERO]
        numerator = [scale(entry, current) for entry in padded]
        for j in range(1, m + 1):
            correction = multiply(error, conjugate(padded[m - j]))
            numerator[j] = add(numerator[j], scale(correction, -1))
        vector = [tuple(divide_integer(part, previous) for part in entry) for entry in numerator]
        previous, current = current, following
    return len(column)


def check_exclusion(n, damping, parameter):
    """Require a positive definite rational dual matrix at one half-degree."""
    _, (first, second) = moment_columns(n, damping)
    column = [add(scale(u, parameter.denominator), scale(v, parameter.numerator))
              for u, v in zip(first, second)]
    # A common positive factor has no effect on any leading minor sign.
    content = reduce(gcd, (part for entry in column for part in entry))
    column = [tuple(part // content for part in entry) for entry in column]
    if positive_leading_minors(column) != n + 2:
        raise ValueError(f"Positive definiteness failed for half-degree {n} at a={damping}.")


def squared_modulus(ray):
    """Return the nonnegative Fourier coefficients of the squared modulus of a ray."""
    coefficients = []
    for k in range(len(ray)):
        products = [multiply(ray[j + k], conjugate(value))
                    for j, value in enumerate(ray[:len(ray) - k])]
        coefficients.append((sum(re for re, _ in products), sum(im for _, im in products)))
    return coefficients


def pairing(coefficients, column):
    """Pair conjugate-symmetric sequences using their nonnegative indices."""
    return dot(coefficients[0], column[0]) + 2 * sum(
        dot(coefficient, moment) for coefficient, moment in zip(coefficients[1:], column[1:])
    )


def positive_numerator(n, damping, rays):
    """Build h=1+sum(w_j |q_j|²), with positive exact weights and zero dual moments."""
    if len(rays) != 2 or any(not 1 <= len(ray) <= n + 2 for ray in rays):
        raise ValueError("Expected two rays of order at most n + 1.")
    if any(len(entry) != 2 or any(type(part) is not int for part in entry)
           for ray in rays for entry in ray):
        raise ValueError("Ray coefficients must be pairs of integers.")
    denominator, (first, second) = moment_columns(n, damping)
    squares = [squared_modulus(ray) + [ZERO] * (n + 2 - len(ray)) for ray in rays]
    (u_plus, v_plus), (u_minus, v_minus) = [
        (pairing(coefficients, first), pairing(coefficients, second)) for coefficients in squares
    ]
    crossing = v_minus * u_plus - v_plus * u_minus
    if not (v_plus > 0 > v_minus and crossing > 0):
        raise ValueError(f"The two rational rays do not certify feasibility at a={damping}.")
    # The weights cancel the second moment and balance the first moment of the constant 1.
    weights = [Fraction(-v_minus * denominator, crossing), Fraction(v_plus * denominator, crossing)]
    h = [add(scale(u, weights[0]), scale(v, weights[1])) for u, v in zip(*squares)]
    h[0] = add(h[0], (1, 0))
    if pairing(h, first) != 0 or pairing(h, second) != 0:
        raise ArithmeticError("A dual moment of the constructed numerator failed to vanish.")
    return h


def reconstruct_trace(n, damping, h):
    """Recover p and directly verify the exact coefficient identity L p = h."""
    p = [ZERO] * (n + 2)
    inverse_g = (Fraction(1, 2), Fraction(1, 2))
    p[n] = multiply(scale(h[n + 1], -1), inverse_g)
    for k in range(n, 0, -1):
        diagonal = multiply((damping, Fraction(-k, n)), p[k])
        upper = multiply(G_BAR, p[k + 1])
        p[k - 1] = multiply(add(diagonal, scale(add(upper, h[k]), -1)), inverse_g)
    if p[0][1] != 0:
        raise ArithmeticError("The constant coefficient of the trace is not real.")
    if scale(multiply(G, p[n]), -1) != h[n + 1]:
        raise ArithmeticError("The highest Fourier coefficient does not match the numerator.")
    for k in range(n + 1):
        lower = conjugate(p[1]) if k == 0 else p[k - 1]
        diagonal = multiply((damping, Fraction(-k, n)), p[k])
        off_diagonal = add(multiply(G, lower), multiply(G_BAR, p[k + 1]))
        if add(diagonal, scale(off_diagonal, -1)) != h[k]:
            raise ArithmeticError(f"Trace and numerator differ at Fourier index {k}.")
    return p[:-1]


def check_witness(witness):
    """Check the exact all-circle numerator and return the trace and damping shift."""
    n = witness["half_degree"]
    construction = Fraction(witness["construction_damping"])
    if type(n) is not int or n < 1 or not 0 < construction < TARGET:
        raise ValueError("Invalid half-degree or construction damping.")
    h = positive_numerator(n, construction, witness["rays"])
    return reconstruct_trace(n, construction, h), TARGET - construction


def verify(data):
    """Check both minima, their margin brackets, and both exact traces."""
    if Fraction(data["damping"]) != TARGET or Fraction(data["baseline_upper"]) != BASELINE_UPPER:
        raise ValueError("The certificate data are for a different comparison.")
    strict = data["strict"]
    retained = data["baseline_margin"]
    n_strict = strict["witness"]["half_degree"]
    n_retained = retained["witness"]["half_degree"]
    if len(strict["exclusions"]) != n_strict - 1 or not n_strict <= n_retained:
        raise ValueError("The strict minimum has incomplete exclusions.")
    if len(retained["exclusions"]) != n_retained - n_strict:
        raise ValueError("The baseline-margin minimum has incomplete exclusions.")
    for n, parameter in enumerate(strict["exclusions"], 1):
        check_exclusion(n, TARGET, Fraction(parameter))
    for n, parameter in enumerate(retained["exclusions"], n_strict):
        check_exclusion(n, BASELINE_UPPER, Fraction(parameter))
    traces = []
    for label, item in (("strict", strict), ("baseline_margin", retained)):
        witness = item["witness"]
        trace, margin = check_witness(witness)
        upper = item["margin_exclusion"]
        failed_damping = Fraction(upper["damping"])
        if not 0 < failed_damping < TARGET - margin:
            raise ValueError(f"Invalid damping for the margin bracket for {label}.")
        check_exclusion(witness["half_degree"], failed_damping, Fraction(upper["parameter"]))
        if label == "baseline_margin" and margin < TARGET - BASELINE_UPPER:
            raise ValueError("The comparison witness does not retain the baseline margin.")
        traces.append({
            "scope": label, "degree": 2 * (len(trace) - 1), "guaranteed_margin": str(margin),
            "excluded_margin": str(TARGET - failed_damping),
            "fourier_nonnegative_indices": [[str(re), str(im)] for re, im in trace],
        })
    print(json.dumps({
        "forcing": "2sqrt(2)", "damping": str(TARGET),
        "strict_minimum_degree": traces[0]["degree"],
        "strict_degree_exclusions": len(strict["exclusions"]),
        "strict_degree_margin_lower": traces[0]["guaranteed_margin"],
        "strict_degree_margin_upper": traces[0]["excluded_margin"],
        "baseline_margin": str(TARGET - BASELINE_UPPER),
        "baseline_margin_minimum_degree": traces[1]["degree"],
        "additional_baseline_margin_exclusions": len(retained["exclusions"]),
        "baseline_margin_degree_witness_margin": traces[1]["guaranteed_margin"],
        "baseline_margin_degree_margin_upper": traces[1]["excluded_margin"],
        "verification": "exact integer and rational arithmetic over the full circle",
    }, indent=2))
    return traces


def main():
    """Read the frozen rational data and optionally export the exact Fourier traces."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--trace-output", type=Path)
    args = parser.parse_args()
    traces = verify(json.loads(args.data.read_text(encoding="utf-8")))
    if args.trace_output:
        with args.trace_output.open("x", encoding="utf-8") as stream:
            json.dump(traces, stream, indent=2)
            stream.write("\n")


if __name__ == "__main__":
    main()
