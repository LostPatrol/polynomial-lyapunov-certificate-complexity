"""Run exact regression checks for both new quantitative and perturbation arguments."""

from fractions import Fraction

import sympy as sp


def check_explicit_constants():
    """Check the rational comparisons used in the endpoint exclusion proof."""
    assert Fraction(144, 2**15) < 1
    assert Fraction(16, 3) * (3 + Fraction(1, 2)) < 19
    assert 27 * 512 > 16 * 26**2
    assert 20 * 8 * 512 < 2**17
    assert 81 * 16 < 2**11
    assert Fraction(2**11, 2**15) == Fraction(1, 16)
    assert 2048 * 4 < 2**15
    print("PASS: explicit endpoint constants")


def check_endpoint_equations():
    """Check the base residuals, Jacobian, and threshold stationarity."""
    c, b = sp.symbols("c b", positive=True)
    xi = sp.symbols("xi", real=True)
    rho = sp.sqrt(1 + c**2)
    cos_two_phi = (c**2 - 1) / rho**2
    sin_two_phi = 2*c / rho**2
    a = b*c*sp.cos(xi)/rho - c
    q_zero = -b*c*sp.sin(xi)/rho + 1 - c*a
    plus = b*rho*cos_two_phi*sp.cos(xi)
    minus = b*rho*sin_two_phi*sp.sin(xi)
    residual = sp.Matrix([q_zero + plus - minus, q_zero + plus + minus])
    closed = sp.Matrix([
        rho**2 - b/rho*sp.cos(xi) - 3*b*c/rho*sp.sin(xi),
        rho**2 - b/rho*sp.cos(xi) + b*c/rho*sp.sin(xi),
    ])
    assert sp.simplify(residual - closed) == sp.zeros(2, 1)
    base = {b: rho**3, xi: 0}
    assert sp.simplify(residual.subs(base)) == sp.zeros(2, 1)
    jacobian = sp.simplify(residual.jacobian([c, xi]).subs(base))
    expected = sp.Matrix([[3*c, -3*c*rho**2], [3*c, c*rho**2]])
    assert sp.simplify(jacobian - expected) == sp.zeros(2, 2)
    assert sp.simplify(jacobian.det() - 12*c**2*rho**2) == 0
    assert sp.simplify(a.subs(base) - c**3) == 0
    assert sp.Matrix([sp.diff(a, c), sp.diff(a, xi)]).subs(base).applyfunc(sp.simplify) == sp.zeros(2, 1)
    print("PASS: two residuals, nonsingular endpoint Jacobian, and threshold stationarity")


if __name__ == "__main__":
    check_explicit_constants()
    check_endpoint_equations()
