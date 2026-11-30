"""Exact radial checks and energy integrals for the three-dimensional Hooke atom.

Run with Python 3 and SymPy. All energies are in hartree and hbar = m_e = 1.
The external potential seen by each electron is |r_i|^2/8.
"""

from sympy import Rational, Symbol, diff, exp, integrate, oo, pi, simplify, sqrt

r = Symbol("r", positive=True)
R = Symbol("R", positive=True)
Q = Rational


def radial_laplacian(f, x):
    return diff(f, x, 2) + 2 * diff(f, x) / x


def radial_expectation(weight, observable, variable):
    norm = integrate(weight, (variable, 0, oo))
    return simplify(integrate(observable * weight, (variable, 0, oo)) / norm)


def main():
    g = exp(-R**2/2)
    f = (1+r/2)*exp(-r**2/8)
    h_cm = -radial_laplacian(g, R)/4 + R**2*g/4
    h_rel = -radial_laplacian(f, r) + (r**2/16 + 1/r)*f
    assert simplify(h_cm - Q(3, 4)*g) == 0
    assert simplify(h_rel - Q(5, 4)*f) == 0
    assert simplify(diff(f, r).limit(r, 0, dir="+") / f.limit(r, 0, dir="+")) == Q(1, 2)
    print("CM and relative differential residuals = 0; relative cusp = 1/2")

    w_cm, w_rel = R**2*g**2, r**2*f**2
    V = radial_expectation(w_cm, R**2/4, R) + radial_expectation(w_rel, r**2/16, r)
    W = radial_expectation(w_rel, 1/r, r)
    T = (radial_expectation(w_cm, (diff(g, R)/g)**2/4, R)
         + radial_expectation(w_rel, (diff(f, r)/f)**2, r))
    N2 = simplify(1 / ((4*pi)**2 * integrate(w_cm, (R, 0, oo)) * integrate(w_rel, (r, 0, oo))))
    A = 8 + 5*sqrt(pi)
    assert simplify(N2 - 1/(4*pi**Q(5, 2)*A)) == 0
    assert simplify(T + W + V - 2) == 0
    assert simplify(2*T - 2*V + W) == 0
    for label, measured, exact in [
        ("T", T, (10+7*sqrt(pi))/(2*A)),
        ("W_ee", W, (4+2*sqrt(pi))/A),
        ("V_ext", V, (14+9*sqrt(pi))/(2*A)),
        ("F[n0]", T+W, (18+11*sqrt(pi))/(2*A)),
    ]:
        assert simplify(measured - exact) == 0, label
        print(f"{label} = {exact} = {exact.evalf(12)} Ha")


if __name__ == "__main__":
    main()
