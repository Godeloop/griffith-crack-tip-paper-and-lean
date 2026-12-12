"""Algebraic and numerical checks for griffith.tex, not a proof of minimality.

Run with Python 3, SymPy and mpmath. No files or network access are needed.
The polynomial identities are checked modulo c**2 + s**2 - 1, where
c = cos(theta/2), s = sin(theta/2). Lengths and bulk energies use (1).
"""
from itertools import product

import mpmath as mp
import sympy as sp


def symbolic_checks():
    lam = sp.Symbol("lambda", real=True)
    mu, r = sp.symbols("mu r", positive=True)
    c, s = sp.symbols("c s", real=True)
    E = 4 * mu * (lam + mu) / (lam + 2 * mu)
    kap = (lam + 3 * mu) / (lam + mu)
    cos_t, sin_t = c**2 - s**2, 2*c*s
    check_count = 0

    def zero(expr):
        nonlocal check_count
        num = sp.cancel(expr).as_numer_denom()[0]
        rem = sp.rem(sp.expand(num), c**2 + s**2 - 1, s)
        if sp.expand(rem) != 0:
            raise AssertionError(sp.factor(rem))
        check_count += 1

    def dt(f):
        return (c * sp.diff(f, s) - s * sp.diff(f, c))/2

    def dx(f):
        return cos_t * sp.diff(f, r) - sin_t * dt(f)/r

    def dy(f):
        return sin_t * sp.diff(f, r) + cos_t * dt(f)/r

    # Use units C = sqrt(E)/(2*sqrt(pi)), so u/C and Phi/C are rational.
    u = sp.sqrt(r)*(kap - cos_t)*sp.Matrix([c, s])/(2*mu)
    u_lln = sp.sqrt(r)*sp.Matrix([
        -(lam + mu)*(4*c**3-3*c) + (lam+5*mu)*c,
        -(lam + mu)*(3*s-4*s**3) + (3*lam+7*mu)*s,
    ])/(4*mu*(lam+mu))
    for z in (u - u_lln):
        zero(z/sp.sqrt(r))
    jump = (u.subs({c: 0, s: 1}) - u.subs({c: 0, s: -1}))/sp.sqrt(r)
    zero(jump[0])
    zero(jump[1] - 8/E)
    grad = sp.Matrix([[dx(f), dy(f)] for f in u])
    sigma = mu * (grad + grad.T) + lam * sp.trace(grad) * sp.eye(2)
    phi = sp.Rational(4, 3)*r**sp.Rational(3, 2)*c**3
    airy = sp.Matrix([[dy(dy(phi)), -dy(dx(phi))],
                      [-dx(dy(phi)), dx(dx(phi))]])
    for z in (sigma - airy):
        zero(z*sp.sqrt(r))
    for z in sigma.subs({c: 1, s: 0}) * sp.sqrt(r) - sp.eye(2):
        zero(z)
    for sign in (-1, 1):
        for z in sigma.subs({c: 0, s: sign})[:, 1]:
            zero(z)
    for i in (0, 1):
        zero((dx(sigma[i, 0]) + dy(sigma[i, 1]))*r**sp.Rational(3, 2))

    x, y, z = sp.symbols("x y z", real=True)
    W = 2*mu*(x*x + 2*y*y + z*z) + lam*(x+z)**2
    zero(W - E*z*z - 4*mu*y*y - (lam+2*mu)*(x + lam*z/(lam+2*mu))**2)
    # (2C/pi) is the stress prefactor, (E/(4pi))*J is the slice prefactor.
    C_sq, J_sq = E/(4*sp.pi), 16/(sp.pi*E)
    zero(4*C_sq - E**2*J_sq/16)
    zero(E*J_sq/8 * (sp.pi/2) - 1)
    print(f"Exact checks: {check_count} polynomial or rational identities passed.")


def angular_checks():
    """Compare the singular integral (10) with differentiated displacements."""
    mp.mp.dps = 45
    pi, sin, cos, sqrt = mp.pi, mp.sin, mp.cos, mp.sqrt
    worst = mp.mpf(0)
    for i, angle in enumerate(("-3.04", "-1.53", "-0.01", "0.25", "1.23", "2.7", "3.13")):
        t = mp.mpf(angle)
        lam, mu = [(-4, 5), (7, 2), (0, 1)][i % 3]
        k = mp.mpf(lam+3*mu)/(lam+mu)
        r = mp.mpf(i+2)/5
        x, y = r*cos(t), r*sin(t)

        def u(a, b, j):
            # u / C, as in symbolic_checks, differentiated in Cartesian coordinates.
            R, T = sqrt(a*a + b*b), mp.atan2(b, a)
            return sqrt(R)*(k-a/R)*[cos, sin][j](T/2)/(2*mu)

        grad = mp.matrix([[mp.diff(lambda a: u(a, y, j), x),
                           mp.diff(lambda b: u(x, b, j), y)] for j in range(2)])
        sig = mu*(grad+grad.T) + lam*(grad[0, 0]+grad[1, 1])*mp.eye(2)
        beta = abs(t)

        def integrand(z, a, b):
            # alpha starts at the singular endpoint. The square removes its pole.
            if z == 0:
                factor = 2*sqrt(sin(beta)/r)
            else:
                factor = 2*z*sqrt(max(0, sin(beta+z*z))/(r*sin(z*z)))
            alpha = mp.sign(t)*(beta-pi/2+z*z)
            q = (-sin(alpha), cos(alpha))
            return factor*q[a]*q[b]

        for a, b in [(0, 0), (0, 1), (1, 1)]:
            integral = 2/pi * mp.quad(lambda z: integrand(z, a, b), [0, sqrt(pi-beta)])
            worst = max(worst, abs(integral-sig[a, b]))
    print("Stress integral: maximum absolute error in sigma/C =", mp.nstr(worst, 6))
    if worst > mp.mpf("1e-28"):
        raise AssertionError("Stress reconstruction failed")


def rearrangement_checks():
    """Finite analogues of the two-sets argument, including gaps and interlacing."""
    count = 0
    for n in range(2, 10):
        # Strictly decreasing positive integer weights avoid round-off.
        def score(S, T):
            return sum((n-abs(i-j))**2 for i in S for j in T)
        lower = {(a, b): score(range(a), range(n-b, n))
                 for a in range(1, n) for b in range(1, n+1-a)}
        for states in product((0, 1, 2), repeat=n):
            if 1 not in states or 2 not in states:
                continue
            A = [i for i, v in enumerate(states) if v == 1]
            B = [i for i, v in enumerate(states) if v == 2]
            if score(A, B) < lower[len(A), len(B)]:
                raise AssertionError(f"Rearrangement failure: {states}")
            count += 1
    print(f"Discrete interaction check: {count} disjoint pairs, no failure.")


def half_order_checks():
    """Test the signed endpoint formula by reducing the double integral directly.

    For a shift by +1 use d(t)=sqrt((1-t)_+)-sqrt((-t)_+).
    On the negative axis t=-sinh(u)^2 the value is exp(-u).
    Evaluate the five nonzero blocks of the difference quotient on
    A=(-inf,0), B=(0,1), C=(1,inf). A-A and A-B reduce to one-dimensional
    integrals after a change of variables, as detailed below.
    """
    mp.mp.dps = 40
    log, pi = mp.log, mp.pi
    # A-A: set x=sinh(u)^2, y=sinh(v)^2 with u>v, z=u+v, w=u-v.
    # Jacobian in z,w equals (sinh(z)^2-sinh(w)^2)/2.
    # After integrating 0<w<z, put t=exp(-z).
    def aa(t):
        # integral of sech(w/2)^2 * [1-sinh(w)^2/sinh(z)^2]
        z = -log(t)
        return 2*mp.tanh(z/2) - 2*(mp.sinh(z)-z)/mp.sinh(z)**2

    # A-B: x=-t>0, y in (0,1). Put v=sqrt(1-y), d=sqrt(1+x)-sqrt(x).
    # Integrate 2 v (d-v)^2/(1+x-v^2)^2 in v explicitly, then x=sinh(u)^2.
    def ab(u):
        a = mp.cosh(u)
        b = mp.sinh(u)
        d = mp.exp(-u)
        # integral = (d^2+a^2-2d)/b^2 - d^2/a^2 - 1
        #            + log(b^2/a^2) + 2d/a atanh(1/a).
        # Use log(coth(u/2)) instead of atanh(1/a) near zero.
        return 2*a*b * (((1-d)/b)**2 - (d/a)**2
                         + 2*log(b/a) + 2*d/a*log(mp.coth(u/2)))

    # A-C is int exp(-2u)*2*tanh(u) du, B-B is int 1/(sqrt(s)+sqrt(t))^2,
    # and B-C is int_0^1 (1-t)/(1-t) dt.
    AA = mp.quad(aa, [0, 1])
    AB = mp.quad(ab, [0, 1, 5, 13, 20])
    AC = 2*log(2)-1
    BB = 4*log(2)-2
    BC = 1
    energy = (AA+2*AB+2*AC+BB+2*BC)/(2*pi)
    linear = mp.quad(lambda s: 2*mp.sqrt(1-s*s), [0, 1])
    # A negative shift changes d to a translated -d and removes the linear term.
    errors = [abs(energy-linear+pi/4), abs(energy-pi/4)]
    print("Half-order energy, +/- shifts: maximum error =", mp.nstr(max(errors), 6))
    if max(errors) > mp.mpf("1e-14"):
        raise AssertionError((AA, AB, AC, BB, BC, energy))


def length_checks():
    """Check the projected excess and overlap bound on reduced geometric cases."""
    from math import atan2, cos, hypot, pi, sin

    R = 5
    tail = ((-R, 0), (-1, 0))
    cases = {
        "retract": ([tail], -1.0),
        "extend": ([((-R, 0), (2, 0))], 2.0),
        "gap": ([tail, ((1, 0), (3, 0))], 1.0),
        "two tilted": ([tail, ((-1, 0), (1, 2)), ((-1, 0), (1, -1))], None),
        "detached + overlap": ([tail, ((0, 1), (2, 1)), ((1, -1), (3, -1)),
                                ((-2, 2), (-1, 3))], None),
    }
    N = 8192
    for name, (segments, exact) in cases.items():
        projected, wbound, surface = 0.0, -R, -R
        for (x, y), (X, Y) in segments:
            length = hypot(X-x, Y-y)
            b = atan2(abs(Y-y), abs(X-x))
            surface += length
            wbound += length * (2/pi)*(sin(b)+(pi/2-b)*cos(b))
        for i in range(N):
            alpha = pi*((i + .5)/N - .5)
            c, s = cos(alpha), sin(alpha)
            intervals = sorted(sorted(x*c+y*s for x, y in edge) for edge in segments)
            end = -R*c
            excess = -R*c
            for a, b in intervals:
                excess += max(0, b-max(a, end))
                end = max(end, b)
            projected += 2*c*excess/N
        if projected > wbound+1e-6 or wbound > surface+1e-8:
            raise AssertionError(name)
        if exact is not None and abs(projected-exact) > 1e-9:
            raise AssertionError(name)
        print(f"{name:>20}: projected={projected: .7f}, "
              f"orientation bound={wbound: .7f}, length change={surface: .7f}")


if __name__ == "__main__":
    symbolic_checks()
    angular_checks()
    half_order_checks()
    rearrangement_checks()
    length_checks()

