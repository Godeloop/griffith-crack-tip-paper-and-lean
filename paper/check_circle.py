"""A physical-space vs. projection-space check of the English manuscript.

An admissible competitor adds a circle of radius a centered at the original
tip, and adds b*S*x to the displacement inside the circle (S symmetric).
The exterior displacement and the old slit are kept. The parameter b is
chosen to minimize bulk energy on this family. All calculations are in
the normalization of equation (1.1). Requires NumPy, no file or network I/O.
"""
import numpy as np
from numpy.polynomial.legendre import leggauss

pi = np.pi


def rule(n, low, high):
    x, w = leggauss(n)
    return (high + low) / 2 + x * ((high - low) / 2), w * ((high - low) / 2)


def half_energy(n):
    """Gagliardo integral for f(t)=sqrt((1-t^2)_+), including both tails.

    Inside [-1,1]^2 use t=cos(theta), s=cos(phi). The squared quotient
    is cot^2((theta+phi)/2). Reflect in theta+phi=pi, then set
    theta=u*v, phi=u*(1-v). The remaining exterior integral is elementary.
    """
    u, wu = rule(n, 0, pi)
    v, wv = rule(n, 0, 1)
    u = u[:, None]
    kernel = u * np.sin(u*v) * np.sin(u*(1-v)) / np.tan(u/2)**2
    assert np.isfinite(kernel).all()
    inside = 2 * np.sum(wu[:,None]*kernel*wv[None,:])
    # Two orderings, with inner integral 1/(1-t) + 1/(1+t).
    return (inside + 8) / (2*pi)


def physical(lam, mu, a, S, n):
    """Constant quadratic density, plus boundary work at unit amplitude.

    Compute traction directly from the radial and angular derivatives of
    the displacement (1.3). The two slit faces are traction free. There is
    no boundary work from a shrinking circle around the origin.
    """
    E = 4*mu*(lam+mu)/(lam+2*mu)
    kap = (lam+3*mu)/(lam+mu)
    th, w = rule(n, -pi, pi)
    nr = np.stack([np.cos(th), np.sin(th)], axis=1)
    nt = np.stack([-np.sin(th), np.cos(th)], axis=1)
    h = np.stack([np.cos(th/2), np.sin(th/2)], axis=1)
    dh = np.stack([-np.sin(th/2), np.cos(th/2)], axis=1)/2
    k = np.sqrt(E)/(4*mu*np.sqrt(pi*a))
    radial = k*(kap-np.cos(th))[:,None]*h/2
    angular = k*(np.sin(th)[:,None]*h+(kap-np.cos(th))[:,None]*dh)
    G = radial[:,:,None]*nr[:,None,:] + angular[:,:,None]*nt[:,None,:]
    stress = mu*(G+G.transpose(0,2,1)) + lam*np.trace(G,axis1=1,axis2=2)[:,None,None]*np.eye(2)
    traction = np.einsum('ijk,ik->ij', stress, nr)
    linear = 2*a*a*(w @ np.sum(traction*(nr @ S.T), axis=1))
    quadratic = pi*a*a*(2*mu*np.sum(S*S)+lam*np.trace(S)**2)
    return quadratic, linear


def projections(lam, mu, a, S, n):
    """Compute the retained energy and residual, and the mixed integral.

    The Fourier transform of the disk is radial. The radial integral of
    its squared modulus with the Plancherel weight is area/pi per angle.
    The longitudinal line transform is 2*(q.S.q)*sqrt((a^2-t^2)_+).
    """
    E = 4*mu*(lam+mu)/(lam+2*mu)
    J = 4/np.sqrt(pi*E)
    y, w = rule(n, 0, 1)
    alpha = np.concatenate([-pi/2+pi/2*y*y, pi/2-pi/2*y*y])
    weights = np.tile(w*pi*y, 2)
    c, s = np.cos(alpha), np.sin(alpha)
    p, q = np.stack([c,s],axis=1), np.stack([-s,c],axis=1)
    d = np.sum((q @ S)*q, axis=1)
    stress = 2*mu*S+lam*np.trace(S)*np.eye(2)
    normal = np.sum((p @ stress)*p, axis=1)
    shear = np.sum((p @ stress)*q, axis=1)
    residual = a*a*(weights @ (normal**2/(lam+2*mu)+shear**2/mu))
    retained = E/(2*pi)*(weights @ ((2*a*d)**2*half_energy(n)))
    # t = a*sin(phi)^2 handles the singular weight at zero.
    phi, wf = rule(n, 0, pi/2)
    integral = 2*a**1.5*(wf @ (np.cos(phi)**2*np.sqrt(1+np.sin(phi)**2)))
    linear = E/(2*pi)*(weights @ (J*np.sqrt(c)*2*d*integral))
    return residual, retained, linear


def run(n):
    # Tensile, shear, compressive, anisotropic strain perturbations.
    fields = [np.eye(2), np.array([[0.,1.],[1.,0.]]),
              np.diag([-0.3,-1.2]), np.array([[1.,-.8],[-.8,-1.7]])]
    worst_quad = worst_mix = 0.
    min_reserve = np.inf
    count = 0
    for lam, mu in [(-4,5), (0,1), (7,2), (50,1)]:
        for a in [.125, 1., 3.]:
            for S in fields:
                A, L = physical(lam,mu,a,S,n)
                D, Q, cross = projections(lam,mu,a,S,n)
                worst_quad = max(worst_quad, abs(A-D-Q)/A)
                worst_mix = max(worst_mix, abs(L-cross)/(1+abs(L)))
                # At optimal b, also test two nonoptimal perturbations.
                assert np.isfinite([A, L, D, Q, cross]).all() and A > 0
                for b in [-L/(2*A), -.4/np.sqrt(a), .7/np.sqrt(a)]:
                    bulk = A*b*b + L*b
                    gap = bulk + 2*pi*a
                    # P_alpha = (-infinity, a]. The signed excess is a.
                    assert bulk >= b*b*D - 4*a/pi - 1e-9
                    # Integral of m over the unit circle is 16/pi.
                    reserve = (gap - b*b*D - a*(2*pi-16/pi))/a
                    min_reserve = min(min_reserve, reserve)
                    count += 1
    assert worst_quad < 2e-11 and worst_mix < 2e-11 and min_reserve >= -1e-10
    print(f"order {n}: {count} competitors, max |A-D-Q|/A = {worst_quad:.3g}, "
          f"max |L-cross|/(1+|L|) = {worst_mix:.3g}, min (excess-bound)/a = {min_reserve:.8f}")


if __name__ == "__main__":
    for order in (48, 96):
        run(order)
