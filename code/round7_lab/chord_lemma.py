"""Exact expansion of the lemma on opposite sides of a small square (computer algebra).

Midpoint of the outer side at distance 1 from the centre, side s, angle zeta to the circle.
sigma0, sigma2 = slopes -dr/dtheta of the outer and the inner side.
Claim: sigma0 - sigma2 = s*sigma0*(s^2/12 - sigma0^2) + (terms of total order >= 5 in (s, sigma0)).
Positive controls: zeta = 0 gives sigma0 = sigma2 = 0; a wrong coefficient (1/11) is rejected.
"""
import sympy as sp

e, S, Z = sp.symbols("e S Z", positive=True)
ORDER = 6


def ser(x, n=ORDER):
    return sp.expand(sp.series(x, e, 0, n).removeO())


def slope(D, cosz, sinz, s):
    """side with midpoint (D,0), half length s/2, direction (-sin, cos)."""
    h = s / 2
    dr2 = 4 * D * h * sinz                       # |v0|^2-|v1|^2
    r0 = sp.sqrt(D**2 + 2 * D * h * sinz + h**2)
    r1 = sp.sqrt(D**2 - 2 * D * h * sinz + h**2)
    ang = sp.atan(h * cosz / (D - h * sinz)) + sp.atan(h * cosz / (D + h * sinz))
    return dr2 / (r0 + r1), ang


s, z = e * S, e * Z
c, d = ser(sp.cos(z), 8), ser(sp.sin(z), 8)
n0, a0 = slope(1, c, d, s)
sig0 = ser(ser(n0 / e, 7) / ser(a0 / e, 7))
X, Y = 1 - s * c, s * d                          # midpoint of the inner side
D1 = ser(sp.sqrt(X**2 + Y**2), 8)
c1, d1 = ser((c * X - d * Y) / D1, 8), ser((d * X + c * Y) / D1, 8)
n2, a2 = slope(D1, c1, d1, s)
sig2 = ser(ser(n2 / e, 7) / ser(a2 / e, 7))
diff = sp.expand(sig0 - sig2)
low = [sp.simplify(diff.coeff(e, k)) for k in range(4)]
lead = sp.factor(diff.coeff(e, 4))
want = sp.expand(S * Z * (S**2 / 12 - Z**2))
bad = sp.expand(S * Z * (S**2 / 11 - Z**2))
print("orders 0..3:", low)
print("order 4    :", lead)
assert low == [0, 0, 0, 0] and sp.simplify(sp.expand(lead) - want) == 0
assert sp.simplify(sig0.subs(Z, 0)) == 0 and sp.simplify(sig2.subs(Z, 0)) == 0
assert sp.simplify(sp.expand(lead) - bad) != 0
assert sp.simplify(sig0.coeff(e, 1) - Z) == 0     # sigma0 = zeta + ... , so Z may be read as sigma0
print("PASS")
