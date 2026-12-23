"""The Fermat spiral {v(s) = s exp(i s^2) : s real} inscribes a rectangle of every shape except the square.

Side ratio lam = short/long in [0, 1); lam = 1 is the square, which is impossible (Lean: fermat_spiral_no_square).
 * 0.83 <= lam < 1: the rectangles get larger and larger as lam -> 1.  Existence follows from two sign conditions on a strip
   (see strip()); they are proved by hand in the paper for M >= 3 and CERTIFIED here for 1.1 <= M <= 3.
 * 0 < lam <= 0.83: CERTIFIED here.  Unknowns (s, r, al, be): vertices v(s), v(s + lam al), v(r), v(r + lam be), equations
       (v(s + lam al) - v(s))/lam = i sg L = (v(r + lam be) - v(r))/lam,     L = v(r) - v(s),
   which are smooth down to lam = 0 (a double normal of the spiral).  For a partition of [0, 0.83] into intervals Lam the
   Krawczyk test in interval arithmetic (mpmath.iv) proves: for EVERY lam in Lam there is a solution in an explicit box.
Controls: every centre is checked directly (four points of the spiral, equal diagonals bisecting each other), and the same
certificate is attempted across the square, lam in [0.995, 1.005], where it must fail.

    python3 fermat_rectangles.py       -> data/fermat_rectangles.json
"""
import json, math, os, sys
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from mpmath import iv, mpf

iv.dps = 25
HERE = os.path.dirname(os.path.abspath(__file__))
SG = None


# ---- floating point
def V(s): return s * np.exp(1j * s * s)
def V1(s): return (1 + 2j * s * s) * np.exp(1j * s * s)
def V2(s): return (6j * s - 4 * s ** 3) * np.exp(1j * s * s)


def F(x, lam, sg):
    s, r, a, b = x; L = V(r) - V(s)
    g = lambda s, a: (V(s + lam * a) - V(s)) / lam if lam > 1e-6 else a * V1(s + lam * a / 2)
    return np.array([g(s, a) - 1j * sg * L, g(r, b) - 1j * sg * L])


def J(x, lam, sg):
    s, r, a, b = x
    ds = lambda s, a: (V1(s + lam * a) - V1(s)) / lam if lam > 1e-6 else a * V2(s)
    A = np.array([[ds(s, a) + 1j * sg * V1(s), -1j * sg * V1(r), V1(s + lam * a), 0],
                  [1j * sg * V1(s), ds(r, b) - 1j * sg * V1(r), 0, V1(r + lam * b)]])
    return np.vstack([A.real, A.imag])


def newton(x, lam, sg):
    for _ in range(60):
        f = F(x, lam, sg); st = np.linalg.solve(J(x, lam, sg), np.concatenate([f.real, f.imag]))
        x = x - np.clip(st, -.2, .2)
        if abs(st).max() < 1e-13: return x
    return None


# ---- intervals; complex numbers are pairs
def cmul(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def cexp(t): return iv.cos(t), iv.sin(t)
def iV(s): e = cexp(s * s); return s * e[0], s * e[1]
def iV1(s): return cmul((iv.mpf(1), 2 * s * s), cexp(s * s))
def iV2(s): return cmul((-4 * s ** 3, 6 * s), cexp(s * s))
def iV3(s): return cmul((-24 * s * s, 6 - 8 * s ** 4), cexp(s * s))
def hull(a, b): return iv.mpf([min(mpf(a.a), mpf(b.a)), max(mpf(a.b), mpf(b.b))])
def rot(z, sg): return -sg * z[1], sg * z[0]                     # multiplication by i sg


sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
add = lambda p, q: (p[0] + q[0], p[1] + q[1])
neg = lambda p: (-p[0], -p[1])
O = (iv.mpf(0), iv.mpf(0))


def parts(X, La, sg, small):
    """Interval enclosures over X x La: F, dF/dlam, dF/dx.  Taylor forms near lam = 0, difference quotients otherwise."""
    def g(s, a):
        if small:
            v1, v2, v3 = iV1(s), iV2(s), iV3(hull(s, s + La * a))
            G = tuple(a * p + La * a * a / 2 * q + La * La * a ** 3 / 6 * t for p, q, t in zip(v1, v2, v3))
            return G, tuple(a * a * (q / 2 + La * a / 3 * t) for q, t in zip(v2, v3)), tuple(a * p + La * a * a / 2 * t for p, t in zip(v2, v3))
        G = tuple(t / La for t in sub(iV(s + La * a), iV(s))); w = iV1(s + La * a)
        return G, tuple((a * p - t) / La for p, t in zip(w, G)), tuple(t / La for t in sub(w, iV1(s)))
    s, r, a, b = X
    G1, l1, d1 = g(s, a); G2, l2, d2 = g(r, b)
    L, vs, vr = rot(sub(iV(r), iV(s)), sg), rot(iV1(s), sg), rot(iV1(r), sg)
    f = [sub(G1, L), sub(G2, L)]
    M = [[add(d1, vs), neg(vr), iV1(s + La * a), O], [vs, sub(d2, vr), O, iV1(r + La * b)]]
    pick = lambda z: [z[0][0], z[1][0], z[0][1], z[1][1]]
    return pick(f), pick([l1, l2]), [[M[i][j][k] for j in range(4)] for k in (0, 1) for i in (0, 1)]


def krawczyk(c, d, lam0, lam1, sg, rad):
    """Solutions are sought in the form x = c + d tau + y, tau = lam - (lam0 + lam1)/2, |y_i| <= rad_i.  Returns (True if for every
    lam in [lam0, lam1] there is one, radii of the Krawczyk image)."""
    small = lam1 <= 0.12
    La = iv.mpf([lam0, lam1]); Lm = (iv.mpf(lam0) + iv.mpf(lam1)) / 2; tau = La - Lm
    C, D = [iv.mpf(float(t)) for t in c], [iv.mpf(float(t)) for t in d]
    X0 = [p + q * tau for p, q in zip(C, D)]
    f0 = parts(C, Lm, sg, small)[0]
    _, fl, J0 = parts(X0, La, sg, small)
    fv = [f0[m] + tau * (fl[m] + sum(J0[m][j] * D[j] for j in range(4))) for m in range(4)]      # mean value form in tau
    B = [iv.mpf([-float(q), float(q)]) for q in rad]
    Jm = parts([p + q for p, q in zip(X0, B)], La, sg, small)[2]
    Y = np.linalg.inv(np.array([[float(mpf(e.mid)) for e in row] for row in Jm]))
    out = []
    for i in range(4):
        k = -sum(iv.mpf(float(Y[i, m])) * fv[m] for m in range(4))
        for j in range(4):
            k += ((1 if i == j else 0) - sum(iv.mpf(float(Y[i, m])) * Jm[m][j] for m in range(4))) * B[j]
        out.append(max(-mpf(k.a), mpf(k.b)))
    return all(k < q for k, q in zip(out, rad)), np.array([float(k) for k in out])


def certify(lam0, lam1, sg, x, w=0.01, wmin=1e-6):
    """Cover [lam0, lam1]; returns the list of (interval, centre) or raises."""
    out, lo = [], lam0
    while lo < lam1:
        hi = min(lam1, lo + w); mid = (lo + hi) / 2
        c, e = newton(x, mid, sg), None
        if c is not None: e = newton(c, mid + 1e-5, sg)
        good = False
        if e is not None:
            d = (e - c) / 1e-5; rad = 0.05 * np.abs(d) * (hi - lo) + 1e-9
            for _ in range(8):                                   # inflation of the box
                if rad.max() > .1 or np.abs(d).max() * (hi - lo) > .2: break
                good, k = krawczyk(c, d, lo, hi, sg, rad)
                if good: break
                rad = 1.25 * k + 1e-9
        if good: out.append((lo, hi, c.tolist())); x, lo, w = c, hi, min(w * 1.4, .02)
        else:
            w /= 2
            if w < wmin: raise ArithmeticError("no certificate near lambda = %g" % lo)
    return out


def strip(PLO=.65, PHI=.85, M0=1.1, M1=3.0, lam_end=0.83):
    """Rectangles with |m|^2 = M, |z||m| = P, |theta - pi/2| = eps (paper, proof of the spectrum theorem): beta = beta(M, P) is the zero
    of h = D sin A - 2 P cos(beta) cos A, A = 4 P sin(beta), D = M - P^2/M, tan(eps) = sin(2 beta)/(M^2/P^2 + cos(2 beta)), and the
    rectangles are the zeros of G = D sin q + 2 P sin(beta - eps) cos q, q = 4 P cos(beta - eps).  Certified here:
    G(PLO, M) > 0 > G(PHI, M) for all M in [M0, M1], and tan(eps) > (1 - lam_end^2)/(2 lam_end) for M = M0, PLO <= P <= PHI."""
    import scipy.optimize as so
    ivl = lambda a, b=None: iv.mpf([a, a if b is None else b])

    def beta(M, P):
        m, p = float(mpf(M.mid)), float(mpf(P.mid)); d = m - p * p / m
        b = so.brentq(lambda t: d * math.sin(4 * p * math.sin(t)) - 2 * p * math.cos(t) * math.cos(4 * p * math.sin(t)), 0, math.asin(math.pi / 8 / p), xtol=1e-14)
        h = lambda t: (M - P * P / M) * iv.sin(4 * P * iv.sin(t)) - 2 * P * iv.cos(t) * iv.cos(4 * P * iv.sin(t))
        for pad in (.004, .01, .02, .04):
            if mpf(h(ivl(b - pad)).b) < 0 < mpf(h(ivl(b + pad)).a) and mpf((4 * P * iv.sin(ivl(b + pad))).b) < mpf((iv.pi / 2).a): return ivl(b - pad, b + pad)
        raise ArithmeticError("beta")

    def tan_eps(M, P, b): return iv.sin(2 * b) / (M * M / (P * P) + iv.cos(2 * b))
    n, k = 0, round((M1 - M0) / .01)
    for j in range(k):
        M = ivl(M0 + (M1 - M0) * j / k, M0 + (M1 - M0) * (j + 1) / k)
        for p, sign in ((PLO, 1), (PHI, -1)):
            P = ivl(p); b = beta(M, P); e = atan01(tan_eps(M, P, b)); q = 4 * P * iv.cos(b - e)
            G = (M - P * P / M) * iv.sin(q) + 2 * P * iv.sin(b - e) * iv.cos(q); n += 1
            if not (mpf(G.a) > 0 if sign > 0 else mpf(G.b) < 0): raise ArithmeticError("strip at M = %s, P = %s" % (M, p))
    low = 9
    for j in range(200):
        P = ivl(PLO + (PHI - PLO) * j / 200, PLO + (PHI - PLO) * (j + 1) / 200); M = ivl(M0)
        low = min(low, mpf(tan_eps(M, P, beta(M, P)).a))
    if not low > (1 - lam_end ** 2) / (2 * lam_end) + 1e-9: raise ArithmeticError("the two parts do not overlap")
    return n, float(low)


def atan01(t):
    """arctan is increasing with derivative in [0, 1]."""
    lo, hi = float(mpf(t.a)), float(mpf(t.b)); return iv.mpf([math.atan(lo) - 1e-13, math.atan(hi) + 1e-13])


def piece(a): return certify(*a)


if __name__ == "__main__":
    sg = None
    x = np.array([-1.4716, 0.37, 0, 0]); lam = math.tan(math.radians(2.5)); x[2], x[3] = 0.0134 / lam, -0.0574 / lam
    for t in (1, -1):
        y = newton(x, lam, t)
        if y is not None and abs(y - x).max() < .1: sg, x = t, y
    cuts = np.array([0, .12, .2, .3, .4, .5, .6, .7, .77, .83])
    grid = np.linspace(lam, 0, 40); y0 = x
    for l in grid: y0 = newton(y0, l, sg)
    start = {0.0: y0}; y = y0
    for l in np.linspace(0, .83, 1661)[1:]:
        y = newton(y, l, sg)
        for c in cuts:
            if abs(l - c) < 1e-9: start[float(c)] = y
    assert len(start) == len(cuts)
    with ProcessPoolExecutor(4) as ex:
        R = list(ex.map(piece, [(float(a), float(b), sg, start[float(a)]) for a, b in zip(cuts, cuts[1:])]))
    T = sum(R, [])
    ok = all(abs(p[1] - q[0]) == 0 for p, q in zip(T, T[1:])) and T[0][0] == 0 and T[-1][1] == .83
    print("certified: rectangles for every side ratio in (0, 0.83];", len(T), "intervals, narrowest %.1e" % min(b - a for a, b, _ in T))
    print("double normal at ratio 0: s, r =", np.round(y0[:2], 6))
    for a, b, c in T:
        l = (a + b) / 2; p = [V(c[0]), V(c[1]), V(c[1] + l * c[3]), V(c[0] + l * c[2])]
        assert abs(p[0] + p[2] - p[1] - p[3]) < 1e-9 and abs(abs(p[0] - p[2]) - abs(p[1] - p[3])) < 1e-9
        assert l == 0 or abs(abs(p[3] - p[0]) / abs(p[1] - p[0]) - l) < 1e-9
    n, low = strip(); print("certified: strip conditions on", n, "boxes; overlap with tan(eps) >= %.4f" % low)
    for l in np.linspace(.83, .993, 1000): y = newton(y, l, sg)
    try: certify(.995, 1.005, sg, newton(y, .995, sg)); control = "FAILED: passed through the square"
    except (ArithmeticError, np.linalg.LinAlgError) as e: control = "stops as it must: %s" % e
    print("control:", control)
    tab = []
    for l in (.5, .8, .9, .95, .98, .99):
        z = start[.5]
        for t in np.linspace(.5, l, 800): z = newton(z, t, sg)
        p = [z[0], z[0] + l * z[2], z[1], z[1] + l * z[3]]; th = 2 * math.atan(l); e = math.pi / 2 - th; m = abs(V(p[1]) - V(p[2])) ** 2 / 4
        tab.append(dict(ratio=l, eps=e, half_diagonal2=m, eps_M3=e * m ** 3)); print("  ratio %.2f: |theta - pi/2| = %.5f, M = %.4f, M^3 |theta - pi/2| = %.4f" % (l, e, m, e * m ** 3))
    json.dump(dict(intervals=[(a, b) for a, b, _ in T], centres=[c for _, _, c in T], sign=sg, control=control, table=tab), open(os.path.join(HERE, "data", "fermat_rectangles.json"), "w"))
    ok &= control.startswith("stops"); print("PASS" if ok else "FAIL"); sys.exit(not ok)
