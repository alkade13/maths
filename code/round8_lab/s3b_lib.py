"""s3b_lib: thin rings that are NOT round, gaps that change steadily, no square of any size - for ALL numbers of turns at once.

OBJECT.  Gamma = curve with support function H(th) = 1 - (e/15) cos 4 th (radius of curvature rho = 1 + e cos 4 th, 0 <= e < 1; th = angle of
the outer normal), a convex analytic curve with fourfold symmetry, a circle only for e = 0.  Arm with N turns:
      P(x) = (H(th) - tau(x) + i H'(th)) e^{i th},   th = 2 pi x,   tau(x) = p x + q p^2 x^2 / 2,   0 <= x <= N   (tau = depth below Gamma).
Neighbouring gaps differ by q p^2.  With t(v) = depth, y(v) = th(v)/2 pi (multivalued), f(t) = (sqrt(1 + 2 q t) - 1)/q the arm is
      { F = p (y + n), n integer },   F = f(t),  f(0) = 0, f'(0) = 1, f''(0) = -q ;    put  Phi = F - p y ,  W = tau(N), lam0 = W^2/p (about p N^2).
THEOREM CHECKED HERE for given (e, q, W0, L0): if 1 + q p N > 0 (tau increases on [0, N]), W <= W0, W^2 <= L0 p and N >= 1, the arm contains no
square of any size.  N is not bounded.

PROOF, steps with the names used in class Uniform (all inequalities are verified with Arb balls, 128 bits, over closed boxes)
 loc   v_k = m + i^k d.  |v0|^2 - |v2|^2 = 4 m.d, |v1|^2 - |v3|^2 = 4 m.(id), |m|^2 + |d|^2 = mean |v|^2, and all |v_k|^2 are in the range of
       |P|^2: so min(|m|,|d|) <= x0.  Let c = the longer one of m, d (centre), delta = length of the shorter one.  The four points c +- delta e1,
       c +- delta e2 (e1, e2 orthonormal; for |m| < |d| turn v_k back by i^{-k}, Gamma is fourfold symmetric) are at depths in [0, W].
       grad t = n (inner normal), which turns by <= |dv|/rm: so 2 delta |e_i.n(c)| <= W + delta^2/rm, i = 1, 2.  Hence delta <= eta W/sqrt2 and
       the components of delta e1 along T(c), n(c) are <= eta W/2.
 int   alternating sums: A := phi1(d)+phi1(-d)-phi2(d)-phi2(-d) = p S, phi_i(r) = Phi(c + r e_i); S integer for small squares (|d| < |m|),
       S in 1/2 + Z for centred ones (y(iv) = y(v) + 1/4).   |A| <= |mu| eta^2 W^2/4 + O(p delta^2 + delta^4),  mu = f'' + f'/(rho-t) ~ kappa - q.
       If this is < p/2, only S = 0 is left, and the square is small.
 ab    S = 0, a = n2-n0, b = n3-n1, |a| != |b|: then |a^2-b^2| >= 2 max(|a|,|b|).  A = 0 gives cos 2w = O(p), w = angle of e1; then
       p^2(a^2-b^2) = 4 delta^2 V with V = O(p), p^2(a^2+b^2) = 4 delta^2 U, U ~ 1, so |V|/p >= sqrt(U)/(eta W).  Excluded for small W if mu != 0.
       U > 0 also excludes a = b = 0.
 two   S = 0, |a| = |b| = j >= 1: after renumbering v0, v1 are on one level and v3, v2 on another one; side direction u (angle al to T), w = iu:
       (1) d_u Phi + ... = 0 gives sin al / p, (2) d_u d_w Phi + ... = 0.  Divided by p, with lam = 2 delta^2/p <= eta^2 L0, r = rho - t, Y = y'/r:
       0 = Y[cos^2 al f''/f' + sin^2 al / r] + p s cos al y_TT - (lam/2 sqrt2) cos al (f''/f' + 1/r)[c3(e1)+c3(e2) + O(delta^2)]
           + (lam/2)[c4(e1) - c4(e2) + O(delta^2)],      c_k(e) = k-th Taylor coefficient of r -> Phi(c + r e).
       Leading order: q y_s + (lam/24) d(kappa^2)/ds = 0.  So no square if lam0 < 24 |q| min y_s/|(kappa^2)_s|.
The remainders c_k(point, direction) are bounded over all directions and all points of the tube by Taylor arithmetic with ball coefficients."""
import math, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "round7_lab"))
from flint import arb, arb_series, ctx, fmpq
from exp23_controls import A, PI, Q, box, controls, finish, krawczyk, newton, certify, ellipse

ctx.prec = 128
KMAX = 6
Z = arb(0)


def ser(c): return arb_series(c)


def coef(s, n=KMAX):
    c = s.coeffs(); return c + [Z] * (n + 1 - len(c))


def hull(xs):
    r = None
    for x in xs: r = x if r is None else r.union(x)
    return r


def fin(x):
    """x itself; a ball that is not finite must never disappear in a maximum (all other tests refuse on NaN)"""
    if not x.is_finite(): raise ArithmeticError("not finite")
    return x


def sq(x): return x * x                       # x ** 2 is NaN in python-flint for balls that contain 0


def amax(x): return arb(abs(fin(x)).upper())


class Gamma:
    def __init__(s, e): s.e = Q(e); s.ea = arb(s.e)
    def H(s, th): return 1 - s.ea / 15 * (4 * th).cos()
    def H1(s, th): return 4 * s.ea / 15 * (4 * th).sin()
    def rho(s, th): return 1 + s.ea * (4 * th).cos()
    def rho1(s, th): return -4 * s.ea * (4 * th).sin()


class Leaves:
    """f and its derivatives; q = 0 is allowed (f = t)"""
    def __init__(s, q): s.q = Q(q); s.qa = arb(s.q)
    def f(s, t): return t if s.q == 0 else ((1 + 2 * s.qa * t).sqrt() - 1) / s.qa
    def f1(s, t): return arb(1) if s.q == 0 else 1 / (1 + 2 * s.qa * t).sqrt()
    def taylor(s, t, K):
        """f^(k)(t)/k!, k = 0..K (k = 0 not used)"""
        if s.q == 0: return [t, arb(1)] + [Z] * (K - 1)
        u = 1 / (1 + 2 * s.qa * t); c = u.sqrt(); out = [Z, c]             # f' = u^(1/2), f^(k+1) = -(2k-1) q u f^(k)
        for k in range(1, K): out.append(out[-1] * (-(2 * k - 1)) * s.qa * u / (k + 1))
        return out
    def ratio(s, t): return -s.qa / (1 + 2 * s.qa * t)            # f''/f'


def jets(G, L, th, t, w, p, K=KMAX):
    """Taylor coefficients c_0..c_K of r -> Phi(c + r e), c = point (th, t), e = direction with angle w to T; c_0 without the constant.
    ODE: psi' = cos(w - psi)/(rho(th+psi) - t), t' = sin(w - psi).  1/(rho - t) and f are expanded about their constant terms by their
    exact Taylor coefficients (much smaller balls than power series division and square root)."""
    cap = ctx.cap; ctx.cap = K + 1
    psi, h = ser([Z]), ser([Z]); r0 = G.rho(th) - t; inv = [1 / r0]
    for k in range(K): inv.append(inv[-1] / r0)
    for _ in range(K + 1):
        s, c = (w - psi).sin_cos(); d = coef(h - (G.rho(th + psi) - r0 - t), K); d[0] = Z; d = ser(d)    # rho - t = r0 - d exactly, d(0) = 0
        g = ser([inv[K]])
        for k in range(K - 1, -1, -1): g = g * d + inv[k]
        psi, h = (c * g).integral(), s.integral()
    a = L.taylor(t, K); g = ser([a[K]])
    for k in range(K - 1, 0, -1): g = g * h + a[k]
    r = g * h - p * psi / (2 * PI()); ctx.cap = cap
    return coef(r, K)


class Uniform:
    def __init__(s, e, q, W0, L0, nth=96, nw=24, nlam=4, nt=1, np=1, verbose=True):
        s.e, s.q, s.W0, s.L0 = Q(e), Q(q), Q(W0), Q(L0); s.G, s.L = Gamma(e), Leaves(q); s.nth, s.nw, s.nlam, s.nt, s.np, s.v = nth, nw, nlam, nt, np, verbose
        s.msg = {}

    def fail(s, k, x): s.msg[k] = x; return False

    def run(s):
        try: ok = s.loc() and s.rem() and s.integer() and s.ab() and s.two()
        except ArithmeticError as x: ok = s.fail("number", str(x))
        if s.v:
            print("  e = %s q = %s W0 = %s L0 = %s: %s  %s" % (s.e, s.q, s.W0, s.L0, "NO SQUARE for all N >= 1, W <= W0, W^2 <= L0 p" if ok else "REFUSED",
                  {k: (round(float(x), 5) if isinstance(x, arb) else x) for k, x in s.msg.items()}), flush=True)
        return ok

    # ----- localisation
    def loc(s):
        e, W = arb(s.e), arb(s.W0); G = s.G
        if not bool(abs(s.L.qa) * W < arb("0.05")): return s.fail("loc", "W too large")
        n = 400; hs = [(G.H(t), G.H1(t)) for t in (box(PI() * k / (2 * n), PI() * (k + 1) / (2 * n)) for k in range(n))]
        r2 = max(fin(h * h + g * g).upper() for h, g in hs); r1 = min(fin(sq(h - W) + g * g).lower() for h, g in hs)      # |v|^2 for 0 <= t <= W
        De = arb(r2) - arb(r1); c = De / (2 * arb(2).sqrt()); r1 = arb(r1)                                                # |m||d| <= c
        if not bool(4 * c * c < r1 * r1): return s.fail("loc", "ring too thick")
        x0 = (r1 / 2 - (r1 * r1 / 4 - c * c).sqrt()).sqrt()
        rm = 1 - e - W - 2 * x0                                                                                         # curvature radius on all balls
        if not bool(rm > 0) or not bool(arb(2).sqrt() > x0 / rm): return s.fail("loc", "tube")
        C1 = 1 / (arb(2).sqrt() - x0 / rm); s.eta = arb((1 + C1 * C1 * W / rm).upper()); s.dmax = arb((s.eta * W / arb(2).sqrt()).upper())
        if not bool(s.dmax * s.dmax / (2 * rm) < W / 10) or not bool(s.dmax < W * 9 / 10): return s.fail("loc", "depth of the centre")
        s.TC = box(-W / 10, W * 11 / 10); s.TB = box(-W, 2 * W)                                                         # depth of the centre, of the ball
        s.p0 = arb(s.L.f(W).upper()); s.pb = box(0, s.p0); s.lmax = s.eta * s.eta * arb(s.L0); s.dd = box(0, s.dmax * s.dmax)
        s.th = [box(PI() * k / (2 * s.nth), PI() * (k + 1) / (2 * s.nth)) for k in range(s.nth)]
        s.msg["x0"] = x0; s.msg["eta"] = s.eta; return True

    # ----- remainder bounds: hull of c_3 .. c_6 over all points (th, t in TB), all directions, all p in [0, p0]
    def rem(s):
        n = s.nw; om = [box(PI() * k / n, PI() * (k + 1) / n) for k in range(n)]                                            # c_k(-e) = (-1)^k c_k(e)
        R = [None] * (KMAX + 1); m = max(24, s.nth // 4); W = arb(s.W0); TB = [box(W * (3 * i - s.nt) / s.nt, W * (3 * i + 3 - s.nt) / s.nt) for i in range(s.nt)]
        for k in range(m):
            th = box(PI() * k / (2 * m), PI() * (k + 1) / (2 * m))
            for w in om:
                for t in TB:
                    c = jets(s.G, s.L, th, t, w, s.pb)
                    for i in range(3, KMAX + 1): R[i] = c[i] if R[i] is None else R[i].union(c[i])
        if not all(x.is_finite() for x in R[3:]): return s.fail("rem", "infinite")
        s.R = [None] * 3 + [box(-amax(x), amax(x)) for x in R[3:]]; s.msg["R3..R6"] = [round(float(amax(x)), 2) for x in s.R[3:]]
        return True

    def local(s, th, t):
        """r, mu, Y, y_TT, f', f''/f'"""
        r = s.G.rho(th) - t; f1, g = s.L.f1(t), s.L.ratio(t); Y = 1 / (2 * PI() * r)
        return r, f1 * (g + 1 / r), Y, -s.G.rho1(th) / (2 * PI() * r ** 3), f1, g

    # ----- alternating sums
    def integer(s):
        L0, e2 = arb(s.L0), s.eta * s.eta; W = arb(s.W0); m = Z; s.mumin = None
        for th in s.th:
            r, mu, Y, yT, f1, g = s.local(th, s.TC)
            if mu.contains(0): return s.fail("mu", "kappa - q has a zero")
            s.mumin = abs(mu).lower() if s.mumin is None else min(s.mumin, abs(mu).lower())
            m = arb(max(m, fin(amax(mu) * L0 * e2 / 4 + sq(s.dmax) * (amax(yT) + 2 * Y / r) + 4 * amax(s.R[4]) * L0 * e2 * e2 * W * W / 4).upper()))
        s.msg["|S|<="] = m; return True if bool(m < arb("0.5")) else s.fail("int", "alternating sum can be 1/2")

    # ----- |a| != |b|
    def ab(s):
        lam = box(0, s.lmax); p = s.pb; worst = Z; W = arb(s.W0)
        for th in s.th[:: 1]:
            r, mu, Y, yT, f1, g = s.local(th, s.TC)
            c2 = (-(box(-amax(yT), amax(yT)) + 2 * Y / r * box(-1, 1)) + lam * (s.R[4] - s.R[4])) / mu                         # cos 2w / p
            one = box(-1, 1); c1 = (f1 + p * Y) * one
            V = -(f1 * f1 - p * p * Y * Y) * c2 - 2 * f1 * Y * one + lam / 2 * (4 * c1 * s.R[3] + s.dd * 2 * s.R[3] * s.R[3])
            U = f1 * f1 + p * p * Y * Y + s.dd * (4 * c1 * s.R[3]) + s.dd * s.dd * 2 * s.R[3] * s.R[3]
            if not bool(U > 0): return s.fail("ab", "U")
            x = amax(V) * W * s.eta / U.lower().sqrt(); worst = arb(max(worst, fin(x).upper()))
        s.msg["ab<1"] = worst; return True if bool(worst < 1) else s.fail("ab", "W0 too large")

    # ----- two levels
    def two(s, depth=14):
        """equation (2) on all boxes (th, depth of the centre, lam); boxes that may contain a zero are cut in th and depth in turn.
        [0, p0] is cut into np slices; for p <= p2 we have W <= W2 = min(W0, sqrt(L0 p2)), delta <= eta W2/sqrt2"""
        s.sign, s.nbox, s.marg = set(), 0, None
        for i in range(s.np):
            p2 = arb((s.p0 * (i + 1) / s.np).upper()); W2 = arb(min(arb(s.W0), fin((arb(s.L0) * p2).sqrt()).upper()).upper())
            if not s.two_slice(box(s.p0 * i / s.np, p2), W2, depth): return False
        if len(s.sign) != 1: return s.fail("two", "both signs")
        s.msg["min|E|/Y"] = arb(s.marg); s.msg["boxes"] = s.nbox; return True

    def two_slice(s, p, W2, depth):
        dd, r2 = box(0, (s.eta * W2) ** 2 / 2), arb(2).sqrt(); marg = s.marg; q4 = PI() / 4
        t0, t1 = arb((-W2 / 10).lower()), arb((W2 * 11 / 10).upper()); cut = lambda b: (lambda lo, hi: (box(lo, ((lo + hi) / 2).mid()), box(((lo + hi) / 2).mid(), hi)))(arb(b.lower()), arb(b.upper()))
        st = [(th, box(t0, t1), list(range(s.nlam)), 0) for th in s.th]
        while st:
            th, t, ks, dep = st.pop(); s.nbox += 1; r, mu, Y, yT, f1, g = s.local(th, t)
            a = arb(((p * Y + r2 * dd * amax(s.R[3])) / f1).upper())
            if not bool(a < arb("0.3")): return s.fail("two", "slope")
            al = box(-a.asin(), a.asin()); c, s2 = al.cos(), sq(al.sin())
            j1, j2 = jets(s.G, s.L, th, t, al + q4, p), jets(s.G, s.L, th, t, al - q4, p)
            B3, B4 = j1[3] + j2[3] + dd * 2 * s.R[5], j1[4] - j2[4] + dd * 2 * s.R[6]; bad = []
            for k in ks:
                lam = box(s.lmax * k / s.nlam, s.lmax * (k + 1) / s.nlam); sh = (Y * c - B3 * lam / (2 * r2)) / f1
                E = Y * (c * c * g + s2 / r) + p * sh * c * yT - lam / (2 * r2) * c * (g + 1 / r) * B3 + lam / 2 * B4
                if E.contains(0): bad.append(k); continue
                s.sign.add(1 if bool(E > 0) else -1); y = fin(abs(E / Y)).lower(); marg = y if marg is None else min(marg, y)
            if bad:
                if dep >= depth: return s.fail("two", "equation (2) may have a zero: th = %.4f depth = %.5f lam = %.4f" % (float(th.mid()), float(t.mid()), float(s.lmax) * (bad[0] + .5) / s.nlam))
                st += [(x, t, bad, dep + 1) for x in cut(th)] if dep % 2 == 0 else [(th, x, bad, dep + 1) for x in cut(t)]
        s.marg = marg; return True


def law(e, q, n=4000):
    """leading order prediction (floating point) of the largest lam0: (two-level, centred)"""
    e, q = float(Q(e)), float(Q(q)); a = b = 1e9
    for k in range(n):
        x = 2 * math.pi * k / n; r = 1 + e * math.cos(x); k2 = 8 * e * math.sin(x) / r ** 4; ys = 1 / (2 * math.pi * r)
        if q * k2 < 0: a = min(a, 24 * abs(q) * ys / abs(k2))
        b = min(b, 2 / abs(1 / r - q)) if abs(1 / r - q) > 1e-12 else b
    return a, b
