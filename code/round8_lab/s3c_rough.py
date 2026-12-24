"""s3c_rough: dense homothetic spirals whose limit shape is rough (Hoelder exponent beta <= 1/2, and controls).

SHAPE   r = g(theta) = exp(H(u)), u = theta/2pi (turns),  H(u) = sum_{k>=1} a_k prof(n_k u + phi_k),  a_k = amp * b^{-beta k}
        prof = cos(2 pi x) (Weierstrass) or a continuous piecewise linear function of period 1 (Takagi, asymmetric sawtooth,
        narrow notches in a plateau: the maximum of the full series is attained on a Cantor set, no strict maximum there).
        n_k = 4 b^k: fourfold symmetric; n_k = 3 b^k and an extra term cos(2 pi u): not symmetric.
SPIRAL  P(t) = exp(H(t) - p t) e^{2 pi i t}, 0 <= t <= N: homothetic turns with ratio e^{-p}.

A. mode squares: partial sums of K terms, p small against the finest amplitude and the finest wavelength.  Floating point search for
   squares of all sizes, then Newton and Krawczyk's test in Arb (160 bits).  A printed square is certified for the spiral with K terms.
B. mode limit: certificate for the FULL series (K = infinity), for all partial sums K >= K0 and for EVERY pitch 0 < p <= p*,
   on every arm of the spiral that is long enough to contain the four turns (their number depends on p).
   Criterion (three steps; Poincare-Miranda).  Small squares v_j = exp(rho + i phi)(1 + i^j w), w = x + i y, have the angles
       s_0 = phi+y, s_1 = phi+x, s_2 = phi-y, s_3 = phi-x  up to E = |w|^2/(1-|w|),  and |log|v_j| - rho| <= |w|/(1-|w|).
   s_1, s_2, s_3 and c = rho are free coordinates and s_0 = s_1 + s_3 - s_2.  Let [u_j, v_j], j = 1, 2, 3, be intervals without a
   common point, S = {s_1 - s_2 + s_3}, D = min_j |H(v_j) - H(u_j)|.  If
       D - osc_S H > 4 eta,                                                                                              (*)
   then for suitable levels the four equations log|v_j| - H(arg v_j) = c_j + (any continuous error of size < eta - |w|/(1-|w|))
   have opposite signs on opposite faces of a box, so they have a solution, with w != 0: a square.  Only six point values of H
   and an upper bound for the oscillation on ONE interval are needed.  High terms are bounded by their amplitudes, so the
   certificate holds for the infinite series.  Error budget M = eta - |w|/(1-|w|) = p/2 + p*window + tail_K.
   For small beta (*) is too weak; `corner_certify` uses it only where s_1, s_2, s_3 are all near the low (high) ends ("climbers").
C. mode refute: the same test on many random shapes (random phases, exponents, bases, piecewise linear profiles).
D. mode controls: ellipse, 42-gon, circle (round 7), Fermat's and Archimedes' double spirals in the search of A, refusals.
"none found" is never a proof of absence.  usage: python3 s3c_rough.py controls | squares | limit i j | refute seed
The 28 shapes of `limit` in pieces: 0 14 (40 s), 14 16 (17 s), 16 17 and 17 18 (77 s together), 18 20 (30 s), 20 28 (30 s)."""
import heapq, os, sys, time
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "round7_lab"))
from flint import arb, fmpq, fmpz, ctx
from exp23_controls import certify, controls, finish, krawczyk, newton
from scipy.ndimage import maximum_filter1d, minimum_filter1d
ctx.prec = 160
PI = arb.pi
NAN = arb("nan")


def fq(x): return fmpq(x.numerator, x.denominator) if isinstance(x, Fr) else fmpq(x)
def ball(lo, hi): return arb((lo + hi) / 2) + arb(0, 1) * arb((hi - lo) / 2)
def frac(x): return x - fmpq(fmpz(x.p // x.q))
def ff(x): return int(x.p) / int(x.q) if isinstance(x, fmpq) else float(x)


class Cos:
    name = "cos"; lo, hi = -1, 1
    def at(s, x): return (2 * PI() * arb(x)).cos()
    def range(s, a, b): return ball(fmpq(-1), fmpq(1)) if b - a >= 1 else (2 * PI() * ball(a, b)).cos().intersection(ball(fmpq(-1), fmpq(1)))
    def both(s, x):                                                # value and derivative at an Arb ball
        sn, c = (2 * PI() * x).sin_cos(); return c, -2 * PI() * sn
    def np(s, x): return np.cos(2 * np.pi * x)
    def diff(s, x0, d): return -2 * np.sin(np.pi * (2 * ff(x0) + d)) * np.sin(np.pi * d)      # prof(x0 + d) - prof(x0), small relative error
    def dnp(s, x): return -2 * np.pi * np.sin(2 * np.pi * x)


class PL:
    """continuous, piecewise linear, period 1, knots (x_i, y_i) rational with x_0 = 0, value y_0 at 1"""
    def __init__(s, kn, name):
        s.x = [fmpq(*x) for x, _ in kn] + [fmpq(1)]; s.y = [fmpq(*y) for _, y in kn]; s.y.append(s.y[0]); s.name = name
        assert s.x[0] == 0 and all(a < b for a, b in zip(s.x, s.x[1:])); s.lo, s.hi = min(s.y), max(s.y)
        s.sl = [(d - c) / (b - a) for a, b, c, d in zip(s.x, s.x[1:], s.y, s.y[1:])]
        s.fx, s.fy, s.fs = (np.array([ff(v) for v in w]) for w in (s.x, s.y, s.sl))
    def val(s, x):
        x = frac(x); i = max(j for j in range(len(s.sl)) if s.x[j] <= x); return s.y[i] + s.sl[i] * (x - s.x[i])
    def at(s, x): return arb(s.val(x))
    def range(s, a, b):
        if b - a >= 1: return ball(s.lo, s.hi)
        a0 = frac(a); b0 = a0 + (b - a); v = [s.val(a), s.val(b)] + [y for x, y in zip(s.x, s.y) if a0 <= x <= b0 or a0 <= x + 1 <= b0]
        return ball(min(v), max(v))
    def both(s, x):
        f = (x - x.floor().mid()) if x.is_finite() else x         # a ball that meets a knot is refused (NaN)
        for i in range(len(s.sl)):
            if f > arb(s.x[i]) and f < arb(s.x[i + 1]): return arb(s.y[i]) + arb(s.sl[i]) * (f - arb(s.x[i])), arb(s.sl[i])
        return NAN, NAN
    def np(s, x): return np.interp(x - np.floor(x), s.fx, s.fy)
    def diff(s, x0, d):                                            # prof(x0 + d) - prof(x0) for 0 <= x0 < 1, |d| < 1/2, small relative error
        v = s.val(x0); L = sorted([(x + m - x0, y - v) for m in (-1, 0, 1) for x, y in zip(s.x[:-1], s.y)] + [(fmpq(0), fmpq(0))])
        return np.interp(d, [ff(a) for a, _ in L], [ff(b) for _, b in L])
    def dnp(s, x): return s.fs[np.clip(np.searchsorted(s.fx, x - np.floor(x), side="right") - 1, 0, len(s.fs) - 1)]


def saw(q): return PL([((0,), (-1,)), ((q.numerator, q.denominator), (1,))], "saw %s" % q)
def notch(q):                                                      # plateau 1, one notch of width q with the bottom -1
    return PL([((0,), (-1,)), ((q.numerator, 2 * q.denominator), (1,)), ((2 * q.denominator - q.numerator, 2 * q.denominator), (1,))], "notch %s" % q)
def stair(q, depth=3):
    """notch with staircase walls (Cantor function of the given depth), so that slopes are concentrated on few short pieces"""
    pts = [(Fr(0), Fr(0)), (Fr(1), Fr(1))]
    for _ in range(depth): pts = [(x / 3, y / 2) for x, y in pts] + [((x + 2) / 3, (y + 1) / 2) for x, y in pts]
    L = [(x * q / 2, 2 * y - 1) for x, y in pts]; L += [(1 - x, y) for x, y in reversed(L) if x > 0]
    return PL([((x.numerator, x.denominator), (y.numerator, y.denominator)) for x, y in L], "stair %s" % q)


class Shape:
    def __init__(s, prof, beta, b, amp="0.2", phases=None, sym=4, extra=(), kmax=400):
        """phases: function k -> Fraction; extra: smooth terms (amplitude, frequency, phase)"""
        s.prof, s.beta, s.b, s.sym, s.extra = prof, Fr(beta), b, sym, extra; s.r = arb(b) ** (-arb(fq(s.beta))); s.A = arb(fq(Fr(amp)))
        ph = phases or (lambda k: Fr(0)); s.ph = [fq(ph(k)) for k in range(kmax + 1)]; s.kmax = kmax
        s.name = "%s beta=%s b=%d%s%s" % (prof.name, float(s.beta), b, "" if sym == 4 else " sym=%d" % sym, " +extra" if extra else "")
        s.ca = [s.A * s.r ** k for k in range(kmax + 2)]; s.ct = [s.ca[k + 1] / (1 - s.r) for k in range(kmax + 1)]; s.cf = [float(x) for x in s.ca]
    def a(s, k): return s.ca[k]
    def n(s, k): return s.sym * s.b ** k
    def tail(s, K): return s.ct[K]                                # sum of a_k over k > K (|prof| <= 1)
    # ---- infinite series, exact rational arguments
    def cell(s, lo, hi, cut=0.):
        """ball that contains H on [lo, hi] (turns); terms are resolved while their period is > (hi-lo)/4 and amplitude > cut"""
        t, k, w = arb(0), 1, hi - lo
        for a, n, f in s.extra: t += arb(a) * (2 * PI() * ball(n * lo + fq(Fr(f)), n * hi + fq(Fr(f)))).cos()
        while k <= s.kmax and w * s.n(k) < 4 and s.cf[k] > cut:
            n = s.n(k); f = frac(n * lo + s.ph[k]); t += s.ca[k] * s.prof.range(f, f + n * w); k += 1
        T = s.tail(k - 1); return t + ball(fmpq(-1), fmpq(1)) * T
    def grid(s, u0, h, n):
        """float values of H(u0 + i h) - H(u0), phases exact, no cancellation at tiny scales"""
        i = np.arange(n); H = np.zeros(n); k = 1; a = float(s.a(1)); tiny = None
        for A, m, f in s.extra: H += float(arb(A)) * Cos().diff(frac(m * u0 + fq(Fr(f))), i * float(m * ff(h)))
        while k <= s.kmax:
            m = s.n(k); d = frac(m * h); d = ff(d if d < fmpq(1, 2) else d - 1); x0 = frac(m * u0 + s.ph[k])
            if abs(d) * n < .5: H += s.cf[k] * s.prof.diff(x0, i * d)
            else: x0 = ff(x0); H += s.cf[k] * (s.prof.np(x0 + i * d) - s.prof.np(x0))
            if m * ff(h) * n > 1 and tiny is None: tiny = float(s.a(k)) * 1e-3
            if tiny and float(s.a(k)) < tiny: break
            k += 1
        return H
    # ---- partial sums
    def Hnp(s, u, K):
        u = np.asarray(u, float); v = np.zeros_like(u); d = np.zeros_like(u)
        for A, m, f in s.extra: x = 2 * np.pi * (m * u + float(Fr(f))); v += float(arb(A)) * np.cos(x); d -= 2 * np.pi * m * float(arb(A)) * np.sin(x)
        for k in range(1, K + 1): x = s.n(k) * u + ff(s.ph[k]); a = float(s.a(k)); v += a * s.prof.np(x); d += a * s.n(k) * s.prof.dnp(x)
        return v, d
    def arm(s, p, K):
        p = arb(p); co = [(s.a(k), s.n(k), arb(s.ph[k])) for k in range(1, K + 1)]
        def f(t):
            H, dH = -p * t, -p
            for A, m, g in s.extra:
                sn, c = (2 * PI() * (m * t + arb(fq(Fr(g))))).sin_cos(); H += arb(A) * c; dH -= 2 * PI() * m * arb(A) * sn
            for a, m, g in co: v, d = s.prof.both(m * t + g); H += a * v; dH += a * m * d
            r = H.exp(); sn, c = (2 * PI() * t).sin_cos(); dr = dH * r
            return r * c, r * sn, dr * c - 2 * PI() * r * sn, dr * sn + 2 * PI() * r * c
        return f


# ------------------------------------------------------------------ B: certificate for the full series
def osc_bound(S, lo, hi, D, room, cells=3000):
    """upper bound for the oscillation of the full series on [lo, hi]; stops early if it is < D - room (success) or >= D (failure)"""
    best = [None, None]; heap = [[], []]; cnt = [0]; ref = S.cell(lo, lo).mid()       # a constant; the floats below are differences
    def push(j, a, b):
        sg = 1 - 2 * j; m = (a + b) / 2; v = (sg * (S.cell(m, m, D * 1e-3) - ref)).lower(); best[j] = v if best[j] is None or v > best[j] else best[j]
        c = (sg * (S.cell(a, b) - ref)).upper(); cnt[0] += 1; heapq.heappush(heap[j], (-float(c), cnt[0], a, b, c))
    for j in (0, 1):
        for i in range(8): push(j, lo + (hi - lo) * i / 8, lo + (hi - lo) * (i + 1) / 8)
    for _ in range(cells // 2):
        ub = -heap[0][0][0] - heap[1][0][0]
        if float(best[0] + best[1]) >= D - room or ub < D - room: break
        j = 0 if -heap[0][0][0] - float(best[0]) > -heap[1][0][0] - float(best[1]) else 1
        *_, a, b, c = heapq.heappop(heap[j]); m = (a + b) / 2; push(j, a, m); push(j, m, b)
    t = [h[0][4] + arb("1e-14") * abs(h[0][4]) for h in heap]     # the heap is sorted by the rounded float value: relative error < 1e-15
    return (t[0] + t[1]).upper()


def limit_search(S, u0, h, n, tops=160, widths=(2, 4, 8, 16, 32, 64, 128)):
    """float: best (gain, W, i1, i2, i3) with gain = (D - osc)/D; the three steps have the same width W (grid units);
    the best candidates are evaluated again with a finer grid on S"""
    H = S.grid(u0, h, n); out = []
    for W in widths:
        if 8 * W > n: break
        inc = np.abs(H[W:] - H[:-W]); L = 3 * W + 1
        mx = maximum_filter1d(H, L, origin=-(L // 2))[:n - L + 1]; mn = minimum_filter1d(H, L, origin=-(L // 2))[:n - L + 1]; osc = mx - mn
        o = np.argsort(-inc); pick = []; used = np.zeros(n, bool)
        for i in o:
            if not used[i]: pick.append(i); used[max(0, i - max(1, W // 2)):i + max(1, W // 2) + 1] = True
            if len(pick) == tops: break
        P = np.array(pick); I, J = np.triu_indices(len(P)); cand = []
        for c in range(len(P)):
            z = P[I] + P[J] - P[c] - W; ok = (z >= 0) & (z < len(osc))
            ok &= np.maximum(np.maximum(P[I], P[J]), P[c]) - np.minimum(np.minimum(P[I], P[J]), P[c]) > W
            if not ok.any(): continue
            D = np.minimum(np.minimum(inc[P[I]], inc[P[J]]), inc[P[c]]) + 1e-300; g = np.where(ok, (D - osc[np.clip(z, 0, len(osc) - 1)]) / D, -9); q = int(np.argmax(g))
            cand.append((float(g[q]), W, int(P[I][q]), int(P[c]), int(P[J][q])))
        out += sorted(cand)[-4:]
    fine = []
    for g, W, i1, i2, i3 in sorted(out)[-12:]:
        G = S.grid(u0 + h * (i1 + i3 - i2 - W), h * 3 * W / 6000, 6001); D = min(inc_(H, i, W) for i in (i1, i2, i3)) + 1e-300; fine.append(((D - G.max() + G.min()) / D, W, i1, i2, i3))
    return sorted(fine, reverse=True)[:1]


def inc_(H, i, W): return abs(H[i + W] - H[i])


def limit_certify(S, u0, h, c, perturb=0):
    """Arb: error budget M of the module docstring (None if (*) is not proved)"""
    _, W, i1, i2, i3 = c; P = [(u0 + h * (i + perturb), u0 + h * (i + perturb + W)) for i in (i1, i2, i3)]
    if max(a for a, _ in P) <= min(b for _, b in P): return None  # common point: w = 0 is not excluded
    x = max(abs(P[0][1] - P[2][0]), abs(P[2][1] - P[0][0])) / 2; y = max(abs((P[0][1] + P[2][1]) / 2 - P[1][0]), abs(P[1][1] - (P[0][0] + P[2][0]) / 2))
    w = (2 * PI() * arb(x + y)).upper(); assert w < arb("0.2"); E = (w * w / (1 - w) / (2 * PI())).upper(); e = fmpq(int(float(E) * 1.01 * 2 ** 200) + 1, 2 ** 200)
    D = None
    for a, b in P:
        d = abs(S.cell(b - e, b + e) - S.cell(a - e, a + e)).lower(); D = d if D is None or d < D else D
    if not D > 0: return None
    lo, hi = P[0][0] + P[2][0] - P[1][1] - e, P[0][1] + P[2][1] - P[1][0] + e
    o = osc_bound(S, lo, hi, float(D), .03 * float(D) + 5 * float(w)); M = ((D - o) / 4 - w / (1 - w)).lower()
    if not M.is_finite(): raise ArithmeticError("NaN")
    return (M, float(D), float(o), float(w)) if M > 0 else None


# ---- the sharper criterion (three climbers with corner control)
def corner_search(S, u0, h, n, tops=90, widths=(64, 256), cand=40):
    """float: best (gain, W, i1, i2, i3) for corner_certify"""
    H = S.grid(u0, h, n); out = []
    for W in widths:
        if 8 * W > n: break
        d = H[W:] - H[:-W]; o = np.argsort(-np.abs(d)); pick = []; used = np.zeros(n, bool)
        for i in o:
            if not used[i]: pick.append(i); used[max(0, i - W // 16):i + W // 16 + 1] = True
            if len(pick) == tops: break
        P = np.array(pick); up_ = d[P] > 0; a = np.where(up_, P, P + W); b = np.where(up_, P + W, P); D = np.abs(d[P]); r = W // 4 + 1
        mn, mx = minimum_filter1d(H, r), maximum_filter1d(H, r); I, J = np.triu_indices(len(P)); L = []
        for c in range(len(P)):
            x, y = a[I] + a[J] - a[c], b[I] + b[J] - b[c]; ok = (np.minimum(x, y) >= W) & (np.maximum(x, y) < n - W)
            ok &= np.maximum(np.maximum(P[I], P[J]), P[c]) - np.minimum(np.minimum(P[I], P[J]), P[c]) > W
            if not ok.any(): continue
            de = np.minimum(np.minimum(D[I], D[J]), D[c]) + 1e-300; g = np.where(ok, 1 + (mn[np.clip(x, 0, n - 1)] - mx[np.clip(y, 0, n - 1)]) / de, -9)
            for q in np.argpartition(-g, 3)[:3]: L.append((float(g[q]), int(P[I][q]), int(P[c]), int(P[J][q])))
        for g, *i in sorted(L)[-cand:]:
            de = min(abs(d[k]) for k in i); e = .06 * de + 1e-300; de -= 2.2 * e; A, B = [], []
            for k in i: f = H[k:k + W + 1] - min(H[k], H[k + W]) - 1.1 * e; A.append(f <= 2 * e); B.append(f >= de - 2 * e)
            lo, hi = (np.nonzero(np.convolve(np.convolve(X[0].astype(float), X[2].astype(float)), X[1][::-1].astype(float)) > .5)[0] + i[0] + i[2] - i[1] - W for X in (A, B))
            if lo.min() < 0 or hi.min() < 0 or max(lo.max(), hi.max()) >= n: continue
            out.append(((de + H[lo].min() - H[hi].max()) / de, W, *i))
    return sorted(out, reverse=True)[:16]


def corner_certify(S, u0, h, c, eta_rel=.02, cells=1024):
    """Arb.  I_j = [u_j, v_j], levels alpha_j with H(low end) < alpha_j - eta, H(high end) > alpha_j + delta + eta;
    L_j contains {H <= alpha_j + eta}, U_j contains {H >= alpha_j + delta - eta} and one end cell each.  If for some T
        H > T on L_1 - L_2 + L_3   and   H < T + delta - 2 eta on U_1 - U_2 + U_3,
    then (c - H(s_j) + alpha_j)_{j=1,2,3}, c + T - eta - H(s_0) has degree +-1 on I_1 x I_2 x I_3 x [0, delta], also after
    perturbations < eta.  (At c = 0 the last one is < -eta, at c = delta it is > eta, whenever the first three are < eta in modulus.
    Homotopy of H on I_j to a monotone function that is steep near both ends; then one equation for c.)"""
    if isinstance(c[2], tuple): P = list(c[2:]); q = min(b - a for a, b in P) / cells
    else: _, W, *i = c; P = [(u0 + h * k, u0 + h * (k + W)) for k in i]; q = h * W / cells
    if max(a for a, _ in P) <= min(b for _, b in P): return None
    x = max(abs(P[0][1] - P[2][0]), abs(P[2][1] - P[0][0])) / 2; y = max(abs((P[0][1] + P[2][1]) / 2 - P[1][0]), abs(P[1][1] - (P[0][0] + P[2][0]) / 2))
    w = (2 * PI() * arb(x + y)).upper(); assert w < arb("0.2"); E = (w * w / (1 - w) / (2 * PI())).upper(); e = fmpq(int(float(E) * 1.01 * 2 ** 200) + 1, 2 ** 200)
    ends = [(S.cell(a - e, a + e), S.cell(b - e, b + e)) for a, b in P]; D = min((abs(q - p).lower() for p, q in ends), key=float)
    if not D > 0: return None
    eta = arb(eta_rel) * D; e2 = arb('1.4') * w / (1 - w); eta = e2 if e2 > eta and e2 < arb('0.15') * D else eta; delta = (D - arb("2.3") * eta).lower(); Ls, Us = [], []
    if not eta > w / (1 - w): return None
    for (a, b), (p0, p1) in zip(P, ends):
        rising = bool(p1 > p0); al = (p0 if rising else p1).upper() + arb("1.1") * eta; hi_ = (p1 if rising else p0).lower()
        if not hi_ > al + delta + eta: return None
        m = (b - a) / q; m = int(-(-m.p // m.q)); L, U = np.zeros(m, bool), np.zeros(m, bool); st = [(0, m)]; t1, t2 = (al + eta).upper(), (al + delta - eta).lower()
        while st:
            j, k = st.pop(); z = S.cell(a + q * j - e, a + q * k + e); inL, inU = not z > t1, not z < t2
            if not (inL or inU): continue
            if k - j > 1: st += [(j, (j + k) // 2), ((j + k) // 2, k)]
            else: L[j] |= inL; U[j] |= inU
        L[0 if rising else -1] = True; U[-1 if rising else 0] = True; Ls.append(L); Us.append(U)
    base = P[0][0] + P[2][0] - (P[1][0] + q * len(Ls[1])); sets = []; ref = S.cell(base, base).mid()
    for X in (Ls, Us):
        z = np.rint(np.convolve(np.rint(np.convolve(X[0].astype(float), X[2].astype(float))) > 0, X[1][::-1].astype(float))) > 0        # small integers: exact
        z = np.concatenate([z, [False, False]]); z = z | np.roll(z, 1) | np.roll(z, 2); sets.append(z)                    # cell sums have length 3
    def extreme(z, sg, budget=2500):
        """lower bound (sg = 1) of sg*H on the cells of z"""
        hp, ub, cnt = [], None, 0; idx = np.nonzero(z)[0]; cuts = np.nonzero(np.diff(idx) > 1)[0]
        for r in np.split(idx, cuts + 1): cnt += 1; v = (sg * (S.cell(base + q * int(r[0]) - 2 * e, base + q * (int(r[-1]) + 1) + 2 * e) - ref)).lower(); heapq.heappush(hp, (float(v), cnt, base + q * int(r[0]) - 2 * e, base + q * (int(r[-1]) + 1) + 2 * e, v))
        for _ in range(budget):
            f, _, a, b, v = hp[0]; mm = (a + b) / 2; pv = (sg * (S.cell(mm, mm, float(D) * 1e-3) - ref)).upper(); ub = pv if ub is None or pv < ub else ub
            if float(ub) - f < .02 * float(D): break
            heapq.heappop(hp)
            for a1, b1 in ((a, mm), (mm, b)): cnt += 1; v = (sg * (S.cell(a1, b1) - ref)).lower(); heapq.heappush(hp, (float(v), cnt, a1, b1, v))
        v = hp[0][4]; return (v - arb("1e-14") * abs(v)).lower()
    A = extreme(sets[0], 1); B = -extreme(sets[1], -1)             # H >= A on the first set, H <= B on the second
    if not (A.is_finite() and B.is_finite()): raise ArithmeticError("NaN")
    if not A + delta - 2 * eta > B: return None
    M = (eta - w / (1 - w)).lower(); return M, float(D), float(B - A), float(w)


def refine(S, u0, h, c):
    """move the ends of the steps to nearby extrema (float), then the float version of the condition of corner_certify"""
    _, W, *i = c; P = []; w = h * W
    for k in i:
        ab = [u0 + h * k, u0 + h * (k + W)]; H = S.grid(ab[0], w, 2); up_ = H[1] > H[0]
        for j in (0, 1):
            sg = 1 if (j == 1) == up_ else -1; x, r = ab[j], w / 4
            for _ in range(3): G = sg * S.grid(x - r, r / 300, 601); x = x - r + r / 300 * int(np.argmax(G)); r = r / 100
            ab[j] = x
        P.append(tuple(ab))
    if max(a for a, _ in P) <= min(b for _, b in P): return None
    n = 512; q = min(b - a for a, b in P) / n; A, B, D = [], [], []; G = []
    for a, b in P: m = (b - a) / q; m = int(-(-m.p // m.q)); g = S.grid(a, q / 4, 4 * m + 1); G.append(np.stack([g[j:4 * m + j + 1:4][:m] for j in range(5)], 1)); D.append(abs(float(S.cell(b, b) - S.cell(a, a))))
    D = min(D)
    for g in G:
        up_ = g[-1, -1] > g[0, 0]; al = g[0, 0] if up_ else g[-1, -1]; L, U = g.min(1) <= al + .12 * D, g.max(1) >= al + .88 * D; L[0 if up_ else -1] = U[-1 if up_ else 0] = True; A.append(L); B.append(U)
    base = P[0][0] + P[2][0] - P[1][0] - q * len(G[1]); N = sum(len(g) for g in G); g = S.grid(base, q / 4, 4 * N + 1); g = np.stack([g[j:4 * N + j + 1:4][:N] for j in range(5)], 1)
    z = [np.convolve(np.convolve(X[0].astype(float), X[2].astype(float)) > .5, X[1][::-1].astype(float)) > .5 for X in (A, B)]
    return (D * .93 + g[:len(z[0])].min(1)[z[0]].min() - g[:len(z[1])].max(1)[z[1]].max()) / D, W, *P


def limit_shape(S, scales=(-2, -3, -4, -6, -8, -10, -12), n=2 ** 12, centres=(Fr(1234567, 10 ** 7), Fr(0), Fr(1, 24)), verbose=True, tops=160,
                corner=(-4, -8, -12, -16), limit=1e9):
    """the largest window (turns) 10^s with a certificate by three steps; if there is none, by three climbers"""
    bestg = [-9, -9]; t0 = time.time()
    if S.beta < Fr(3, 10): scales = scales[2::3]                   # the first criterion is weak for small beta
    for kind, sc in ((0, scales), (1, corner)):
        for s in sc:
            for c in centres:
                if time.time() - t0 > limit: return False, None, None, None, None, None                # undecided: out of time
                R = fmpq(1, 10 ** -s); h = R / n; u0 = fq(c) - R / 2 + h / 7
                Q = (corner_search if kind else limit_search)(S, u0, h, n, tops=min(tops, 90) if kind else tops)
                if not Q: continue
                if kind: Q = sorted((z for z in (refine(S, u0, h, q) for q in Q) if z), key=lambda z: -z[0])[:2]
                if not Q: continue
                bestg[kind] = max(bestg[kind], Q[0][0]); z = None
                for q in Q[:2]:
                    if q[0] > (.15 if kind else .08): z = (corner_certify if kind else limit_certify)(S, u0, h, q)
                    if z: break
                if z:
                    M, D, o, w = z; K0 = next((k for k in range(1, S.kmax) if S.tail(k) < M / 2), None); p = float(M) / 1.2; assert K0
                    if verbose: print("  %-34s %s window 1e%d, step %.1e turns, D %.3g, %s <= %.3g, |w| <= %.1e: p* = %.2e, K0 = %d"
                                      % (S.name, "climbers" if kind else "steps   ", s, W_(q, h), D, "max-min" if kind else "osc_S", o + .006 * abs(o), 1.06 * w, p, K0), flush=True)
                    return True, s, p, K0, q[0], (u0, h, q)
    if verbose: print("  %-34s no certificate; best float gains: steps %.3f, climbers %.3f" % (S.name, *bestg), flush=True)
    return False, None, None, None, max(bestg), None


def W_(q, h): return ff(q[2][1] - q[2][0]) if isinstance(q[2], tuple) else q[1] * ff(h)


def phases(seed, den=997):
    rng = np.random.default_rng(seed); v = rng.integers(0, den, 1000); return lambda k: Fr(int(v[k]), den)


def catalogue():
    L = []
    for be in ("0.5", "0.4", "0.25", "0.75"):
        L += [Shape(Cos(), be, 4), Shape(Cos(), be, 3, phases=phases(1)), Shape(saw(Fr(1, 2)), be, 2), Shape(saw(Fr(1, 10)), be, 3, phases=phases(2)),
              Shape(notch(Fr(1, 5)), be, 10), Shape(stair(Fr(1, 5)), be, 10), Shape(Cos(), be, 3, sym=3, phases=phases(3), extra=(("0.2", 1, "0"), ("0.1", 2, "0.2")))]
    return L


# ------------------------------------------------------------------ A: squares on spirals with K terms
def search(Q, scale, rng, cnt, dmin, dmax, mmax, step, iters=25, sym=1.):
    """vectorised Newton for Q(v_j) in sym*Z, Q(v) -> (value, gradient as complex number); returns converged (m, d)"""
    d = np.exp(rng.uniform(np.log(dmin), np.log(dmax), cnt)) * np.exp(2j * np.pi * rng.random(cnt)); c = rng.random(cnt) < .4
    m = np.where(c, np.abs(d) * rng.random(cnt) * .5, mmax[0] + (mmax[1] - mmax[0]) * rng.random(cnt)) * np.exp(2j * np.pi * rng.random(cnt))
    J = 1j ** np.arange(4); T = None
    for it in range(iters):
        v = m[:, None] + J * d[:, None]; q, g = Q(v)
        if T is None: T = np.round(q / sym) * sym
        q0 = q - T; A = np.stack([g.real, g.imag, (np.conj(g) * J).real, -(np.conj(g) * J).imag], 2)          # dQ = Re(conj(g) (dm + i^j dd))
        bad = ~np.isfinite(A).all((1, 2)) | ~np.isfinite(q0).all(1); A[bad] = np.eye(4); q0[bad] = 0
        A /= scale; q1 = q0 / scale; A += 1e-10 * (rng.random(A.shape) - .5) * np.abs(A).max((1, 2))[:, None, None]        # plateaus: exactly singular matrices
        x = np.linalg.solve(A, -q1[:, :, None])[:, :, 0]; f = np.minimum(1, step / np.maximum(np.abs(x).max(1), 1e-300)); x *= f[:, None]
        m = m + x[:, 0] + 1j * x[:, 1]; d = d + x[:, 2] + 1j * x[:, 3]; m[bad] = np.nan
        # the branch of arg may jump: keep the integer consistent
        q2 = Q(m[:, None] + J * d[:, None])[0]; T = np.where(np.isfinite(q2), np.round((T - q2) / sym) * sym * 0 + T + np.round(q2 - q - (q2 - q)), T)
    q, _ = Q(m[:, None] + J * d[:, None]); ok = np.isfinite(q).all(1); r = np.abs(q / sym - np.round(q / sym)).max(1)
    return m[ok & (r < 1e-3)], d[ok & (r < 1e-3)]


def spiral_Q(S, p, K):
    def Q(v):
        r2 = np.abs(v) ** 2; u = np.angle(v) / (2 * np.pi); H, dH = S.Hnp(u, K)                               # t = (H - log|v|)/p, Q = t - u
        gu = 1j * v / r2 / (2 * np.pi); return (H - .5 * np.log(r2)) / p - u, (dH * gu - v / r2) / p - gu
    return Q


def squares_on(S, K, turns_factor=.7, cnt=1500, want=6, seed=0):
    """certified squares on the spiral with K terms; pitch p = 0.02 min(finest amplitude, finest wavelength)"""
    amp, lam = float(S.a(K)), 2 * np.pi / S.n(K); p = float("%.3g" % (.02 * min(amp, lam))); N = turns_factor / p; rng = np.random.default_rng(seed)
    P = S.arm(fmpq(int(round(p * 1e15)), 10 ** 15), K); p = round(p * 1e15) / 1e15; got = []; ref = True
    m, d = search(spiral_Q(S, p, K), 1 / p, rng, cnt, 3e-4, 1., (.75, .95), .05 * lam); o = np.argsort(-np.abs(d)); m, d = m[o], d[o]; J = 1j ** np.arange(4)
    diam = 2 * np.exp(S.Hnp(np.linspace(0, 1, 20001), K)[0]).max(); pick = sorted(set(np.linspace(0, len(d) - 1, 4 * want).astype(int))) if len(d) else []
    for i in pick:
        v = m[i] + d[i] * J; q, _ = spiral_Q(S, p, K)(v); u = np.angle(v) / (2 * np.pi); t = u + np.round(q)
        if not ((t > 1) & (t < N - 1)).all(): continue
        z = certify([P] * 4, list(map(float, t)), rads=(1e-9, 1e-10, 1e-11, 1e-12, 1e-13, 1e-14, 1e-16, 1e-18, 1e-21, 1e-24), cap=.05 / S.n(K))
        if z is None or not all(x - arb(z[1]) > 0 and x + arb(z[1]) < N for x in z[0]): continue
        x = [P(a) for a in z[0]]; side = float(((x[0][0] - x[1][0]) * (x[0][0] - x[1][0]) + (x[0][1] - x[1][1]) * (x[0][1] - x[1][1])).sqrt())
        if side < 1e-9: continue
        got.append((side / diam, side / lam, z[1], float(z[0][0])))
        if len(got) == 1: ref = not krawczyk([P] * 4, [z[0][0] + arb(10 * z[1])] + list(z[0][1:]), z[1])
        if len(got) >= want * 2: break
    return p, N, lam, amp, len(d), got, ref


def mode_squares(a=0, b=99):
    ok = True; t0 = time.time()
    print("sides of certified squares relative to the diameter and to the finest wavelength; every one has all vertices on 0 < t < N")
    for S in catalogue()[int(a):int(b)]:
        nmax = {2: 14, 3: 9, 4: 7, 10: 4}[S.b]
        for K in (max(2, nmax // 3), 2 * nmax // 3, nmax):
            p, N, lam, amp, conv, g, ref = squares_on(S, K); good = len(g) > 0 and ref; ok &= good
            print("  %-34s K %2d p %.1e N %.1e turns/finest wave %.0f: starts converged %4d, certified %2d, side/diam %s, side/wave %s, shifted box refused %s"
                  % (S.name, K, p, N, lam / p, conv, len(g), "%.1e..%.2f" % (min(x[0] for x in g), max(x[0] for x in g)) if g else "-",
                     "%.1e..%.1e" % (min(x[1] for x in g), max(x[1] for x in g)) if g else "-", ref), flush=True)
    print("time %.0f s" % (time.time() - t0)); return ok


# ------------------------------------------------------------------ C, D
def mode_limit(a=0, b=99):
    ok = True; print("full series (K = infinity): a square for every pitch 0 < p <= p* and every number of terms K >= K0, if the arm has enough turns")
    for S in catalogue()[int(a):int(b)]: ok &= limit_shape(S)[0]
    return ok


def mode_refute(seed=0):
    rng = np.random.default_rng(int(seed)); t0 = time.time(); n = 0; bad = []; low = []; late = []
    while time.time() - t0 < 38:
        be = Fr(int(rng.integers(20, 90)), 100); kind = rng.integers(0, 4); b = int(rng.integers(2, 12))
        if kind == 0: pr = Cos()
        elif kind == 1: pr = saw(Fr(int(rng.integers(1, 100)), 100))
        elif kind == 2: pr = (notch if rng.random() < .5 else stair)(Fr(int(rng.integers(2, 90)), 100))
        else:
            k = int(rng.integers(3, 9)); x = sorted(set(int(a) for a in rng.integers(1, 1000, k))); y = [int(a) for a in rng.integers(-100, 101, len(x) + 1)]
            pr = PL([((0,), (y[0], 100))] + [((a, 1000), (c, 100)) for a, c in zip(x, y[1:])], "random PL %d" % (len(x) + 1))
        S = Shape(pr, be, b, phases=phases(int(rng.integers(1 << 30))) if rng.random() < .7 else None, sym=int(rng.integers(1, 6)))
        r = limit_shape(S, scales=(-4, -8, -12, -20, -30), n=2 ** 11, centres=(Fr(int(rng.integers(1 << 30)), 1 << 30), Fr(0)), verbose=False, tops=100, corner=(-6, -12, -24), limit=9); n += 1
        if r[0]: low.append((round(r[4], 3), S.name))
        elif r[4] is None: late.append(S.name)
        else: bad.append((round(r[4], 3), S.name)); print("   not certified: %s, best float gain %.3f" % (S.name, r[4]), flush=True)
    print("random shapes %d, certified for the full series %d, stopped after 9 s each without an answer %d: %s" % (n, len(low), len(late), late))
    print("smallest float gains among the certified shapes", sorted(low)[:3]); print("all scales tried, no certificate (best float gain, shape):", sorted(bad)); return n > 5 and len(low) >= .7 * n


class Double:
    """+-F(t) e^{2 pi i t}, F = sqrt(t) (Fermat) or F = t (Archimedes)"""
    def __init__(s, kind): s.kind = kind
    def Q(s, v):
        r = np.abs(v); u = np.angle(v) / (2 * np.pi); gu = 1j * v / r ** 2 / (2 * np.pi)
        return (r ** 2 - u, 2 * v - gu) if s.kind == "Fermat" else (r - u, v / r - gu)
    def arm(s, sg):
        def f(t):
            sn, c = (2 * PI() * t).sin_cos(); r, dr = (t.sqrt(), 1 / (2 * t.sqrt())) if s.kind == "Fermat" else (t, arb(1)); r, dr = sg * r, sg * dr
            return r * c, r * sn, dr * c - 2 * PI() * r * sn, dr * sn + 2 * PI() * r * c
        return f


def double_spiral(kind, T=40., cnt=6000):
    s = Double(kind); R = T ** (.5 if kind == "Fermat" else 1); rng = np.random.default_rng(5); got = {}; starts = 0; J = 1j ** np.arange(4)
    m, d = search(s.Q, 1., rng, cnt, .02 * R, R, (.05 * R, .95 * R), .02 * R, iters=40, sym=.5)
    for a, b in zip(m, d):
        v = a + b * J; q, _ = s.Q(v); u = np.angle(v) / (2 * np.pi); h = np.round(2 * q) / 2                     # vertex on arm + : q integer; on arm - : half-integer
        minus = np.abs(h - np.round(h)) > .25; t = np.where(minus, u + h, u + np.round(h)); P = [s.arm(-1 if x else 1) for x in minus]
        if abs(b) < 1e-3 * R or not ((t > .3) & (t < T)).all(): continue
        starts += 1; z = certify(P, list(map(float, t)), cap=.05)
        if z is None or not all(x > 0.01 and x < T for x in z[0]): continue
        x = [f(c) for f, c in zip(P, z[0])]; side = float(((x[0][0] - x[1][0]) * (x[0][0] - x[1][0]) + (x[0][1] - x[1][1]) * (x[0][1] - x[1][1])).sqrt()); got[tuple(sorted(round(float(c), 5) for c in z[0]))] = side / (2 * R)
        if len(got) >= 30: break
    return (len(d), starts), got


def mode_controls():
    ok = controls()
    for kind in ("Archimedes", "Fermat"):
        n, g = double_spiral(kind); good = (len(g) > 0) == (kind == "Archimedes"); ok &= good
        print("%s double spiral, 40 turns, same search, 6000 starts: Newton converged %d, of these nondegenerate and inside the arms %d, certified squares %d %s: %s"
              % (kind, *n, len(g), "side/diam %.3f..%.3f" % (min(g.values()), max(g.values())) if g else "(the search is not a proof; thm:F is)", "ok" if good else "WRONG"), flush=True)
    # round, logarithmic and smooth shapes must not pass the test of B; a certificate moved to a wrong place must be refused
    z = Shape(Cos(), "0.5", 4, amp="1/10000000000000000000000000000000000000000"); r = limit_shape(z, scales=(-3, -6), verbose=False); ok &= not r[0]; print("circle (amplitude 1e-40) refused by the limit test:", not r[0])
    lin = Shape(saw(Fr(1, 2)), "50", 2, amp="100000000000000"); r = limit_shape(lin, scales=(-3, -6), centres=(Fr(1234567, 10 ** 7),), verbose=False)
    ok &= not r[0]; print("logarithmic spiral piece (one linear step, no finer terms) refused: %s, best float gain %.3f" % (not r[0], r[4]))
    S = Shape(Cos(), "0.5", 4); r = limit_shape(S, verbose=False); u0, h, q = r[5]; bad = [k for k in (3, 5, 9, 17, 33) if limit_certify(S, u0, h, q, perturb=k * q[1])]
    ok &= r[0] and len(bad) < 5; print("Weierstrass 0.5: certificate %s, the same intervals moved by 3, 5, 9, 17, 33 steps accepted: %s" % (r[0], bad))
    S = Shape(Cos(), "0.25", 3, phases=phases(1)); r = limit_shape(S, scales=(), corner=(-8,), verbose=False); ok &= r[0]
    if r[0]:
        u0, h, q = r[5]; w = q[2][1] - q[2][0]; mv = lambda k: (q[0], q[1], (q[2][0] + k * w, q[2][1] + k * w), *q[3:]); bad = [k for k in (1, 2, 3, 5, 8) if corner_certify(S, u0, h, mv(k))]
        ok &= len(bad) < 5; print("Weierstrass 0.25: certificate by climbers True, with the first interval moved by 1, 2, 3, 5, 8 lengths accepted: %s" % bad)
    return ok


if __name__ == "__main__":
    a = sys.argv[1:] or ["limit"]
    finish(dict(controls=mode_controls, squares=mode_squares, limit=mode_limit, refute=mode_refute)[a[0]](*a[1:]))
