"""Exp 1 (i), (ii): tiny squares with prescribed action on the double spiral r = (theta/2pi +- 1/4)^(-alpha).

In the parameter t (turns) the two arms are P+-(t) = +-i t^(-alpha) e^(2 pi i t); we drop the common factor i.  A square v_k = m + i^k d has
t_k = j + e_k + B_k, e_k in k/4 + Z/2, B_k = arg(1 + i^(-k) m/d)/2pi, and v_k is on the arm with the sign (-1)^(2(e_k - k/4)).
Action (difference of the primitive G = pi int r^2 dt, chords cancel): G(t_1)+G(t_3)-G(t_0)-G(t_2),
    G = pi t^(1-2alpha)/(1-2alpha)   (alpha < 1/2),      G = pi log t   (alpha = 1/2).

usage: exp1_spiral.py [dense | critical | all]
CERTIFIED (interval arithmetic, >= 240 bits, Krawczyk's test): existence and local uniqueness of each square listed, its side, its action, the sign
and size of the 4x4 determinant (columns divided by the speed 2 pi R).  The histograms of part "critical" are floating point only."""
import math, random, sys
import numpy as np
from controls import *


def G(alpha, t):
    if alpha == Fr(1, 2): return iv.pi * iv.log(t)
    q = 1 - 2 * alpha; q = iv.mpf(q.numerator) / q.denominator
    return iv.pi / q * iv.exp(q * iv.log(t))


def shifts(x):
    """w and B_k (turns) from the four squared radii (their alternating sum need not vanish)."""
    S = sum(x) / 4; W = mp.mpc((x[0] - x[2]) / 4, (x[1] - x[3]) / 4)
    D = (S + mp.sqrt(S * S - 4 * abs(W) ** 2)) / 2; w = W / D
    return [mp.arg(1 + w * mp.mpc(0, -1) ** k) / (2 * mp.pi) for k in range(4)]


def start(alpha, e, lo_, hi_):
    """Root in j of the alternating sum of the squared radii, with the angles B_k by fixed-point iteration."""
    al = mpf(alpha.numerator) / alpha.denominator
    F = lambda t: t ** (-2 * al)

    def sig(j):
        b = [mpf(0)] * 4
        for _ in range(40):
            x = [F(j + e[k] + b[k]) for k in range(4)]
            nb = shifts(x); s = max(abs(p - q) for p, q in zip(b, nb)); b = nb
            if s < mpf(2) ** (-mp.prec // 3): break
        return (x[0] - x[1] + x[2] - x[3]) * j ** (2 * al + 1), b
    a, b = lo_, hi_; fa, fb = sig(a)[0], sig(b)[0]
    if fa * fb > 0: return None
    for _ in range(1000):
        c = (a + b) / 2; fc = sig(c)[0]
        if fa * fc <= 0: b, fb = c, fc
        else: a, fa = c, fc
        if (b - a) < mpf(10) ** -3: break
    j = (a + b) / 2; q = sig(j)[1]
    return [j + e[k] + q[k] for k in range(4)]


def solve(alpha, e, lo_, hi_, R, rad=mpf(10) ** -30):
    u = start(alpha, e, lo_, hi_)
    if u is None: return None
    sg = [1 if int(2 * (e[k] - mpf(k) / 4)) % 2 == 0 else -1 for k in range(4)]
    pc = [power_arm(alpha, s) for s in sg]
    c = certified_square(pc, u, rad, scale=2 * mp.pi * R)
    if c is None: return None
    g = [G(alpha, t) for t in c["t"]]
    c["action"] = g[1] + g[3] - g[0] - g[2]; c["arms"] = sg
    return c


TARGETS = ("1", "0.3", "2.5")


def dense():
    print("\nalpha < 1/2.  'one arm' = Theorem dense, 'two arms' = turns (j0, j0-M+K/2, j0, j0+M+K/2)")
    K1 = {Fr(1, 4): (1, 2, 3, 4, 5, 6, 7, 8, 10, 15, 20, 30), Fr(1, 3): (1, 2, 3, 4, 5, 6, 7, 8, 10, 15, 20, 30, 40)}
    allok, worst, nsq = True, {}, 0
    for al, ks in K1.items():
        a = mpf(al.numerator) / al.denominator
        for A0s in TARGETS:
            A0 = mpf(A0s)
            for kind in ("one arm", "two arms"):
                for k in ks:
                    precision(240 + 8 * k / al)
                    R = mpf(2) ** -k; j0 = R ** (-1 / a); c = 2 * a + 1
                    K = int(mp.nint(c * A0 / (mp.pi * R * R) - mpf(1) / 2)); M = int(mp.ceil(mp.sqrt((K + mpf(1) / 2) * j0 / c)))
                    q = mpf(1) / 4
                    e = [0, q - M, 2 * q, 3 * q + M + K] if kind == "one arm" else [0, q - M + mpf(K) / 2, 2 * q, 3 * q + M + mpf(K) / 2]
                    s = solve(al, e, max(j0 / 3, M + 1), 3 * j0, R, mpf(10) ** -30 / j0 ** 2)      # small box: the determinant is ~ K/J
                    if s is None:
                        print("  alpha %s a=%s %s k=%d K=%d M=%d: no certified square" % (al, mp.nstr(A0, 3), kind, k, K, M)); allok &= k <= 2; continue
                    nsq += 1
                    d = s["det"]; nz = not (lo(d) <= 0 <= hi(d)); allok &= nz
                    er = max(abs(lo(s["action"]) - A0), abs(hi(s["action"]) - A0)); worst[al, A0s, kind, k] = er
                    ratio = mid(s["side"]) / mp.sqrt(2) / R
                    # Theorem: sum (-1)^k F'(t_k) = 2 alpha (K+1/2) J^(-2alpha-2) (1+o(1)); in these units det = -alpha (K+1/2)/(2 pi J^2) (1+o(1))
                    dr = [x / (-a * (K + mpf(1) / 2) / (2 * mp.pi * j0 ** 2)) for x in (lo(d), hi(d))]
                    if k == 30: allok &= all(abs(x - 1) < mpf("2e-4") for x in dr)
                    if k in (7, 30) or A0 == 1 and k in (1, 3, 10, 40):
                        print("  alpha %s a=%-4s %-8s k=%2d K=%s M=%s  action %s  side/(sqrt2 2^-k) %s  det/(2piR)^4 %s" % (al, mp.nstr(A0, 3), kind, k, K if K < 10 ** 7 else mp.nstr(mpf(K), 4), M if M < 10 ** 7 else mp.nstr(mpf(M), 4),
                              show(s["action"], 14), mp.nstr(ratio, 8), show(d, 5)))
                    if k == 30 and A0 == 1: print("     width of the action enclosure %s, det/(-alpha(K+1/2)/(2 pi J^2)) = %s" % (mp.nstr(width(s["action"]), 3), mp.nstr(dr[0], 8)))
    check(allok, "alpha 1/4 and 1/3: %d certified transverse squares, half diagonal ~ 2^-k, det != 0 (and det as predicted by the transversality proof, within 2e-4 at k = 30)" % nsq)
    for al in K1:
        x = [max(worst[al, A0, kd, k] for A0 in TARGETS for kd in ("one arm", "two arms")) for k in (7, 10, 20, 30)]
        print("  alpha %s: certified max |action - target| at k = 7, 10, 20, 30:" % al, *[mp.nstr(y, 3) for y in x])
        rate = 1 / (2 * float(al)) - 1                   # relative size K/M ~ R^(1/(2 alpha) - 1) of the first neglected term
        y = [float(p) * 2 ** (rate * k) for p, k in zip(x, (7, 10, 20, 30))]
        check(max(y) < 1.5 * min(y), "alpha %s: |action - target| ~ C 2^(-%.3g k), C = %s" % (al, rate, ", ".join("%.2f" % z for z in y)))
    # independent check of the action formula: polygonal area along the arm, floating point
    s = solve(Fr(1, 4), [0, mpf(1) / 4 - 4, mpf(1) / 2, mpf(3) / 4 + 5], mpf(6), mpf(50), mpf(1) / 2)
    t = [float(mid(x)) for x in s["t"]]

    def swept(a, b, n=400001):
        u = np.linspace(a, b, n); z = u ** -.25 * np.exp(2j * np.pi * u); return .5 * np.sum((z[:-1].conj() * z[1:]).imag)
    num = swept(t[0], t[1]) + swept(t[2], t[3])
    check(abs(num - float(mid(s["action"]))) < 1e-6, "action formula against a numerical line integral: %.9f, %.9f (floating point)" % (num, float(mid(s["action"]))))


def lemma():
    """Lemma multiturn: for squared radii x_k in [1-eta, 1+eta] X the angles satisfy |B_k| <= eta/6 and |sum(-1)^k B_k| <= eta^2/2 (eta <= 1/10)."""
    print("\nLemma multiturn: random and extreme squared radii (floating point)")
    g = np.random.default_rng(4); r1 = r2 = 0
    for eta in (.1, .03, .01):
        x = 1 + eta * np.concatenate([g.uniform(-1, 1, (4, 400000)), g.choice([-1., 1.], (4, 64)), g.choice([-1., 0., 1.], (4, 400))], 1)
        b = Bk(x); r1 = max(r1, abs(b).max() / eta); r2 = max(r2, abs(b[0] - b[1] + b[2] - b[3]).max() / eta ** 2)
    check(r1 <= 1 / 6 and r2 <= .5, "largest |B_k|/eta = %.4f <= 1/6, largest |sum(-1)^k B_k|/eta^2 = %.4f <= 1/2" % (r1, r2))
    check(r1 > 1 / 13, "control: with 1/13 in place of 1/6 the bound would be violated (1/6 has a margin of a factor 2)")


def critical():
    """alpha = 1/2.  sum (-1)^k / t_k = 0 gives t1 t3/(t0 t2) = (t1+t3)/(t0+t2), so action = pi log(1 + s/(t0+t2)),
    s = t1+t3-t0-t2 = N + 1/2 + (1/2pi) arg((1-w^2)/(1+w^2)), N in Z (one arm).  Every ratio s/(t0+t2) > -1 is a limit with t -> oo."""
    print("\nalpha = 1/2 (r^2 = 1/t)")
    precision(400)
    ok, form, nz, rows = True, True, True, 0
    for A0 in ("0.01", "0.3", "1", "3.141592653589793", "-1", "8", "-8", "20"):
        A = mpf(A0); q = mp.tanh(abs(A) / (4 * mp.pi)) ** mpf(".5")       # w = q or iq: action = +-2 pi log((1+q^2)/(1-q^2)) for w = iq, q
        w = mp.mpc(0, q) if A > 0 else mp.mpc(q, 0)
        for k in (5, 10, 20, 40):
            R = mpf(2) ** -k; x = [abs(1 + w * mp.mpc(0, -1) ** i) ** 2 * R * R for i in range(4)]
            B = [mp.arg(1 + w * mp.mpc(0, -1) ** i) / (2 * mp.pi) for i in range(4)]
            t = [1 / y for y in x]; j = t[0] - B[0]
            n = [mp.nint(t[i] - j - B[i] - mpf(i) / 4) for i in range(4)]
            e = [n[i] + mpf(i) / 4 for i in range(4)]
            al = Fr(1, 2); pc = [power_arm(al)] * 4
            # Newton from the ideal square; the rounding moves t by O(1), relative O(R^2)
            s = certified_square(pc, [j + e[i] + B[i] for i in range(4)], mpf(10) ** -30, scale=2 * mp.pi * R)
            if s is None:                                                    # small size and action: j moves by 20 %; bracket it
                s = solve(al, e, 1 / (R * R) / 2, 2 / (R * R), R)
            if s is None: ok = False; print("  target", A0, "k", k, "not certified"); continue
            g = [G(al, y) for y in s["t"]]; act = g[1] + g[3] - g[0] - g[2]
            v = [iv.sqrt(p[0] ** 2 + p[1] ** 2) for p in s["v"]]
            f1 = 2 * iv.pi * iv.log(v[0] * v[2] / (v[1] * v[3])); T = s["t"]
            f2 = iv.pi * iv.log((T[1] + T[3]) / (T[0] + T[2]))
            form &= all(max(lo(z), lo(act)) <= min(hi(z), hi(act)) and width(z) < mpf(10) ** -20 for z in (f1, f2))
            nz &= not (lo(s["det"]) <= 0 <= hi(s["det"])); rows += 1
            if k in (10, 40): print("  target %-6s k=%2d  action %s  half diagonal/2^-k %s  det/(2piR)^4 %s" % (A0[:6], k, show(act, 12), mp.nstr(mid(s["side"]) / mp.sqrt(2) / R, 6), show(s["det"], 4)))
            ok &= max(abs(lo(act) - A), abs(hi(act) - A)) < R
    check(ok, "alpha = 1/2: %d certified squares with |action - target| < R, sizes R = 2^-5 ... 2^-40: no gap" % rows)
    check(form, "action = 2 pi log(|v0||v2|/|v1||v3|) = pi log((t1+t3)/(t0+t2)) on all of them (intervals overlap)")
    check(nz, "all determinants are certified nonzero")
    # floating point: all centred squares of one arm with t0 in [T, 2T], from the classes e in Z^4/(1,1,1,1)
    print("  one arm, all centred squares with T <= t0 < 2T and |action| <= 3 (floating point):")
    gaps = []
    for T in (8, 16, 32):
        L = int(1.7 * T); r = np.arange(-L, 5 * T)
        A = []
        for n2 in r:
            n1, n3 = np.meshgrid(r, r, indexing="ij"); n1, n3 = n1.ravel(), n3.ravel()
            e = np.stack([0 * n1, n1 + .25, 0 * n1 + n2 + .5, n3 + .75]).astype(float)
            # root in j on [T, 2T) of the alternating sum with the angles B: scan, then bisection
            A.append(classes(e, T, 2 * T))
        A = np.concatenate(A); b = np.sort(A[abs(A) <= 3]); g = np.diff(np.concatenate([[-3], b, [3]]))
        gaps.append(g.max()); i = np.searchsorted(b, 0)
        print("   T=%3d  squares %7d  largest gap in [-3,3] %.4f  smallest |action| %.5f = %.2f/T" % (T, len(b), g.max(), abs(b).min(), abs(b).min() * T))
    check(gaps[0] > 1.5 * gaps[1] > 2.2 * gaps[2], "the largest gap of the action spectrum shrinks like a power of the size (floating point)")
    precision(PREC); rng = random.Random(6); cnt = {}
    for al in (Fr(-1, 2), Fr(1, 2)):                                         # r^2 = t and r^2 = 1/t, the same 150 classes of turns
        rng.seed(6); cnt[al] = 0
        for _ in range(150):
            e = [mpf(i) / 4 + rng.randrange(-12, 13) for i in range(4)]; e = [x - e[0] for x in e]; e = [e[i] if e[i] > -14 else mpf(i) / 4 for i in range(4)]
            cnt[al] += start(al, e, mpf(15), mpf(400)) is not None
    check(cnt[Fr(-1, 2)] == 0 < cnt[Fr(1, 2)], "150 random classes of turns, 15 < t0 < 400: r^2 = t has %d squares (negative control), r^2 = 1/t has %d" % (cnt[Fr(-1, 2)], cnt[Fr(1, 2)]))
    # Fermat: r^2 = c t gives s = 0 exactly, but |s| >= 1/2 - |arg|/2pi > 0 on one arm
    print("  Fermat r^2 = c t: sum(-1)^k t_k = 0 is forced, but s = N + 1/2 + arg(..)/2pi with |arg| < pi is never 0: no centred square on one arm")


def Bk(x):
    S = x.sum(0) / 4; W = (x[0] - x[2]) / 4 + 1j * (x[1] - x[3]) / 4
    D = (S + np.sqrt(np.maximum(S * S - 4 * abs(W) ** 2, 0))) / 2; w = W / D
    return np.stack([np.angle(1 + w * (-1j) ** k) for k in range(4)]) / (2 * np.pi)


def sigma(e, j, it=25):
    t = np.maximum(j + e, .05); b = 0 * t
    for _ in range(it): t = np.maximum(j + e + b, .05); b = Bk(1 / t)
    return 1 / t[0] - 1 / t[1] + 1 / t[2] - 1 / t[3], t


def classes(e, a, b, steps=5):
    """Actions of the squares of class e with t0 in [a,b): sign changes of sigma on a grid of j, then bisection."""
    out = []; g = np.linspace(a - .5, b + .5, steps); m = e.min(0)
    prev = None
    for x0, x1 in zip(g, g[1:]):
        ok = x0 + m > .6
        if not ok.any(): continue
        E = e[:, ok]; s0 = 1 / (x0 + E); s0 = s0[0] - s0[1] + s0[2] - s0[3]; s1 = 1 / (x1 + E); s1 = s1[0] - s1[1] + s1[2] - s1[3]
        c = s0 * s1 < 0; E = E[:, c]
        if not E.shape[1]: continue
        lo_, hi_ = np.full(E.shape[1], x0), np.full(E.shape[1], x1); f0 = sigma(E, lo_)[0]; f1 = sigma(E, hi_)[0]
        c = f0 * f1 < 0; E, lo_, hi_, f0 = E[:, c], lo_[c], hi_[c], f0[c]
        if not E.shape[1]: continue
        for _ in range(26):
            y = (lo_ + hi_) / 2; f, t = sigma(E, y, 12); q = f * f0 > 0; lo_, hi_ = np.where(q, y, lo_), np.where(q, hi_, y)
        f, t = sigma(E, (lo_ + hi_) / 2)
        q = (abs(f) * t[0] ** 2 < 1e-4) & (t[0] >= a) & (t[0] < b)
        out.append(np.pi * np.log(t[1] * t[3] / (t[0] * t[2]))[q])
    return np.concatenate(out) if out else np.zeros(0)


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    run_controls()
    if part in ("dense", "all"): lemma(); dense()
    if part in ("critical", "all"): critical()
    finish()
