"""Exp 5: the (theta, action) spectrum near theta = pi/2, and the slope dA/dtheta = R(P)^2 (Derivative Property of Greene and Lobb).

theta-rectangle: v0 = m+d, v1 = m+e^(i theta)d, v2 = m-d, v3 = m-e^(i theta)d; action A = f(v1)-f(v0)+f(v3)-f(v2) with df = (x dy - y dx)/2 on the curve.
Along any family dA/dtheta = |d|^2 = R(P)^2 (a line of algebra: the terms m x dm cancel, d(e^(i theta)d) gives |d|^2 dtheta).  So this is a control
of the programs rather than a test of the property; what is tested is how the families lie in the (theta, A) plane.
usage: exp5_slope.py [certified | spiral | hybrid | all]
  certified   double spiral r = (theta/2pi +- 1/4)^(-1/4), rectangles of size 2^-k: Krawczyk's test at theta = pi/2 + delta; enclosures of A, dA/dtheta, R^2.
  spiral      polygon: the double spiral cut after T turns, closed by an outer arc; families followed through all edge changes (floating point).
  hybrid      the same for the ring of exp4 in the pinching polygon."""
import cmath, math, random, sys
import numpy as np
from controls import *
from exp1_spiral import G


# ------------------------------------------------------------------ certified part
def system(c, pc, t, delta):
    """v0+v2-v1-v3 = 0, v1-v3 = e^(i theta)(v0-v2), theta = pi/2 + delta."""
    v, d = zip(*(p(c, x) for p, x in zip(pc, t))); D = c.mpf(delta); C, S = -c.sin(D), c.cos(D); z = c.mpf(0)
    a = (v[0][0] - v[2][0], v[0][1] - v[2][1])
    F = [v[0][i] + v[2][i] - v[1][i] - v[3][i] for i in (0, 1)] + [v[1][0] - v[3][0] - C * a[0] + S * a[1], v[1][1] - v[3][1] - S * a[0] - C * a[1]]
    r = lambda w: (C * w[0] - S * w[1], S * w[0] + C * w[1]); q0, q2 = r(d[0]), r(d[2])
    J = [[d[0][i], -d[1][i], d[2][i], -d[3][i]] for i in (0, 1)] + [[-q0[i], d[1][i], q2[i], -d[3][i]] for i in (0, 1)]
    dth = [z, z, S * a[0] + C * a[1], -C * a[0] + S * a[1]]            # dF/dtheta = -i e^(i theta)(v0-v2)
    return F, J, dth, v


def start(al, n, delta, lo_, hi_):
    """t_k = j + (k/4 + n_k/2 or shifted by delta/2pi for odd k) + B_k; root in j of the alternating sum."""
    a = mpf(al.numerator) / al.denominator; C, S = -mp.sin(delta), mp.cos(delta); E = mp.mpc(C, S)
    e = [mpf(k) / 4 + mpf(n[k]) / 2 + (delta / (2 * mp.pi) if k % 2 else 0) for k in range(4)]

    def sig(j):
        b = [mpf(0)] * 4
        for _ in range(60):
            x = [(j + e[k] + b[k]) ** (-2 * a) for k in range(4)]
            s = sum(x) / 4; p, q = (x[0] - x[2]) / 4, (x[1] - x[3]) / 4; W = mp.mpc(p, (q - p * C) / S)
            D = (s + mp.sqrt(s * s - 4 * abs(W) ** 2)) / 2; w = W / D
            nb = [mp.arg(1 + z) / (2 * mp.pi) for z in (w, w / E, -w, -w / E)]; m = max(abs(p_ - q_) for p_, q_ in zip(b, nb)); b = nb
            if m < mpf(2) ** (-mp.prec // 3): break
        return (x[0] - x[1] + x[2] - x[3]) * j ** (2 * a + 1), b
    l, h = lo_, hi_; fl = sig(l)[0]
    if fl * sig(h)[0] > 0: return None
    while h - l > mpf(10) ** -3:
        c = (l + h) / 2; f = sig(c)[0]
        if f * fl <= 0: h = c
        else: l, fl = c, f
    b = sig((l + h) / 2)[1]
    return [(l + h) / 2 + e[k] + b[k] for k in range(4)]


def rectangle(al, n, delta, lo_, hi_, rad):
    """Certified theta-rectangle; enclosures of the action, of dA/dtheta along its family, and of |d|^2."""
    t = start(al, n, delta, lo_, hi_)
    if t is None: return None
    pc = [power_arm(al, 1 if n[k] % 2 == 0 else -1) for k in range(4)]; tol = mpf(2) ** (-mp.prec * 2 // 3)
    for _ in range(80):
        F, J, _, _ = system(mp, pc, t, delta); s = mp.lu_solve(mp.matrix(J), mp.matrix(F)); t = [x - y for x, y in zip(t, s)]
        if max(abs(x) for x in s) < tol: break
    else: return None
    Y = mp.inverse(mp.matrix(system(mp, pc, t, delta)[1])); m = [iv.mpf(x) for x in t]; X = [iv.mpf([x - rad, x + rad]) for x in t]
    F0 = system(iv, pc, m, delta)[0]; _, J, dth, v = system(iv, pc, X, delta)
    y = [[iv.mpf(Y[i, j]) for j in range(4)] for i in range(4)]
    E = [[(1 if i == l else 0) - sum(y[i][j] * J[j][l] for j in range(4)) for l in range(4)] for i in range(4)]
    for i in range(4):
        k = m[i] - sum(y[i][j] * F0[j] for j in range(4)) + sum(E[i][l] * (X[l] - m[l]) for l in range(4))
        if not (k.a > X[i].a and k.b < X[i].b): return None
    # t' = -J^-1 dF/dtheta: with t' = E t' - Y dth and |E| <= q < 1 the error of the first iterate is bounded
    b = [-sum(y[i][j] * dth[j] for j in range(4)) for i in range(4)]
    q = max(sum(max(abs(lo(x)), abs(hi(x))) for x in r) for r in E); assert q < mpf(1) / 2
    B = max(max(abs(lo(x)), abs(hi(x))) for x in b); err = q * B / (1 - q); tp = [x + iv.mpf([-err, err]) for x in b]
    g = [G(al, x) for x in X]; a = iv.mpf(al.numerator) / al.denominator
    Fr2 = [iv.pi * iv.exp(-2 * a * iv.log(x)) for x in X]
    return dict(A=g[1] - g[0] + g[3] - g[2], slope=Fr2[1] * tp[1] - Fr2[0] * tp[0] + Fr2[3] * tp[3] - Fr2[2] * tp[2],
                R2=((v[0][0] - v[2][0]) ** 2 + (v[0][1] - v[2][1]) ** 2) / 4, t=t)


def certified():
    print("\ndouble spiral, alpha = 1/4: the class of turns of the tiny square with action ~ a, for theta in [pi/2 - 0.1, pi/2 + 0.1]")
    al = Fr(1, 4); ok = same = wide = True; num = 0; worst = 0
    for a in ("1", "0.3", "-1", "2.2"):
        for k in (2, 4, 7, 10, 20):
            precision(240 + 40 * k); R = mpf(2) ** -k; j0 = R ** -4; A0 = abs(mpf(a))
            K = int(mp.nint(1.5 * A0 / (mp.pi * R * R) - mpf(1) / 2)); M = int(mp.ceil(mp.sqrt((K + mpf(1) / 2) * j0 / mpf(3) * 2)))
            n = [0, K - 2 * M, 0, K + 2 * M]                                    # half turns
            if a[0] == "-": n = [K - 2 * M - 0, 0, K + 2 * M, 1]; n = [K - 2 * M + 1, 0, K + 2 * M + 1, 0]
            row = []
            for dl in ("-0.1", "-0.05", "0", "0.05", "0.1"):
                r = rectangle(al, n, mpf(dl), max(j0 / 3, M + 2), 3 * j0, mpf(10) ** -30 / j0 ** 2)
                if r is None: print("  a=%s k=%d delta=%s: not certified" % (a, k, dl)); ok &= k <= 2; continue
                num += 1; row.append((mpf(dl), r)); ok &= max(lo(r["slope"]), lo(r["R2"])) <= min(hi(r["slope"]), hi(r["R2"]))
                wide &= width(r["slope"]) < mpf(10) ** -8 * R * R
            for (x, r), (y, s) in zip(row, row[1:]):
                q = (s["A"] - r["A"]) / (iv.mpf(y) - iv.mpf(x)); l = min(lo(r["R2"]), lo(s["R2"])); h = max(hi(r["R2"]), hi(s["R2"])); e = (h - l) + l * mpf(10) ** -6
                same &= lo(q) > l - e and hi(q) < h + e
            if row and k in (2, 7, 20): print("  a=%-4s k=%2d  A(pi/2) %s  A(+.1)-A(-.1) %s  slope at pi/2 %s = %s * 4^-k" % (a, k, mp.nstr(mid(row[len(row) // 2][1]["A"]), 10), mp.nstr(mid(row[-1][1]["A"] - row[0][1]["A"]), 6), show(row[len(row) // 2][1]["slope"], 8), mp.nstr(mid(row[len(row) // 2][1]["slope"]) * 4 ** k, 8)))
    check(ok and wide, "%d certified rectangles: the enclosures of dA/dtheta and of R(P)^2 overlap, relative width < 1e-8" % num)
    check(same, "difference quotients of A over steps of 0.05 lie between the values of R^2 at the ends (up to the variation of R^2)")
    # the function after Proposition flat: increasing, subadditive, l(0) = 0, l(1) = 1, slope 0 at 1/2 (exact, on a grid)
    ep = Fr(1, 20); f = lambda x: (max(x, min(2 * x, Fr(2, 3))) + ep * (4 * (x - Fr(1, 2)) ** 3 + Fr(1, 2))) / (1 + ep); n = 240; L = [f(Fr(i, n)) for i in range(n + 1)]
    check(L[0] == 0 and L[n] == 1 and all(p < q for p, q in zip(L, L[1:])) and all(L[i + j] <= L[i] + L[j] for i in range(n + 1) for j in range(n + 1 - i))
          and f(Fr(1, 2) + Fr(1, 1000)) - f(Fr(1, 2)) == ep / (1 + ep) * 4 / 10 ** 9, "the example after Proposition flat has the stated properties on the grid Z/240 (exact)")
    print("  So the family of a tiny square exists at all 5 test angles of the window, and its action moves by 0.2 * 4^-k only.")


# ------------------------------------------------------------------ polygons
class Track:
    def __init__(s, P):
        s.P = P; s.n = len(P); s.z = np.array([complex(*p) for p in P]) ; s.sc = 1 / max(abs(s.z)); s.z = s.z * s.sc
        s.d = np.roll(s.z, -1) - s.z; cr = (s.z.conj() * np.roll(s.z, -1)).imag; s.f = np.concatenate([[0], np.cumsum(cr)]) / 2; s.area = s.f[-1]; s.cr = cr / 2

    def solve(s, e, th):
        """Edge parameters of the theta-rectangle with v_k on the line of edge e_k."""
        lam = 1 / math.tan(th / 2); g = 1j * lam; (a, b, c, d) = e; z, D = s.z, s.d
        # v3 = p + g(q-p) on edge d,  v2 = q + g(q-p) on edge c
        cr = lambda x, y: x.real * y.imag - x.imag * y.real
        m11, m12, r1 = cr((1 - g) * D[a], D[d]), cr(g * D[b], D[d]), -cr((1 - g) * z[a] + g * z[b] - z[d], D[d])
        m21, m22, r2 = cr(-g * D[a], D[c]), cr((1 + g) * D[b], D[c]), -cr(-g * z[a] + (1 + g) * z[b] - z[c], D[c])
        det_ = m11 * m22 - m12 * m21
        if det_ == 0: return None
        u, v = (r1 * m22 - r2 * m12) / det_, (m11 * r2 - m21 * r1) / det_
        p, q = z[a] + u * D[a], z[b] + v * D[b]; v3, v2 = p + g * (q - p), q + g * (q - p)
        return (u, v, ((v2 - z[c]) / D[c]).real, ((v3 - z[d]) / D[d]).real), abs(v2 - p) ** 2 / 4

    def act(s, e, t): f = [s.f[x] + y * s.cr[x] for x, y in zip(e, t)]; return f[1] - f[0] + f[3] - f[2]

    def follow(s, e, th, sgn, W, maxev=2000):
        """Follow the family from (edges e, theta) in the direction sgn until |theta - pi/2| >= W.  Returns (end: edge of the window, loop, lost or long; change of A, integral R^2 dtheta, events, folds, min R2, max R2)."""
        seen = set(); e = list(e); r = s.solve(e, th); t, R2 = r; A = s.act(e, t); tot = I = 0; folds = 0; mn = mx = R2; eps = 1e-9
        for ev in range(maxev):
            # largest step inside this 4-tuple of edges: scan, then bisect
            inside = lambda q: q is not None and all(-eps <= x <= 1 + eps for x in q[0])
            h = W / 64; cur = th; q = r; out = None
            while True:
                nx = cur + sgn * h; end = abs(nx - math.pi / 2) >= W
                if end: nx = math.pi / 2 + sgn * W
                y = s.solve(e, nx)
                if not inside(y): out = nx; break
                I += (nx - cur) * (q[1] + y[1] + 4 * s.solve(e, (nx + cur) / 2)[1]) / 6; cur, q = nx, y; mn, mx = min(mn, y[1]), max(mx, y[1])
                if end: break
            if out is None:
                tot += s.act(e, q[0]) - A; return "edge", tot, I, ev, folds, mn, mx
            a, b = cur, out
            for _ in range(60):
                c = (a + b) / 2; y = s.solve(e, c)
                if inside(y): a = c
                else: b = c
            y = s.solve(e, a); mdl = s.solve(e, (a + cur) / 2); I += (a - cur) * (q[1] + y[1] + 4 * mdl[1]) / 6; mn, mx = min(mn, y[1]), max(mx, y[1])
            tot += s.act(e, y[0]) - A; th = a
            # which vertex leaves?
            z = s.solve(e, b); dist = [max(-x, x - 1) for x in z[0]]; k = max(range(4), key=lambda i: dist[i]); up = z[0][k] > .5
            old = e[k]; e[k] = (old + (1 if up else -1)) % s.n
            # the family continues in the direction in which the switched vertex enters its new edge
            deep = {}
            for sg in (sgn, -sgn):
                y = s.solve(e, th + sg * 1e-6)
                if y is not None: deep[sg] = (y[0][k] if up else 1 - y[0][k]), y
            if not deep or max(deep[g][0] for g in deep) <= 0: return "lost", tot, I, ev, folds, mn, mx
            sg = max(deep, key=lambda g: deep[g][0]); folds += sg != sgn; sgn = sg
            key = (*e, sgn, round(th, 8))
            if key in seen: return "loop", tot, I, ev, folds, mn, mx          # a closed family inside the window
            seen.add(key)
            r = s.solve(e, th); A = s.act(e, r[0]); e = list(e)
        return "long", tot, I, maxev, folds, mn, mx


def spectrum(name, P, sample, W=.1, seed=2):
    r = finder(P); assert r["simple"]; T = Track(P); rng = random.Random(seed); ar = abs(T.area)
    S = [q for q in r["squares"]]; sides = sorted(q["side"] * T.sc for q in S); Rm = sides[-1] ** 2 / 2
    print("\n%s: %d edges, %d squares at pi/2, area %.4f (unit: largest |v|), R^2/area between %.2e and %.3f" % (name, len(P), len(S), ar, sides[0] ** 2 / 2 / ar, Rm / ar))
    cut = .1 * sides[-1]; groups = {"R <= R_max/10": [q for q in S if q["side"] * T.sc <= cut], "larger": [q for q in S if q["side"] * T.sc > cut]}
    allok = []; rows = {}
    for g, L in groups.items():
        out = []
        for q in rng.sample(L, min(sample, len(L))):
            e = q["edges"]; e = e if rng.random() < .5 else e[1:] + e[:1]; A = float(Poly(P).action(q))
            for sg in (1, -1):
                x = T.follow(e, math.pi / 2, sg, W)
                if x[0] != "lost":
                    d = x[1] - T.area * round((x[1] - x[2]) / T.area)
                    allok.append((abs(d - x[2]), abs(d) + abs(x[2]), x[3]))
                out.append((x[0], x[2] / ar, x[4], x[5], x[6]))
        rows[g] = out
        if out:
            c = lambda s: sum(o[0] == s for o in out); sl = [o[3] / ar for o in out] + [o[4] / ar for o in out]
            print("  %-14s %5d squares, %3d half families followed: %d reach the end of the window (%d without fold), %d are on closed families inside the window, %d not finished; slope/area in [%.1e, %.3f]; |change of A|/area <= %.4f"
                  % (g, len(L), len(out), c("edge"), sum(o[0] == "edge" and o[2] == 0 for o in out), c("loop"), c("lost") + c("long"), min(sl), max(sl), max(abs(o[1]) for o in out)), flush=True)
    A = sorted(x for q in groups["R <= R_max/10"] for a in [float(Poly(P).action(q))] for x in (a, 1 - a))
    if A: print("  actions of the small squares (both signs), as fractions of the area: %d values, %d of them farther than 0.02 from Z, largest gap in [0,1] %.3f" % (len(A), sum(.02 < x < .98 for x in A), max(b - a for a, b in zip([0] + A, A + [1]))))
    return allok, rows


def double_spiral(T, m=24, U=10 ** 8 / 1.7):
    """Double spiral r = t^(-1/4), arms at +-, from t = 1/2 to T, joined by a segment through the middle (slightly displaced), closed by an outer arc."""
    k = int((T - .5) * m); t = [.5 + (T - .5) * i / k for i in range(k + 1)]
    A = [x ** -.25 * cmath.exp(2j * math.pi * x) for x in t]; B = [-x for x in A]
    out = [1.6 * cmath.exp(2j * math.pi * (i + .5) / m) for i in range(m)]
    a0, b0 = cmath.phase(A[0]) % (2 * math.pi), cmath.phase(B[0]) % (2 * math.pi)        # arm + starts at angle pi, arm - at angle 0
    arc = [1.6 * cmath.exp(1j * (b0 - math.pi * i / (m // 2) * 1.0)) for i in range(m // 2 + 1)]
    z = A + [.07j * T ** -.25] + B[::-1] + arc
    return [(round(w.real * U), round(w.imag * U)) for w in z]


def poly_controls():
    res = []
    c = Track([(round(1e8 * math.cos(2 * math.pi * (k + .3) / 400)), round(1e8 * math.sin(2 * math.pi * (k + .3) / 400))) for k in range(400)])
    P = [(round(1e8 * math.cos(2 * math.pi * (k + .3) / 301)), round(.6e8 * math.sin(2 * math.pi * (k + .3) / 301))) for k in range(301)]
    r = finder(P); T = Track(P); x = T.follow(r["squares"][0]["edges"], math.pi / 2, 1, .1); sc = 1
    want = lambda th: (1 / (math.cos(th / 2) ** 2 + math.sin(th / 2) ** 2 / .36))              # rectangle with sides parallel to the axes
    ds = min(abs(x[1] - I) for I in (sum(want(math.pi / 2 + s * (.1 * (i + .5) / 1000)) * 1e-4 for i in range(1000)) for s in (1, -1)))
    check(len(r["squares"]) == 1 and x[0] == "edge" and abs(x[1] - x[2]) < 1e-9 and ds < 1e-3, "control ellipse polygon: one family, change of A %.6f, integral of R^2 %.6f, formula within %.0e" % (x[1], x[2], ds))


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    run_controls()
    if part in ("certified", "all"): certified()
    if part in ("spiral", "hybrid", "all"): poly_controls()
    ok = []
    if part in ("spiral", "all"):
        for T in (3, 6): ok += spectrum("double spiral cut at T = %d turns" % T, double_spiral(T), 60)[0]
    if part in ("hybrid", "all"):
        from exp4_ring import Ring
        for N in (1, 2, 4): ok += spectrum("pinching polygon with ring, %d turns" % N, Ring(.9, .01, N, Fr(1, 3), 48).polygon(), 60)[0]
    if ok:
        e = max(x[0] for x in ok); check(e < 1e-6, "%d half families: change of A = integral of R^2 dtheta, largest error %.1e (floating point)" % (len(ok), e))
    finish()
