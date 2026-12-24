"""s3b_direct: independent branch and bound for ONE arm near a curve that is not a circle: no inscribed square of any size (Arb, 160 bits).

It does not use the reduction of s3b_lib.py (no level sets, no expansions by hand, no scaled equations).  Only the formula of the arm x -> P(x) and
the localisation lemma (s3b_lib.Uniform.loc) are used: every square of the ring is
   small:    x_k = u + n_k + O(beta),      centred:  x_k = u + k/4 + n_k + O(beta),       n_k integers, beta = eta W/(4 pi r), r = smallest radius of curvature.
For every integer vector n (up to a common translation and renumbering of the vertices) and every closed interval X0 of x0:
 1. v3 = v0 + i (v1 - v0) is solved for (x1, x3), then the tangential part of v2 = v1 + v3 - v0 for x2; Krawczyk's operator over X0 and
    |x_k - x0 - n_k (- k/4)| <= 2 beta shows that there is exactly one solution for each x0 in X0, or none; it is analytic in x0;
 2. its Taylor polynomial at the midpoint and the coefficient of order K over all of X0 (ball arithmetic) enclose the normal defect D(x0) of v2;
 3. X0 is excluded if D has no zero there, otherwise it is cut in two.  n = (0,0,0,0), small: all chords between the x_k have directions
    within 2 beta 2 pi rho/r + ... of one another, but the sides v0v1, v0v3 are orthogonal (checked with a ball for P').
usage: python3 s3b_direct.py main N p [e q]     exclusion of all types for x0 in all of the arm; exit code 0 iff certified
       python3 s3b_direct.py part N p e q i m   only the types with number = i modulo m (to split long runs)
       python3 s3b_direct.py controls           the exclusion must refuse: constant gap (thm:parallel), q inside [min kappa, max kappa]
                                                (prop:secondorder), homothetic turns (cor:homothetic); and there are certified squares there"""
import cmath, itertools, math, random, sys, time
from s3b_lib import *
from flint import arb_mat

PREC = 160


class SupportArm:
    """tau = p x + q p^2 x^2/2, inner parallel curves.  rot: the plane is turned by -rot (only to keep balls small)"""
    def __init__(s, e, q, p): s.par = Q(e), Q(q), Q(p); s.e, s.q, s.p = map(arb, s.par); s.fl = [float(x) for x in s.par]; s.rot = Z; s.name = "Gamma_e: e = %s q = %s p = %s" % (e, q, p)
    def __call__(s, x):
        """x: arb_series -> (re, im)"""
        th = 2 * PI() * x; si, co = (th - s.rot).sin_cos(); s4, c4 = (4 * th).sin_cos(); px = s.p * x
        a = 1 - s.e / 15 * c4 - px * (1 + s.q * px / 2); b = 4 * s.e / 15 * s4
        return a * co - b * si, a * si + b * co
    def num(s, x):
        """floating point: P, P'"""
        e, q, p = s.fl; t = 2 * math.pi * x; E = cmath.exp(1j * t); r = 1 + e * math.cos(4 * t); ta = p * x * (1 + q * p * x / 2)
        return (1 - e / 15 * math.cos(4 * t) - ta + 4j * e / 15 * math.sin(4 * t)) * E, ((r - ta) * 2j * math.pi - p * (1 + q * p * x)) * E


class HomotheticArm:
    """(1 - p x) X(x)"""
    def __init__(s, e, p): s.par = Q(e), Q(p); s.e, s.p = map(arb, s.par); s.fl = [float(x) for x in s.par]; s.rot = Z; s.name = "homothetic turns of Gamma_e: e = %s p = %s" % (e, p)
    def __call__(s, x):
        th = 2 * PI() * x; si, co = (th - s.rot).sin_cos(); s4, c4 = (4 * th).sin_cos(); f = 1 - s.p * x
        a = f * (1 - s.e / 15 * c4); b = f * 4 * s.e / 15 * s4
        return a * co - b * si, a * si + b * co
    def num(s, x):
        e, p = s.fl; t = 2 * math.pi * x; E = cmath.exp(1j * t); X = (1 - e / 15 * math.cos(4 * t) + 4j * e / 15 * math.sin(4 * t)) * E
        return (1 - p * x) * X, (1 - p * x) * (1 + e * math.cos(4 * t)) * 2j * math.pi * E - p * X


class Direct:
    def __init__(s, arm, N, W, e, wmin=2e-5):
        s.arm, s.N, s.wmin = arm, N, wmin; U = Uniform(e, 0, Q(W), 1, verbose=False)
        if not U.loc(): raise SystemExit("localisation failed %s" % U.msg)
        rm = 1 - arb(Q(e)) - arb(Q(W)) - 2 * U.dmax        # radius of curvature on the balls
        # foot angle: psi' = cos(w - psi)/r, so |psi| <= (delta |cos w| + delta |psi|)/rm, delta |cos w| <= eta W/2
        s.beta = arb((U.eta * arb(Q(W)) / 2 / (rm - U.dmax) / (2 * PI())).upper()); s.B = 2 * s.beta * arb("1.001"); s.left = []; s.boxes = 0; s.maxdep = 0; s.minD = {}

    def P0(s, x):
        a = s.arm(ser([x, arb(1)])); a = [coef(c, 1) for c in a]; return a[0][0], a[1][0], a[0][1], a[1][1]

    # ---------- one box
    def solve_mid(s, x0, g):
        """approximate solution (x0, x1, x2, x3), not rigorous: Newton in floating point, then in 160 bits"""
        f = s.arm.num; u = float(x0); y = [u + float(t) for t in g]; v0 = f(u)[0]
        for _ in range(6):
            (v1, d1), (v3, d3) = f(y[1]), f(y[3]); r = v0 + 1j * (v1 - v0) - v3; A, B = 1j * d1, -d3; det = A.real * B.imag - A.imag * B.real
            y[1] -= (r.real * B.imag - r.imag * B.real) / det; y[3] -= (A.real * r.imag - A.imag * r.real) / det
        for _ in range(6):
            w, d = f(y[2]); y[2] += ((f(y[1])[0] + f(y[3])[0] - v0 - w) / d).real
        x = [x0] + [arb(t) for t in y[1:]]
        for _ in range(3):
            p = [s.P0(t) for t in x]; r = [p[0][0] - (p[1][1] - p[0][1]) - p[3][0], p[0][1] + (p[1][0] - p[0][0]) - p[3][1]]        # v0 + i(v1 - v0) - v3
            a, b, c, d = -p[1][3], -p[3][2], p[1][2], -p[3][3]; det = a * d - b * c
            x[1] = (x[1] - (d * r[0] - b * r[1]) / det).mid(); x[3] = (x[3] - (a * r[1] - c * r[0]) / det).mid()
            v = (p[1][0] + p[3][0] - p[0][0], p[1][1] + p[3][1] - p[0][1]); n = p[2]
            x[2] = (x[2] + ((v[0] - n[0]) * n[2] + (v[1] - n[1]) * n[3]) / (n[2] ** 2 + n[3] ** 2)).mid()
        return x

    def box(s, g, lo, hi, K):
        """True: no square with x0 in [lo, hi] and |x_k - x0 - g_k| <= 2 beta; None: undecided.  Unknowns: the offsets y_k = x_k - x0"""
        x0 = ((lo + hi) / 2).mid(); X0 = box(lo, hi); rad = arb(((hi - lo) / 2).upper()) * arb("1.0000001"); dX = box(-rad, rad)
        s.arm.rot = 2 * PI() * x0; s.arm.rot = s.arm.rot.mid(); xm = s.solve_mid(x0, g); ym = [t - x0 for t in xm]
        Y = [Z] + [g[k] + box(-s.B, s.B) for k in (1, 2, 3)]; c = [s.P0(t) for t in xm]
        a, b, cc, d = [t.mid() for t in (-c[1][3], -c[3][2], c[1][2], -c[3][3])]; det = a * d - b * cc
        if det.contains(0): return None
        C = [[d / det, -b / det], [-cc / det, a / det]]; e = [s.P0(X0 + t) for t in ym]
        r = [c[0][0] - (c[1][1] - c[0][1]) - c[3][0], c[0][1] + (c[1][0] - c[0][0]) - c[3][1]]                                 # g(ym; x0)
        r = [r[0] + (e[0][2] - (e[1][3] - e[0][3]) - e[3][2]) * dX, r[1] + (e[0][3] + (e[1][2] - e[0][2]) - e[3][3]) * dX]     # g(ym; X0), mean value form
        def kra(Y):                                              # Krawczyk's operator: all solutions in the box Y are in kra(Y)
            p = [s.P0(X0 + t) for t in Y]; J = [[-p[1][3], -p[3][2]], [p[1][2], -p[3][3]]]; dl = [Y[1] - ym[1], Y[3] - ym[3]]; new = []
            for i in (0, 1):
                E = [arb(int(i == j)) - C[i][0] * J[0][j] - C[i][1] * J[1][j] for j in (0, 1)]
                new.append([ym[1], ym[3]][i] - C[i][0] * r[0] - C[i][1] * r[1] + E[0] * dl[0] + E[1] * dl[1])
            return new
        for it in range(8):                                      # shrink the a priori box; no solution is lost
            new = kra(Y); w = float(Y[1].rad())
            if not (new[0].overlaps(Y[1]) and new[1].overlaps(Y[3])): return True
            Y[1], Y[3] = new[0].intersection(Y[1]).union(ym[1]), new[1].intersection(Y[3]).union(ym[3])                        # hull with ym: mean value theorem
            if float(Y[1].rad()) > .9 * w: break
        for k in (1, 3): Y[k] = Y[k] + box(-1, 1) * (Y[k].rad() / 2 + arb("1e-20"))                                            # a little larger
        new = kra(Y)
        if not (Y[1].contains_interior(new[0]) and Y[3].contains_interior(new[1])): return None                                  # existence, uniqueness
        Y[1], Y[3] = new[0].intersection(Y[1]).union(ym[1]), new[1].intersection(Y[3]).union(ym[3])
        T = (c[2][2], c[2][3]); m2 = (T[0] ** 2 + T[1] ** 2).sqrt(); T = ((T[0] / m2).mid(), (T[1] / m2).mid())        # fixed directions
        dot = lambda u: u[0] * T[0] + u[1] * T[1]
        p = [s.P0(X0 + t) for t in Y]; h = dot((c[1][0] + c[3][0] - c[0][0] - c[2][0], c[1][1] + c[3][1] - c[0][1] - c[2][1]))
        h = h + dot((e[1][2] + e[3][2] - e[0][2] - e[2][2], e[1][3] + e[3][3] - e[0][3] - e[2][3])) * dX                       # at (ym; X0)
        h = h + dot((p[1][2], p[1][3])) * (Y[1] - ym[1]) + dot((p[3][2], p[3][3])) * (Y[3] - ym[3])                            # and for y1, y3 in the boxes
        for it in range(4):
            der = dot(s.P0(X0 + Y[2])[2:])
            if der.contains(0): return None
            new = ym[2] + h / der                                                                                             # interval Newton
            if not new.overlaps(Y[2]): return True
            if it == 3 and not Y[2].contains_interior(new): return None
            Y[2] = new.intersection(Y[2]).union(ym[2])
            if it == 2: Y[2] = Y[2] + box(-1, 1) * (Y[2].rad() / 2 + arb("1e-20"))
        # So for each x0 in X0 there is exactly one solution in the box, analytic in x0.  Tiny balls with the solution for the midpoint:
        r = [c[0][0] - (c[1][1] - c[0][1]) - c[3][0], c[0][1] + (c[1][0] - c[0][0]) - c[3][1]]
        J = [[-p[1][3], -p[3][2]], [p[1][2], -p[3][3]]]; det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
        if det.contains(0): return None
        y1 = xm[1] - (J[1][1] * r[0] - J[0][1] * r[1]) / det; y3 = xm[3] - (J[0][0] * r[1] - J[1][0] * r[0]) / det
        a, b = s.P0(y1), s.P0(y3); y2 = xm[2] + dot((a[0] + b[0] - c[0][0] - c[2][0], a[1] + b[1] - c[0][1] - c[2][1])) / der
        Dm = s.defect([x0, y1, y2, y3], T, K); Db = s.defect([X0 + t for t in Y], T, K); n = 4 if K < 6 else 8; s.last = (x0, rad, T, Dm, Db[K])
        for i in range(n):
            t = box(rad * (2 * i - n) / n, rad * (2 * i + 2 - n) / n); r = Db[K]
            for k in range(K - 1, -1, -1): r = r * t + Dm[k]
            if r.contains(0): return None
            y = float(abs(r).lower()); s.minD[s.key] = min(y, s.minD.get(s.key, 9))
        return True

    def defect(s, x, T, K):
        """Taylor coefficients 0..K of the normal defect of v2 along the solution curves through the points of the box x (balls that contain a solution)"""
        cap = ctx.cap; X0, X1, X2, X3 = [x[0], arb(1)], [x[1]], [x[2]], [x[3]]
        p = [s.P0(t) for t in x]; a, b, c, d = -p[1][3], -p[3][2], p[1][2], -p[3][3]; det = a * d - b * c; der = p[2][2] * T[0] + p[2][3] * T[1]
        co = lambda f, k: (f.coeffs() + [Z] * (k + 1))[k]
        for k in range(1, K + 1):                                # the coefficient of order k from the equations with the terms of lower order
            ctx.cap = k + 1; V0, V1, V3 = s.arm(ser(X0)), s.arm(ser(X1)), s.arm(ser(X3))
            r0 = co(V0[0], k) - co(V1[1], k) + co(V0[1], k) - co(V3[0], k); r1 = co(V0[1], k) + co(V1[0], k) - co(V0[0], k) - co(V3[1], k)
            X1.append(-(d * r0 - b * r1) / det); X3.append(-(a * r1 - c * r0) / det)
        V0, V1, V3 = s.arm(ser(X0)), s.arm(ser(X1)), s.arm(ser(X3)); v = (V1[0] + V3[0] - V0[0], V1[1] + V3[1] - V0[1])
        for k in range(1, K + 1):
            ctx.cap = k + 1; w = s.arm(ser(X2)); X2.append(((co(v[0], k) - co(w[0], k)) * T[0] + (co(v[1], k) - co(w[1], k)) * T[1]) / der)
        w = s.arm(ser(X2)); D = coef((v[1] - w[1]) * T[0] - (v[0] - w[0]) * T[1], K); ctx.cap = cap; return D

    @staticmethod
    def order(kind, n):
        """Taylor order: small defects need more"""
        if kind == "centred" or n[0] - n[1] + n[2] - n[3]: return 3
        return 5 if abs(n[2] - n[0]) != abs(n[3] - n[1]) else 9

    # ---------- types
    def types(s):
        N = s.N; seen = set(); out = []
        for kind in ("small", "centred"):
            for m in itertools.product(range(-N, N + 1), repeat=3):
                n = (0,) + m
                if max(n) - min(n) > N: continue
                if kind == "small" and m == (0, 0, 0): continue
                rot = [n]
                for _ in range(3):
                    a = rot[-1]; rot.append((a[1], a[2], a[3], a[0] - (1 if kind == "centred" else 0)))
                c = min(tuple(x - r[0] for x in r) for r in rot)
                if (kind, c) not in seen: seen.add((kind, c)); out.append((kind, c))
        return out

    def run(s, types=None, w0=1 / 64, keep=1):
        """keep: number of undecided boxes that are recorded for each type before it is given up"""
        ok = True
        for kind, n in types if types is not None else s.types():
            g = [arb(n[k]) + (arb(k) / 4 if kind == "centred" else 0) for k in range(4)]; fl = [float(x) for x in g]; s.key = (kind, n)
            m = 2 * float(s.beta) + 1e-9; lo, hi = -min(fl) - m, s.N - max(fl) + m
            if hi < lo: continue
            c = max(1, int((hi - lo) / w0 + 1)); st = [(arb(lo + (hi - lo) * i / c), arb(lo + (hi - lo) * (i + 1) / c), 0) for i in range(c)]; bad = 0
            while st:
                a, b, dep = st.pop(); s.boxes += 1; s.maxdep = max(s.maxdep, dep)
                if s.box(g, a, b, s.order(kind, n)): continue
                if float(b - a) < s.wmin:
                    s.left.append((kind, n, float(a))); ok = False; bad += 1
                    if bad >= keep: break
                    continue
                x = ((a + b) / 2).mid(); st += [(a, x, dep + 1), (x, b, dep + 1)]
        return ok and s.same_turn()

    def same_turn(s):
        """n = 0, small: directions of P' over any interval of length 4 beta stay within 45 degrees of one direction"""
        n = int(s.N * 128) + 1
        s.arm.rot = Z
        for i in range(n):
            X = box(arb(i) / 128 - 2 * s.beta, arb(i + 1) / 128 + 2 * s.beta); c = s.P0(arb(2 * i + 1) / 256); d = s.P0(X)
            u, v = d[2] * c[2] + d[3] * c[3], d[3] * c[2] - d[2] * c[3]
            if not (bool(u > 0) and bool(abs(v) < u)): return False
        return True


def certified_square(arm, N, x):
    """Krawczyk test of round 7 for a square near x; all vertices strictly inside the arm"""
    def f(t): a = arm(ser([t, arb(1)])); a = [coef(c, 1) for c in a]; return a[0][0], a[1][0], a[0][1], a[1][1]
    z = certify([f] * 4, x, rads=(1e-7, 1e-9, 1e-11, 1e-13, 1e-15, 1e-18, 1e-21, 1e-25), cap=.02)
    if z is None: return None
    q, r = z
    if not all(bool(t - arb(r) > 0) and bool(t + arb(r) < N) for t in q): return None
    v = [f(t) for t in q]; side = ((v[0][0] - v[1][0]) ** 2 + (v[0][1] - v[1][1]) ** 2).sqrt()
    return ([round(float(t), 6) for t in q], float(side), r) if bool(side > arb("1e-7")) else None


def do_main(N, p, e, q, i=0, m=1):
    ctx.prec = PREC; N = int(N); t0 = time.time(); arm = SupportArm(e, q, p); x = Q(p) * N; W = x + Q(q) * x * x / 2
    W = max(W, x) if Q(q) < 0 else W
    D = Direct(arm, N, W, e); T = D.types(); mine = T[int(i)::int(m)]; r = D.run(mine); s = {}
    for (kind, n), y in D.minD.items():
        S = n[0] - n[1] + n[2] - n[3]; a, b = abs(n[2] - n[0]), abs(n[3] - n[1])
        c = "centred" if kind == "centred" else "small S!=0" if S else "small |a|!=|b|" if a != b else "two levels"; s[c] = min(s.get(c, 9), y)
    print("%s, N = %d turns, W = %.5f, pN^2 = %.4f, types %d of %d (part %s/%s): %s; boxes %d, depth %d, %.0f s; smallest |D| by class: %s; unresolved %s"
          % (arm.name, N, float(W), float(Q(p) * N * N), len(mine), len(T), i, m, "NO SQUARE" if r else "NOT CERTIFIED", D.boxes, D.maxdep, time.time() - t0,
             {k: "%.2e" % v for k, v in s.items()}, D.left[:4]), flush=True)
    return r


def selftest(count=60):
    """the Taylor enclosure of D contains the value at random x0, computed there by Newton's method"""
    rng = random.Random(3); arm = SupportArm("0.3", "-1/2", "1/60"); D = Direct(arm, 3, "1/20", "0.3"); D.key = 0; T = D.types(); good = 0
    while good < count:
        kind, n = rng.choice(T); g = [arb(n[k]) + (arb(k) / 4 if kind == "centred" else 0) for k in range(4)]; K = D.order(kind, n); a = arb(rng.random() * 3)
        if D.box(g, a, a + arb(1) / 256, K) is not True: continue
        x0, rad, dr, Dm, R = D.last; t = arb(rng.uniform(-1, 1)) * rad.mid(); x = D.solve_mid((x0 + t).mid(), g); t = x[0] - x0
        for _ in range(8):                                       # x2 with the fixed direction of the enclosure
            q = [D.P0(y) for y in x]; w = [q[1][i] + q[3][i] - q[0][i] - q[2][i] for i in (0, 1)]; x[2] = (x[2] + (w[0] * dr[0] + w[1] * dr[1]) / (q[2][2] * dr[0] + q[2][3] * dr[1])).mid()
        v = [arm(ser([y])) for y in x]; v = [(coef(p, 0)[0], coef(q, 0)[0]) for p, q in v]; w = [v[1][i] + v[3][i] - v[0][i] - v[2][i] for i in (0, 1)]
        d = w[1] * dr[0] - w[0] * dr[1]; r = R
        for k in range(K - 1, -1, -1): r = r * t + Dm[k]
        if not (r.contains(d) or bool(abs(r - d).lower() < arb("1e-38"))) or not float(r.rad()) < abs(float(d)): return False
        good += 1
    return True


def do_controls():
    ok = controls(); ctx.prec = PREC; c = selftest(); ok &= c; print("control: Taylor enclosures of the defect against direct solutions at 60 random places:", c, flush=True)
    for arm, N, W, types, want in (
            (SupportArm("0.3", 0, "1/200"), 3, "3/200", [("small", (0, 0, 1, 1)), ("small", (0, 0, 2, 2)), ("small", (0, 0, 3, 3))], "constant gap, thm:parallel"),
            (SupportArm("0.3", 1, "1/200"), 3, "31/2000", [("small", (0, 1, 2, 1)), ("small", (0, 1, 3, 2))], "q = 1 inside [min kappa, max kappa], prop:secondorder"),
            (HomotheticArm("0.3", "1/200"), 3, "33/2000", [("small", (0, 0, 1, 1))], "homothetic turns, cor:homothetic")):
        D = Direct(arm, N, W, "0.3", wmin=1e-4); T = [min(tuple(x - r[0] for x in r) for r in [n[k:] + n[:k] for k in range(4)]) for _, n in types]
        r = D.run([("small", n) for n in T], keep=40); z = None
        for kind, n, x in D.left:
            g = [arb(t) for t in n]; z = z or certified_square(arm, N, D.solve_mid(arb(x), g))
        c = not r and z is not None; ok &= c
        print("control (%s): exclusion refuses: %s (%d boxes, first %s); certified square there: %s  %s" % (want, not r, len(D.left), D.left[:1], z, c), flush=True)
    return ok


if __name__ == "__main__":
    a = sys.argv[1:] or ["controls"]
    if a[0] == "controls": finish(do_controls())
    if a[0] == "main": finish(do_main(a[1], a[2], *(a[3:5] if len(a) > 4 else ("3/10", "-1/2"))))
    if a[0] == "part": finish(do_main(a[1], a[2], a[3], a[4], a[5], a[6]))
