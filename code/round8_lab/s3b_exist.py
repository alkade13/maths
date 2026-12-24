"""s3b_exist: which squares appear on the arms of s3b_lib.py when lam0 = W^2/p grows?  (Gamma_e with fourfold symmetry, gaps growing by q p^2)

mode scan     FLOATING POINT: all types of squares (all turn patterns, small and centred) of an arm with N = 8 and 12 turns; for lam = p N^2 in a grid the
              types with a sign change of the defect.  Nothing below the threshold, then the first type is reported; it is the two-level type
              (0,0,j,j), j near N, if |q| is small, and the centred type with alternating sum 1/2 if kappa - q is large.
mode certify  CERTIFIED (Krawczyk, Arb): squares just above the thresholds, N = 8, 12, 40, 100
mode other    FLOATING POINT + certified squares: the same for other turns: homothetic turns, constant gap (q = 0), q inside [min kappa, max kappa];
              here squares exist for every lam > 0
controls: circle with q = 0: first square near lam = 2 (thm:phase), circle with q = kappa = 1 (Fermat's law up to third order): nothing up to pN^2 = 3."""
import sys, time
import numpy as np
from s3b_direct import *


class Num:
    """vectorised floating point arm; kind 'support' or 'homothetic'"""
    def __init__(s, e, q, p, kind="support"): s.e, s.q, s.p, s.kind = float(Q(e)), float(Q(q)), float(p), kind
    def __call__(s, x):
        t = 2 * np.pi * x; E = np.exp(1j * t); c, d = np.cos(4 * t), np.sin(4 * t); X = 1 - s.e / 15 * c + 4j * s.e / 15 * d; r = 1 + s.e * c
        if s.kind == "homothetic": f = 1 - s.p * x; return f * X * E, (f * r * 2j * np.pi - s.p * X) * E
        ta = s.p * x * (1 + s.q * s.p * x / 2); return (X - ta) * E, ((r - ta) * 2j * np.pi - s.p * (1 + s.q * s.p * x)) * E
    def family(s, g, u):
        """x1, x2, x3 and the normal defect of v2 for x0 = u"""
        v0 = s(u)[0]; a, b, c = u + g[1], u + g[3], u + g[2]
        for _ in range(9):
            (v1, d1), (v3, d3) = s(a), s(b); r = v0 + 1j * (v1 - v0) - v3; A, B = 1j * d1, -d3; det = A.real * B.imag - A.imag * B.real
            a = a - (r.real * B.imag - r.imag * B.real) / det; b = b - (A.real * r.imag - A.imag * r.real) / det
        v2 = s(a)[0] + s(b)[0] - v0
        for _ in range(9): w, d = s(c); c = c + ((v2 - w) / d).real
        w, d = s(c); return a, c, b, ((v2 - w) / (1j * d / abs(d))).real


def typelist(N):
    """as Direct.types, vectorised over nothing: canonical integer vectors, with offsets"""
    D = Direct.__new__(Direct); D.N = N; return [(k, n, [n[i] + (i / 4 if k == "centred" else 0) for i in range(4)]) for k, n in Direct.types(D)]


def scan(arm, N, T, per=48, only=None):
    """[(type, x0 of a sign change)]"""
    hit = []
    for kind, n, g in T:
        lo, hi = -min(g), N - max(g)
        if hi < lo + 1e-9: continue
        u = np.linspace(lo + 1e-7, hi - 1e-7, max(9, int((hi - lo) * per) + 2)); a, c, b, D = arm.family(g, u)
        ok = np.isfinite(D) & (a >= 0) & (b >= 0) & (c >= 0) & (a <= N) & (b <= N) & (c <= N) & (abs(a - u - g[1]) < .1) & (abs(b - u - g[3]) < .1) & (abs(c - u - g[2]) < .1)
        k = np.nonzero(ok[1:] & ok[:-1] & (D[1:] * D[:-1] < 0))[0]
        if len(k): hit.append((kind, n, float(u[k[0]] - D[k[0]] * (u[k[0] + 1] - u[k[0]]) / (D[k[0] + 1] - D[k[0]]))))
    return hit


def describe(kind, n):
    S = n[0] - n[1] + n[2] - n[3]; a, b = abs(n[2] - n[0]), abs(n[3] - n[1])
    return "centred" if kind == "centred" else "small, S != 0" if S else "two levels, j = %d" % a if a == b else "small, |a|, |b| = %d, %d" % (a, b)


def do_scan():
    ok = True
    # last entry: up to which fraction of the leading order law there must be no square.  For q = 2 and N = 8, 12 the ring is not thin (W = 0.09 ... 0.14):
    # the ratio (g_{i+1} - g_i)/g_i^2 = q/(1 + 2 q t) falls into the range of the curvature 1/(rho - t), so squares as in prop:secondorder come early.
    for e, q, Ns, frac in (("0", "0", (8,), .8), ("0", "1", (8,), 9), ("0.3", "-0.5", (8, 12), .8), ("0.3", "0.5", (8,), .8), ("0.3", "2", (8, 12), .3), ("0.03", "-1", (8,), .8), ("0.03", "2", (8,), .6)):
        for N in Ns:
            T = typelist(N); a = min(law(e, q)) if e != "0" else 2; t0 = time.time(); first = None; free = []; tb = N * N
            if e == "0": grid = [.5, 1, 1.5, 1.9, 2.05, 2.4, 2.7, 3] if q == "0" else [1, 2, 3]
            else: grid = [a * f for f in (.05, .3, .6, .85, 1, 1.15, 1.3, 1.5, 1.8, 2.2)]
            for lam in grid:
                p = lam / tb; W = lam / N * (1 + float(Q(q)) * lam / N / 2)
                h = scan(Num(e, q, p), N, T)
                if h: first = (lam, W * W / p, sorted({describe(k, n) for k, n, _ in h}), h[0]); break
                free.append(round(lam, 3))
            print("e = %s q = %s N = %d (%d types): no sign change for pN^2 = %s; first squares at pN^2 = %s; law %.3f   (%.0f s)" % (
                e, q, N, len(T), free, first and "%.3f (W^2/p = %.3f): %s, e.g. %s" % (*first[:2], first[2][:4], first[3]), a, time.time() - t0), flush=True)
            ok &= (first is None) if (e, q) == ("0", "1") else first is not None and first[1] > frac * a and len(free) >= 2
    return ok


def hunt(e, q, N, lams, T, kind="support"):
    """first lam of the list for which one of the types T has a certified square"""
    for lam in lams:
        p = Q("%.12f" % (lam / N ** 2)); A = Num(e, q, float(p), kind); arm = SupportArm(e, q, p) if kind == "support" else HomotheticArm(e, p)
        for k, n, u in scan(A, N, T, per=96):
            g = [n[i] + (i / 4 if k == "centred" else 0) for i in range(4)]; a, c, b, _ = A.family(g, np.array([u])); z = certified_square(arm, N, [u, float(a[0]), float(c[0]), float(b[0])])
            if z: return lam, describe(k, n), n, z
    return None


def do_certify():
    ctx.prec = 256; ok = True; fr = (.9, 1, 1.03, 1.06, 1.1, 1.2, 1.35, 1.6, 2)
    for e, q in (("0.3", "-0.5"), ("0.3", "0.5"), ("0.03", "0.02"), ("0.3", "2"), ("0.03", "-1")):
        two, cen = law(e, q)
        for N in (8, 12, 40, 100):
            if two < cen: T = [("small", (0, 0, j, j), (0, 0, j, j)) for j in range(max(1, N - 3), N)] + [("small", (0, 0, -j, -j), (0, 0, -j, -j)) for j in range(max(1, N - 3), N)]
            else:                                                 # alternating sum +-1/2, v0 on the outer end, v2 on the inner end, v1, v3 half way
                T = []
                for m in range(N - 3, N):
                    for x in range(m // 2 - 2, m // 2 + 3):
                        for y in (m - x, m - x - 1, m - x + 1): n = (0, x, m, y); T.append(("centred", n, [n[i] + i / 4 for i in range(4)]))
            L = [min(two, cen) * f for f in fr]; r = hunt(e, q, N, L, T); ok &= r is not None
            print("e = %s q = %s N = %d: law %.4f (%s); first certified square at pN^2 = %s" % (e, q, N, min(two, cen), "two levels" if two < cen else "centred", r and "%.4f: %s, x = %s, side %.5g" % (r[0], r[1], r[3][0], r[3][1])), flush=True)
    return ok


def do_other():
    """start values: the side v0v1 is centred at the critical points th = k pi/4 of kappa^2 (constant gap) and of the distance H of the
    tangents from the centre (homothetic turns); for q = 1 where kappa = 1.  Newton's method and Krawczyk's test in 256 bits."""
    ctx.prec = 256; ok = True; N = 4
    for name, q, kind, types, places in (("constant gap", "0", "support", [(0, 0, 1, 1), (0, 0, 2, 2)], [k / 8 for k in range(8, 16)]),
                                         ("q = 1 inside [min kappa, max kappa]", "1", "support", [(0, 1, 2, 1)], [k / 16 for k in range(17, 32, 2)]),
                                         ("homothetic turns", "0", "homothetic", [(0, 0, 1, 1)], [k / 8 for k in range(8, 16)])):
        for n in types:
            found = []; last = None
            for l in ("1/10", "1/100", "1/1000", "1/10000"):
                p = Q(l) / N ** 2; arm = SupportArm("0.3", q, p) if kind == "support" else HomotheticArm("0.3", p); D = Direct(arm, N, Q(l) / N * (1 + Q(l)), "0.3"); hit = 0
                for u in places:
                    r = float(D.arm.num(u)[1].__abs__()); x0 = u - (float(p) * n[2] / r / 2 if n[1] == 0 else 0); z = certified_square(arm, N, D.solve_mid(arb(x0), [arb(t) for t in n]))
                    if z: hit += 1; last = z
                found.append((l, hit))
            g = all(h for _, h in found); ok &= g
            print("%s, e = 0.3, N = 4, type %s: number of certified squares near the %d predicted places for pN^2 = %s: %s  last: x = %s side %.3g" % (name, n, len(places), found, g, *(last or (0, 0, 0))[:2]), flush=True)
    return ok


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "certify"; ok = controls(); ctx.prec = PREC
    finish(dict(scan=do_scan, certify=do_certify, other=do_other)[m]() and ok)
