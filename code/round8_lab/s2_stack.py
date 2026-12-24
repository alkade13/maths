"""s2_stack: concentric two-armed rings (offset 1/2, constant speed) at radii R1 > R2 > R3, without connecting arcs.

FACT used: for a square v_k = m + i^k d and F_k = |v_k|^2:  F0 + F2 = F1 + F3,  |m|^2+|d|^2 = M := (F0+F1+F2+F3)/4,
4 m conj(d) = (F0-F2) + i (F1-F3); so  sqrt((F0-F2)^2 + (F1-F3)^2) = 4|m||d| <= 2M.                                     (**)
For two circles this forces two adjacent vertices on each circle and R1/R2 <= 1 + sqrt 2 = 2.41421.
python3 s2_stack.py exclude    certified (Arb): ratio 3 and 10 (and 2.5), two and three rings: no square with vertices in different rings,
                               whatever the curves in the rings are; largest relative width for which (**) excludes them; and no square
                               inside one ring (s2_lib), so the stack has no square at all                                      ~5 s
python3 s2_stack.py cross      ratio below 1 + sqrt 2: certified squares with two vertices in each ring; how many (float)       ~60 s
python3 s2_stack.py arcs       the arms leave the outer ring inwards (towards the next ring): certified squares on the connecting arcs ~40 s
CONTROLS: circle, ellipse, 42-gon; ratio 2 must not be excluded; two circles with ratio 2 have the squares predicted by (**)."""
import sys, time
import numpy as np
from s2_lib import *


def excluded(ratio, om, rings, verbose=False):
    """True if (**) excludes every pattern of rings that is not constant.  Ring i = [q^-i (1 - om), q^-i]"""
    q, om = arb(fq(Fr(ratio))), arb(fq(Fr(om))); F = [box((1 - om) ** 2 / q ** (2 * i), 1 / q ** (2 * i)) for i in range(rings)]
    for pat in itertools.product(range(rings), repeat=4):
        if len(set(pat)) == 1: continue
        # translate F0 + F2 = F1 + F3 and (**), subdividing the four intervals adaptively
        st = [[F[i] for i in pat]]; n = 0
        while st:
            f = st.pop(); n += 1
            if not (f[0] + f[2] - f[1] - f[3]).contains(0): continue
            a, b = f[0] - f[2], f[1] - f[3]
            if bool((a * a + b * b).sqrt() > (f[0] + f[1] + f[2] + f[3]) / 2) if not (a * a + b * b).contains(0) else False: continue
            if n > 3000: return False
            k = max(range(4), key=lambda i: float(f[i].rad())); l, u = f[k].lower(), f[k].upper(); m = ((l + u) / 2).mid()
            if float(f[k].rad()) < 1e-6: return False
            st += [f[:k] + [box(l, m)] + f[k + 1:], f[:k] + [box(m, u)] + f[k + 1:]]
    return True


def mode_exclude():
    ok = True
    for q in ("5/2", "3", "10"):
        for rings in (2, 3):
            lo, hi = 0, 1000                                          # largest om = n/1000 that is excluded (monotone)
            while hi - lo > 1:
                m = (lo + hi) // 2
                if excluded(q, Fr(m, 1000), rings): lo = m
                else: hi = m
            ok &= lo > 0 and excluded(q, Fr(lo, 1000), rings)
            print("ratio %s, %d rings: no square with vertices in different rings if w_i/R_i <= %.3f (certified; fails at %.3f)" % (q, rings, lo / 1000, hi / 1000), flush=True)
    for q in ("241/100", "2", "3/2"):
        r = excluded(q, "1/1000", 2); print("control: ratio %s is not excluded by (**):" % q, not r); ok &= not r
    r = excluded("121/50", "1/10000", 3); print("ratio 2.42 > 1 + sqrt 2, w_i/R_i <= 1e-4, 3 rings: excluded:", r); ok &= r
    for N, l in ((8, "0.05"), (8, "0.5"), (12, "0.5")):
        r = Rings(Q(l) / N ** 2, Q(l) / N ** 2, N, "1/2").run(); ok &= r
        print("each ring alone (scale invariant), N = %d, lam = %s, w/R = %.4f: no square: %s ==> stacks with ratio 3 or 10 have NO square at all" % (N, l, float(Q(l)) / N, r), flush=True)
    return ok


def arm2(R, p, s):
    """arm sigma = s of the ring with outer radius R and pitch p"""
    g = ring_arm(p / R, s, Fr(1, 2)); R = arb(R)
    return lambda t: tuple(R * x for x in g(t))


def cross_squares(q, N, lam, lam2=None, J=9):
    """float: squares with v0, v1 in ring 1 (R = 1) and v2, v3 in ring 2 (R = 1/q); sign changes of E in J for all levels"""
    p1 = float(lam) / N ** 2; p2 = float(lam2 or lam) / N ** 2 / q; r = np.arange(0, 2 * N) * .5; out = []
    F = [lambda t: (1 - p1 * t) ** 2] * 2 + [lambda t: (1 / q - p2 * t) ** 2] * 2
    n = np.stack([x.ravel() for x in np.meshgrid(r, r, r, r, indexing="ij")], 1)
    for kind in ("centred", "small"):
        c = np.array([k / 4 if kind == "centred" else 0. for k in range(4)]); ph = np.array([(1j) ** (k if kind == "small" else -k) for k in range(4)])
        # base angles for the two circles, integer parts so that tau_k = J + c_k + b_k + n_k lies in [0,N]
        def ev(j, n):
            b = np.zeros((len(n), 4))
            for _ in range(50):
                t = j[:, None] + c + b + n; f = np.stack([F[k](t[:, k]) for k in range(4)], 1); s = f @ np.array([1, -1, 1, -1.]); y = f - s[:, None] / 4 * np.array([1, -1, 1, -1.])
                W = ((y[:, 0] - y[:, 2]) + 1j * (y[:, 1] - y[:, 3]) * (-1 if kind == "small" else 1)) / 4; S = y.mean(1); D = S * S - 4 * abs(W) ** 2
                if D.max() < 0: return None, None
                w = W / ((S + np.sqrt(np.maximum(D, 0))) / 2); b = np.angle(1 + w[:, None] * ph) / (2 * np.pi)
            return s, np.where((D > 0)[:, None], t, np.nan)
        g = np.linspace(-.5, .5, J); prev = None
        for j in g:
            s, t = ev(np.full(len(n), j), n)
            if s is None: break
            if prev is not None:
                hit = np.nonzero((prev[0] * s < 0) & (np.minimum(prev[1], t).min(1) > 0) & (np.maximum(prev[1], t).max(1) < N))[0]
                for i in hit: l = prev[0][i] / (prev[0][i] - s[i]); out.append((kind, n[i], (prev[1][i] + l * (t[i] - prev[1][i])).tolist()))
            prev = s, t
    return out, p1, p2


def two_circles(q):
    """for circles 1 and 1/q: (kind, x1, x2): turns from v0 to v1 (outer circle) and from v2 to v3 (inner circle), modulo 1; float"""
    r = 1 / q; M = (1 + r * r) / 2; W = (1 - r * r) * (1 + 1j) / 4; out = []; disc = M * M - 4 * abs(W) ** 2
    if disc < 0: return out
    for kind in ("centred", "small"):
        w = (W.conjugate() if kind == "small" else W) / ((M + disc ** .5) / 2)
        v = [1 + (1j) ** (k if kind == "small" else -k) * w for k in range(4)]; a = [np.angle(x) / (2 * np.pi) + (k / 4 if kind == "centred" else 0) for k, x in enumerate(v)]
        out.append((kind, a[1] - a[0], a[3] - a[2]))
    return out


def mode_cross():
    ok = True; tot = 0
    print("leading order: squares need x1 + x2/q^2 = O(lam), x1 = phi1 + n/2, x2 = phi2 + m/2 (|x| <= N): the smallest |x1 + x2/q^2| for N = 8")
    for q in (1.2, 1.5, 2, 2.4):
        r = []
        for kind, a, b in two_circles(q):
            x = [a + n / 2 for n in range(-18, 19) if abs(a + n / 2) <= 8]; y = [b + n / 2 for n in range(-18, 19) if abs(b + n / 2) <= 8]
            r.append((kind, round(min(abs(u + v / q ** 2) for u in x for v in y), 5)))
        print("   ratio", q, r)
    for q, N, l in (("2.4", 8, "0.5"), ("2.4", 8, "1.5"), ("2", 8, "0.1"), ("2", 8, "0.5"), ("2", 8, "1.5"), ("1.5", 8, "0.1"), ("1.5", 8, "0.5"), ("1.5", 8, "1.5"), ("1.2", 8, "0.1"), ("1.2", 8, "0.5")):
        items, p1, p2 = cross_squares(float(q), N, l); P1 = arb(Q(l)) / N ** 2; R2 = 1 / arb(Q(q)); P2 = P1 * R2; good = []; smp = items[:: max(1, len(items) // 25)]
        for kind, n, t in smp:
            sg = [int(round(2 * x)) % 2 for x in n]                 # angle = J + c_k + b_k = tau - sigma/2 modulo 1
            z = certify_inside([arm2(arb(1), P1, sg[0]), arm2(arb(1), P1, sg[1]), arm2(R2, P2, sg[2]), arm2(R2, P2, sg[3])], t, (0,) * 4, (N,) * 4)
            if z: good.append((kind, [round(float(x), 4) for x in z[0]]))
        print("ratio %s N = %d lam = %s in both rings: squares with two vertices in each ring: %d (floating point), certified %d of a sample of %d, e.g. %s"
              % (q, N, l, len(items), len(good), len(smp), good[:1]), flush=True)
        ok &= len(good) > 0 or not items; tot += len(good)
    return ok and tot > 0


def mode_arcs():
    import s2_hairpin as H
    ok = True; l = "0.5"
    for N in range(3, 9):
        p = Q(l) / N ** 2; cur = H.fourth_curves(N, float(p), 1.5, n=500, near="in"); rep = []
        for c in (Fr(0), Fr(1, 10), Fr(1, 2), Fr(4, 5), Fr(5, 4), Fr(2), Fr(-1, 2)):
            V = [(Fr(N), Fr(N)), (N + c * N, Fr(2 * N))]; rep.append((str(c), bool(H.meet(cur, N, p, V))))
        ok &= all(f for _, f in rep)
        print("N = %d lam = %s: arm 0 leaves the ring inwards on a spiral arc of slope dt/dy = c (the arm itself: c = 1), arm 1 stops: certified squares: %s" % (N, l, rep), flush=True)
    return ok


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "exclude"
    finish(controls() and dict(exclude=mode_exclude, cross=mode_cross, arcs=mode_arcs)[m]())
