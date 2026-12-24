"""s2_hairpin: two interleaved constant-speed arms (offset s0 = 1/2) joined to a hairpin inside and to two exits outside.

OBJECT.  rho = R - p tau, arm sigma at angle tau - sigma/2.  In the coordinates (t, y) of the annulus, z = (R - p y) e^{2 pi i t}, the
arms are y = t + sigma/2.  Radial hairpin J: arm 0 runs to tau = N + 1/2, arm 1 to tau = N, J is the radial segment between the ends.
Free hairpins: both arms end at tau = N; the hairpin is a polyline in (t, y) from (N, N) to (N -+ 1/2, N) with y > N in between.
Exits: rays (radial) or tangents at the outer ends.   lam = p N^2/R, R = 1.
python3 s2_hairpin.py radial     N = 3 ... 8: all squares with ONE vertex on J or on a ray and three on the arms, from the level vectors;
                                 every one is certified by Krawczyk's test (Arb, 128 bits)                                     ~40 s
python3 s2_hairpin.py shapes     N = 3 ... 8: U-shaped, slanted, spiral and random hairpins, and tangential exits: a certified square on each  ~60 s
python3 s2_hairpin.py finder     control of completeness: exact enumeration of all squares of an inscribed polygon (Rust finder), each used
                                 as a start for Newton on the smooth curve; compared with the list of `radial`                            ~15 s
python3 s2_hairpin.py laws       floating point: other laws F(t) = 1 + d(t) for the two arms: Fermat, geometric, d = kappa^(2^..)          ~60 s
CERTIFIED: existence of the squares.  FLOATING POINT: completeness of the lists, "none".  (Laws with d(t) far below 1e-16 need multiprecision: solve_radial_hp.)
CONTROLS: circle, ellipse, 42-gon; on Gamma_T the same search must find nothing."""
import sys, time
import numpy as np
from s2_lib import *


def solve_radial(N0, N1, law, th, Fa, Fb, it=80, levels=None):
    """float: all squares with v0 on the radial piece {angle th, Fa < F < Fb} and v1, v2, v3 on the arms (0 <= tau <= N_sigma)"""
    out = []; r = np.arange(-2, 2 * int(np.ceil(N0)) + 4) * .5
    for kind in ("centred", "small"):
        q = .25 if kind == "centred" else 0.
        n1, n2, n3 = [x.ravel() for x in np.meshgrid(r, r, r, indexing="ij")]
        e = np.stack([n1 + q, n2 + 2 * q, n3 + 3 * q], 1); sg = np.stack([(2 * n1) % 2, (2 * n2) % 2, (2 * n3) % 2], 1); top = np.where(sg > 0, N1, N0)
        b = np.zeros((len(e), 4)); ph = np.array([(1j) ** (k if kind == "small" else -k) for k in range(4)])
        for _ in range(it):
            j = th - b[:, 0]; t = j[:, None] + e + b[:, 1:]; f = law(np.maximum(t, -1)); f0 = f[:, 0] + f[:, 2] - f[:, 1]
            W = ((f0 - f[:, 1]) + 1j * (f[:, 0] - f[:, 2]) * (-1 if kind == "small" else 1)) / 4; S = (f0 + f.sum(1)) / 4
            with np.errstate(all="ignore"): w = W / ((S + np.sqrt(np.maximum(S * S - 4 * abs(W) ** 2, 0))) / 2)
            b = np.nan_to_num(np.angle(1 + w[:, None] * ph) / (2 * np.pi))
        ok = (t >= 0).all(1) & (t <= top).all(1) & (f0 > Fa) & (f0 < Fb) & (abs(w) > 1e-12)
        out += [(kind, float(f0[i]), [float(x) for x in t[i]], [int(x) for x in sg[i]], float(abs(w[i]))) for i in np.nonzero(ok)[0]]
    return out


def ray(th):
    """r -> point at angle th (turns)"""
    s, c = (2 * PI() * arb(fq(Fr(th)))).sin_cos()
    return lambda r: (r * c, r * s, c, s)


def certify_radial(p, th, item, bounds, N):
    kind, f0, t, sg, _ = item; P = [ray(th)] + [ring_arm(p, s, Fr(1, 2)) for s in sg]
    z = certify_inside(P, [f0 ** .5] + t, [bounds[0], 0, 0, 0], [bounds[1]] + [Fr(N) if x else Fr(N) + bounds[2] for x in sg])
    if z is None: return None
    v = [f(x) for f, x in zip(P, z[0])]; side = ((v[0][0] - v[1][0]) ** 2 + (v[0][1] - v[1][1]) ** 2).sqrt()
    return [float(x) for x in z[0]], float(side)


def radial_list(N, lam):
    """float lists for J and the two rays"""
    p = float(lam) / N ** 2; law = lambda t: (1 - p * t) ** 2
    return {"J": solve_radial(N + .5, N, law, .5, law(N + .5), law(N)), "ray 0": solve_radial(N + .5, N, law, 0., 1, 1e9), "ray 1": solve_radial(N + .5, N, law, .5, 1, 1e9)}


def mode_radial():
    ok = True
    for N, l in [(N, l) for N in range(3, 9) for l in ("0.5", "1.7")] + [(4, "0.01"), (8, "0.01"), (1, "0.1"), (2, "0.1")]:
        p = Q(l) / N ** 2; P = fr(p); L = radial_list(N, Fr(l)); row = []; ex = None
        for name, th, bd in (("J", Fr(1, 2), (1 - P * (N + Fr(1, 2)), 1 - P * N, Fr(1, 2))), ("ray 0", Fr(0), (Fr(1), Fr(3), Fr(1, 2))), ("ray 1", Fr(1, 2), (Fr(1), Fr(3), Fr(1, 2)))):
            items = L[name]; cap = 300 if name == "J" else 100; done = [certify_radial(p, th, x, bd, N) for x in items[:cap]]; c = sum(d is not None for d in done)
            row.append("%s: %d (certified %d of the first %d)" % (name, len(items), c, min(cap, len(items)))); ok &= c > 0
            if name == "J": ex = next(((x[0], [round(v, 4) for v in d[0]], round(d[1], 4)) for x, d in zip(items, done) if d), None)
        print("N = %d lam = %s: squares with one vertex on  %s;  e.g. on J: %s" % (N, l, ", ".join(row), ex), flush=True)
    return ok


# ------------------------------------------------------------------ arbitrary hairpins / exits
def fourth_curves(N, p, depth, n=900, near=None):
    """float: curves (t, y) of fourth vertices v0 for v1, v2, v3 on the arms (both of length N).  near: 'in' (tau >= N-depth) or 'out'"""
    out = []; r = np.arange(-2 * N - 2, 2 * N + 3) * .5; law = lambda t: (1 - p * t) ** 2; base = N if near == "in" else 0
    for kind in ("centred", "small"):
        q = .25 if kind == "centred" else 0.; ph = np.array([(1j) ** (k if kind == "small" else -k) for k in range(4)])
        for n1 in r[abs(r) <= depth + 1]:
            for n2 in r[abs(r) <= depth + 1]:
                for n3 in r[abs(r) <= depth + 1]:
                    e = np.array([n1 + q, n2 + 2 * q, n3 + 3 * q]) + base; lo, hi = -e.min(), N - e.max()
                    if hi <= lo or n1 == n2 == n3 and kind == "small": continue
                    if near == "in": lo = max(lo, -depth - 1)
                    else: hi = min(hi, depth + 1)
                    if hi <= lo: continue
                    j = np.linspace(lo, hi, n); b = np.zeros((n, 4))
                    for _ in range(40):
                        t = j[:, None] + e + b[:, 1:]; f = law(t); f0 = f[:, 0] + f[:, 2] - f[:, 1]
                        W = ((f0 - f[:, 1]) + 1j * (f[:, 0] - f[:, 2]) * (-1 if kind == "small" else 1)) / 4; S = (f0 + f.sum(1)) / 4
                        w = W / ((S + np.sqrt(np.maximum(S * S - 4 * abs(W) ** 2, 0))) / 2); b = np.angle(1 + w[:, None] * ph) / (2 * np.pi)
                    ok = (t.min(1) >= 0) & (t.max(1) <= N) & (f0 > 0) & (abs(w) > 1e-9)
                    if ok.sum() < 2: continue
                    y = (1 - np.sqrt(f0[ok])) / p; sg = [int(2 * x) % 2 for x in (n1, n2, n3)]
                    out.append((kind, (n1, n2, n3), sg, (j + b[:, 0])[ok] + base, y, t[ok]))
    return out


def cyl_line(p, a, b):
    """segment in (t, y), parameter in [0,1]"""
    t0, y0, dt, dy = [arb(fq(Fr(x))) for x in (a[0], a[1], Fr(b[0]) - Fr(a[0]), Fr(b[1]) - Fr(a[1]))]; p = arb(p)
    def P(u):
        t, r = t0 + u * dt, 1 - p * (y0 + u * dy); s, c = (2 * PI() * t).sin_cos(); w = 2 * PI() * dt
        return r * c, r * s, -p * dy * c - w * r * s, -p * dy * s + w * r * c
    return P


def meet(curves, N, p, V, limit=1):
    """certified squares with v0 inside a segment of the polyline V (rational (t, y)) and v1, v2, v3 on the arms"""
    found = []; fv = np.array([[float(a), float(b)] for a, b in V])
    for i in range(len(V) - 1):
        a, b = fv[i], fv[i + 1]; d = b - a; m = 60; u = np.linspace(0, 1, m + 1)
        for kind, n, sg, T, Y, t in curves:
            # lift: compare modulo 1 in t.  sign of the cross product along the curve
            for k in range(int(np.floor(T.min() - max(a[0], b[0]))), int(np.ceil(T.max() - min(a[0], b[0]))) + 1):
                cr = d[0] * (Y - a[1]) - d[1] * (T - k - a[0]); idx = np.nonzero(cr[:-1] * cr[1:] < 0)[0]
                for h in idx:
                    l = cr[h] / (cr[h] - cr[h + 1]); q = np.array([T[h] - k + l * (T[h + 1] - T[h]), Y[h] + l * (Y[h + 1] - Y[h])])
                    if np.hypot(T[h + 1] - T[h], Y[h + 1] - Y[h]) > .3: continue
                    s = float((q - a) @ d / (d @ d))
                    if not 0 < s < 1: continue
                    P = [cyl_line(p, V[i], V[i + 1])] + [ring_arm(p, x, Fr(1, 2)) for x in sg]
                    z = certify_inside(P, [s] + [float(x) for x in t[h] + l * (t[h + 1] - t[h])], (0, 0, 0, 0), (1, N, N, N), cap=.05)
                    if z:
                        found.append((kind, i, [round(float(x), 4) for x in z[0]], sg))
                        if len(found) >= limit: return found
    return found


def meet_piece(curves, N, P0, sample, limit=1):
    """the same for a smooth piece P0 on [0,1]; sample(u) -> lifted (t, y), float"""
    u = np.linspace(0, 1, 2001); X, Yp = sample(u); found = []
    for kind, n, sg, T, Y, t in curves:
        o = np.argsort(T); Ts, Ys = T[o], Y[o]
        for k in range(int(np.floor(T.min() - X.max())), int(np.ceil(T.max() - X.min())) + 1):
            x = X + k; g = Yp - np.interp(x, Ts, Ys); ok = (x > Ts[0]) & (x < Ts[-1])
            for h in np.nonzero(ok[:-1] & ok[1:] & (g[:-1] * g[1:] < 0))[0]:
                l = g[h] / (g[h] - g[h + 1]); q = x[h] + l * (x[h + 1] - x[h]); t3 = [float(np.interp(q, Ts, t[o][:, c])) for c in range(3)]
                P = [P0] + [ring_arm(curves_p[0], c, Fr(1, 2)) for c in sg]
                z = certify_inside(P, [float(u[h] + l * (u[h + 1] - u[h]))] + t3, (0, 0, 0, 0), (1, N, N, N), cap=.05)
                if z:
                    found.append((kind, [round(float(c), 4) for c in z[0]], sg))
                    if len(found) >= limit: return found
    return found


curves_p = [None]


def R4(x): return Fr(round(float(x) * 10000), 10000)


def hairpins(N, rng):
    """polylines from the end (N, N) of arm 0 to the end of arm 1 (angle N - 1/2 or N + 1/2), depth > N in between"""
    A = (Fr(N), Fr(N)); out = []
    for s in (1, -1):
        B = (N + Fr(s, 2), Fr(N))
        for h in (Fr(1, 20), Fr(1, 2), Fr(N, 2), Fr(2 * N)):
            out.append(("U, depth %s, side %+d/2" % (h, s), [A, (Fr(N), N + h), (N + Fr(s, 2), N + h), B]))
        out.append(("V, depth 1/4, side %+d/2" % s, [A, (N + Fr(s, 4), N + Fr(1, 4)), B]))
        for k in range(4):
            m = 5; x = np.concatenate([[0], np.cumsum(rng.normal(0, .25, m))]); x = x + (s * .5 - x[-1]) * np.linspace(0, 1, m + 1); y = rng.random(m - 1) * (1 + k)
            out.append(("random %d, side %+d/2" % (k, s), [A] + [(N + R4(a), N + R4(b) + Fr(1, 1000)) for a, b in zip(x[1:-1], y)] + [B]))
    # the arm is continued beyond the ring for 1/2, 1 and 3/2 turns with the same law and then turns back radially (longer arm 0)
    for c in (Fr(1, 2), Fr(1), Fr(3, 2)):
        out.append(("arm 0 continued by %s turn, then radial back" % c, [A, (N + c, N + c), (N + c + Fr(1, 50), N + c - Fr(1, 50)), (N + Fr(1, 2), N + Fr(1, 50)), (N + Fr(1, 2), Fr(N))]))
    return out


def exits(N):
    """outward from the outer end (0,0) of arm 0: tangent line in the direction of the arm, slanted lines in (t,y)"""
    return [("slanted, %s turn outwards per unit depth" % c, [(Fr(0), Fr(0)), (-c * 2 * N, -Fr(2 * N))]) for c in (Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(5, 4), Fr(3, 2), Fr(2), Fr(-1, 2), Fr(-1))]


def mode_shapes(Ns=range(3, 9)):
    ok = True; rng = np.random.default_rng(5); l = "0.5"
    for N in Ns:
        p = Q(l) / N ** 2; cur = fourth_curves(N, float(p), 1.5, n=500, near="in"); good = bad = 0; rep = []
        for name, V in hairpins(N, rng):
            f = meet(cur, N, p, V); good += bool(f); bad += not f
            if not f: rep.append(name)
        print("N = %d lam = %s: hairpins %d, with a certified square that has exactly one vertex on the hairpin: %d; none found: %s" % (N, l, good + bad, good, rep), flush=True); ok &= bad == 0
        cur = fourth_curves(N, float(p), 1.5, n=500, near="out"); rep = []
        for name, V in exits(N): f = meet(cur, N, p, V); rep.append((name.split(",")[1].split()[0], bool(f)))
        print("       exits, slope dt/dy (1 = the arm itself continued) : certified square on the exit:", rep, flush=True); ok &= all(f for c, f in rep)
        curves_p[0] = p; pf = float(p); tr = []                    # straight tangent lines at the outer end (1,0) of arm 0, and at 45 degrees
        for name, (dx, dy) in (("tangent, backwards along the arm", (0, -1)), ("tangent, forwards (cusp)", (0, 1)), ("45 degrees", (1, -1))):
            seg = lambda u, dx=dx, dy=dy: (1 + u * dx, u * dy, arb(dx), arb(dy))
            def smp(u, dx=dx, dy=dy): z = 1 + u * dx + 1j * u * dy; return np.angle(z) / (2 * np.pi), (1 - abs(z)) / pf
            f = meet_piece(cur, N, seg, smp); tr.append((name, bool(f))); ok &= bool(f)
        print("       straight exits:", tr)
        V = [(Fr(0), Fr(0)), (-Fr(N, 2), -Fr(N, 2))]; f = meet(cur, N, p, V); ok &= not f; V = [(Fr(N), Fr(N)), (Fr(3 * N, 2), Fr(3 * N, 2))]
        g = meet(fourth_curves(N, pf, 1.5, n=500, near="in"), N, p, V); ok &= not g
        print("       control: the arm continued with its own law by N/2 turns outwards / inwards (total lam = 1.125): nothing found:", not f, not g, flush=True)
    return ok


# ------------------------------------------------------------------ completeness against the exact finder
def line_polygon(points, scale=10 ** 7, far=12):
    """closed integer polygon: the arc `points` (from the far end of ray 1 to the far end of ray 0), closed by a large detour"""
    P = [(round(x * scale), round(y * scale)) for x, y in points]; F = far * scale
    return P + [(F, F), (-F, F + 12345)]


def mode_finder():
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "round7_lab")); import controls as C
    ok = True
    for N, M in ((2, 61), (3, 47)):
        lam = Fr(1, 2); p = float(lam) / N ** 2; rho = lambda t: 1 - p * t
        t0, t1 = np.arange(0, int((N + .5) * M) + 1) / M, np.arange(0, N * M + 1) / M; t0 = np.append(t0[t0 < N + .5 - 1e-9], N + .5); g = np.linspace(0, 1, 40)[1:]
        a0, a1 = rho(t0) * np.exp(2j * np.pi * t0), -rho(t1) * np.exp(2j * np.pi * t1); far = 1.6
        ray0 = np.linspace(far, abs(a0[0]), 60)[:-1] + 0j
        z = np.concatenate([[10], ray0, a0, a1[::-1], -np.linspace(abs(a1[0]), far, 60)[1:], [-10]])
        poly = line_polygon([(c.real, c.imag) for c in z]); r = C.finder(poly, min_side=2 * 10 ** 4); sq = r["squares"]; S = 10 ** 7
        pcs = C.Poly(poly); starts = []
        for q in sq:
            v = [complex(float(a), float(b)) / S for a, b in pcs.vertices(q)]
            if max(abs(x) for x in v) > 1.55: continue
            starts.append(v)
        P = fq(lam) / N ** 2; certs = set(); two = set()
        def pieces_at(z):
            """candidate pieces near the point z with parameters"""
            th = np.angle(z) / (2 * np.pi); out = []
            for s, top in ((0, N + .5), (1, N)):
                y = (1 - abs(z)) / p; k = round(y - th - s / 2); t = th + s / 2 + k
                if abs(t - y) < .12 and -.05 < t < top + .05: out.append(("arm%d" % s, ring_arm(P, s, Fr(1, 2)), t, 0, top))
            if abs(z.imag) < .02 and abs(z) > .999: out.append(("ray%d" % (z.real < 0), ray(Fr(int(z.real < 0), 2)), abs(z), 1, 3))
            if abs(z.imag) < .02 and z.real < 0 and 1 - p * (N + .55) < abs(z) < 1 - p * (N - .05): out.append(("J", ray(Fr(1, 2)), abs(z), 1 - p * (N + .5), 1 - p * N))
            return out
        for v in starts:
            for c in itertools.product(*[pieces_at(x) for x in v]):
                z = certify_inside([x[1] for x in c], [float(x[2]) for x in c], [x[3] for x in c], [x[4] for x in c])
                if z is None: continue
                nm = [x[0] for x in c]; key = tuple(sorted((x[0], round(float(q), 5)) for x, q in zip(c, z[0]))); sp = sum(n in ("J", "ray0", "ray1") for n in nm)
                (certs if sp <= 1 else two).add(key)
        L = radial_list(N, lam); mine = set()
        for nm, items in (("J", L["J"]), ("ray0", L["ray 0"]), ("ray1", L["ray 1"])):
            for x in items:
                if x[1] ** .5 < 1.5: mine.add(tuple(sorted([(nm, round(x[1] ** .5, 5))] + [("arm%d" % s, round(t, 5)) for s, t in zip(x[3], x[2])])))
        zero = [k for k in certs if not any(a[0] in ("J", "ray0", "ray1") for a in k)]; one = certs - set(zero)
        close = lambda k, Sset: any(all(a[0] == b[0] and abs(a[1] - b[1]) < 1e-3 for a, b in zip(k, m)) for m in Sset)
        miss = [k for k in one if not close(k, mine)]; rev = [m for m in mine if not close(m, one)]
        print("ring N = %d lam = 1/2, polygon with %d corners per turn: %d squares of the polygon; distinct certified squares of the smooth curve reached from them:"
              " with 0 special vertices %d, with 1: %d (list of level vectors: %d; not in the list: %d; of the list not reached: %d), with 2 or more vertices on J and the rays: %d %s"
              % (N, M, len(sq), len(zero), len(one), len(mine), len(miss), len(rev), len(two), sorted(two)[:2]), flush=True)
        print("      not reached:", [k for k in rev][:8])
        ok &= not zero and not miss and len(one) > 0
    return ok


def solve_radial_hp(N, d, th, da, db, digits):
    """the search of solve_radial for F = 1 + d(tau), in multiprecision (Arb midpoints, not rigorous): differences of d are not lost.
    N integer (arms N + 1/2, N); d: Arb -> Arb.  Returns the squares with v0 on the radial piece {angle th, da < d < db (None: oo)}"""
    old = ctx.prec; ctx.prec = int(digits * 3.33) + 40; out = []; one = arb(1); tp = 2 * PI(); half = Fr(1, 2); th = arb(fq(Fr(th))); tol = arb(10) ** (-digits)
    for kind in ("centred", "small"):
        q = Fr(1, 4) if kind == "centred" else Fr(0); cache = {}
        for m in itertools.product(range(-2, 2 * N + 3), repeat=3):
            e = [m[k] * half + (k + 1) * q for k in range(3)]; top = [N if x % 2 else N + half for x in m]
            if any(x < -Fr(1, 20) or x > c + Fr(1, 20) for x, c in zip([float(th) + float(y) for y in e], map(float, top))): continue
            b = [arb(0)] * 4; E = [arb(fq(x)) for x in e]; ok = True
            for _ in range(400):
                j = (th - b[0]).mid(); t = [(j + E[k] + b[k + 1]).mid() for k in range(3)]; f = [d(x).mid() for x in t]; f0 = (f[0] + f[2] - f[1]).mid()
                X, Y = (f0 - f[1]) / 4, (f[0] - f[2]) / 4 * (-1 if kind == "small" else 1); S = 1 + (f0 + f[0] + f[1] + f[2]) / 4; D = (S * S - 4 * (X * X + Y * Y)).mid()
                if bool(D <= 0): ok = False; break
                D = (S + D.sqrt()) / 2; w = ((X / D).mid(), (Y / D).mid()); nb = [arg1(z).mid() for z in powers(w, kind == "small")]
                ch = max(abs(float((x - y) / tol)) for x, y in zip(b, nb)); b = nb
                if ch < 1: break
            if not ok or not all(bool(x >= 0) and bool(x <= arb(fq(Fr(c)))) for x, c in zip(t, top)): continue
            if bool(f0 > da) and (db is None or bool(f0 < db)) and bool(w[0] * w[0] + w[1] * w[1] > tol): out.append((kind, m, [float(x) for x in t], f0.str(5, radius=False)))
    ctx.prec = old; return out


def lists_hp(N, d, digits):
    D = lambda x: d(arb(fq(Fr(x)))); ctx.prec = int(digits * 3.33) + 40; a, b, c = D(N + Fr(1, 2)), D(N), D(0); ctx.prec = 128
    return [solve_radial_hp(N, d, Fr(1, 2), a, b, digits), solve_radial_hp(N, d, 0, c, None, digits), solve_radial_hp(N, d, Fr(1, 2), c, None, digits)]


def tower(c):
    """d(t) = 0.01^(2^(c t)), t in turns, c a string or None for c = 2 pi (Gamma_T)"""
    return lambda t: ((arb(1) / 100).log() * ((2 * PI() if c is None else arb(c)) * t * arb(2).log()).exp()).exp()


def gamma_lists(N=1):
    """Gamma_T with T = 2 pi N.  N = 1: d(N) = 10^-155, d(N + 1/2) = 10^-1372; 250 digits decide everything except |d| < 10^-250"""
    return lists_hp(N, tower(None), 250)


def mode_laws():
    print("numbers of squares with one vertex on J / ray 0 / ray 1 and three on the arms, F = 1 + d(t), t in turns.  floating point / multiprecision, NOT certified")
    ok = True
    def row(name, res): print("   %-52s %s" % (name, res), flush=True)
    n3 = lambda L: [len(x) for x in L]
    lin = lambda t: arb(1) / 100 * (1 - t / 4)
    hp = n3(lists_hp(2, lambda t: (1 - t / 8) ** 2 - 1, 40)); row("control: constant speed, N = 2, lam = 1/2", hp); ok &= hp == n3(radial_list(2, .5).values())
    for kap in (2, 1, .2):
        for x in (.5, 1.5):
            res = []
            for N in (2, 3, 4, 6):
                p = x / (N + .5) ** 2; law = lambda t: 1 - 2 * p * t + kap * p * p * t * t / 2
                res.append([len(solve_radial(N + .5, N, law, .5, law(N + .5), law(N))), len(solve_radial(N + .5, N, law, 0., 1, 1e9)), len(solve_radial(N + .5, N, law, .5, 1, 1e9))]); ok &= res[-1][0] > 0
            row("thin ring F'' = %.1f p^2, p T^2 = %.1f, N = 2, 3, 4, 6" % (kap, x), res)
    row("Fermat d = 0.01 (1 - t/4), N = 1, 2, 3", [n3(lists_hp(N, lin, 60)) for N in (1, 2, 3)])
    for q in (2, 4, 10, 100, 1000): row("geometric, factor %d per quarter turn, N = 1, 2, 3" % q, [n3(lists_hp(N, lambda t: (-4 * arb(q).log() * t).exp() / 100, 100)) for N in (1, 2, 3)])
    for c, Ns, dg in (("0.5", (1, 2, 3), 60), ("1", (1, 2, 3), 80), ("1.5", (1, 2), 80), ("2", (1, 2), 100), ("2.5", (1, 2), 200), ("3", (1, 2), 250), ("4", (1,), 200), (None, (1,), 250)):
        row("d = 0.01^(2^(c t)), c = %s per turn, N = %s" % (c or "2 pi (Gamma_T)", Ns), [n3(lists_hp(N, tower(c), dg)) for N in Ns])
    return ok


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "radial"
    ok = controls(); r = [len(x) for x in gamma_lists()]; print("control: the search on Gamma_T (thm:O, no squares; one turn, multiprecision) finds", r); ok &= r == [0, 0, 0]
    finish(dict(radial=mode_radial, shapes=mode_shapes, finder=mode_finder, laws=mode_laws)[m]() and ok)
