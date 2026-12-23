"""Local index ind_theta of rectangles with diagonal angle theta = 2 arctan r, for the square sink and for square-free coils.

A rectangle of ratio r is a, b, b + i r (b-a), a + i r (b-a) with a, b on the curve and a before b.  W_r is the winding number of
g_r(a, b) = (f(a + i r (b-a)), f(b + i r (b-a))), f a defining function of the curve, along a path of pairs around the bad point;
it is defined (independent of the path) if there are no small rectangles of ratio r.  ind_theta = W_r mod 2.

    python3 theta_index.py          about 1 minute; writes data/theta_index.json, prints PASS or FAIL for every check

  1. windows   certified: no rectangle of ratio r on the sink for r in three intervals (branch and bound, slack 1e-10)
  2. exact     W_r in rational arithmetic (../square_sink_lab/germ.py) at two ratios in each window, several paths
  3. scan      W_r in floating point for 161 ratios and 4 paths: constant in the windows, path dependent outside
  4. coils     W_r = 0 for the coil of Theorem 9.2 and for Fermat coils in a straight line, all tested angles
  5. counts    closed polygons: the number of rectangles is even for r != 1; on cut-off sinks the number of small ones is as predicted
Controls: a ratio range that contains rectangles must not be certified; the ellipse has exactly 2 rectangles; W = 0 for a straight line.
"""
import json, os, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
import mpmath as mp
import numpy as np
from certify import exclude, spiral_pieces
from fastgerm import Germ, SINK, cr, index

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, "..", "square_sink_lab"))
import germ as exact                                                                   # noqa: E402

LO, HI = .4005, .592            # inside the window (0.39954750..., 0.59229644...) of spectrum.py
CE = .9065                      # inside (0.90592963..., 1.10383848...)
WINDOWS = [("outer", LO, HI), ("central", CE, 1 / CE), ("outer, reciprocal", 1 / HI, 1 / LO)]
deg = lambda r: float(2 * np.degrees(np.arctan(r)))


def window(x):
    r0, r1 = x; P, first = spiral_pieces(*SINK); ok, info = exclude(P, first, r0, r1, max_cells=100_000)
    return r0, r1, ok, info


def exactW(x):
    r, s0, t0 = x
    try: return str(r), exact.index_W(exact.Germ(("15/17", "5/17"), ("-4/5", "3/5"), r), Fr(s0), Fr(t0), depth=32)
    except exact.NotCertified as e: return str(r), "undecided: %s" % e


def scan(r):
    g = Germ(*SINK); out = []
    for s0, t0 in (((0, .3337), (0, .3341)), ((0, .143), (0, .402)), ((1, .61), (0, .117)), ((0, .83), (2, .57))):
        for d in (0, .0131, .0277, .0393):                            # avoid paths that run through a corner
            w, m = index(g, r, (s0[0], s0[1] + d), (t0[0], t0[1] - d))
            if w is not None and m > 1e-7: break
        out.append(w)
    return r, out


def arc_index(z, r):
    """W_r of the polygonal arc z (pairs of fractions) whose first and last edges are long; exact arithmetic.
    End points of the path: middle points a0, b0 of these two edges."""
    add = lambda p, q: (p[0] + q[0], p[1] + q[1]); sub = lambda p, q: (p[0] - q[0], p[1] - q[1])
    cross = lambda p, q: p[0] * q[1] - p[1] * q[0]; J = lambda p: (-r * p[1], r * p[0])
    a0, b0 = tuple((x + y) / 2 for x, y in zip(z[0], z[1])), tuple((x + y) / 2 for x, y in zip(z[-1], z[-2]))
    path = [a0] + z[1:-1] + [b0]; n = len(path) - 1; edges = [(u, sub(v, u)) for u, v in zip(z, z[1:])]
    order = {(-1, -1): 0, (1, -1): 1, (1, 1): 2, (-1, 1): 3}; sign, total = [-1, -1], 0
    for leg in (0, 1):
        for i in range(n):
            A, B = ((a0, path[i]), (a0, path[i + 1])) if leg == 0 else ((path[i], b0), (path[i + 1], b0)); ev = []
            # the pair (a0, a0) or (b0, b0): S1 and S2 start on the first or last edge and lie to the left of it
            use = edges[1:] if leg == 0 and i == 0 else edges[:-1] if leg == 1 and i == n - 1 else edges
            for j in (0, 1):
                p, q = add(A[j], J(sub(A[1], A[0]))), add(B[j], J(sub(B[1], B[0]))); d = sub(q, p)
                for u, e in use:
                    w = sub(u, p); det = cross(d, e)
                    if det == 0: continue
                    x, y = cross(w, e) / det, cross(w, d) / det
                    if 0 <= x <= 1 and 0 <= y <= 1:
                        if x in (0, 1) or y in (0, 1): return None          # path through a vertex: not decided
                        ev.append((x, j))
            ev.sort()
            if any(u[0] == v[0] for u, v in zip(ev, ev[1:])): return None
            for _, j in ev:
                old = order[tuple(sign)]; sign[j] = -sign[j]; total += {1: 1, 3: -1}[(order[tuple(sign)] - old) % 4]
    return total // 4 if sign == [-1, -1] and total % 4 == 0 else None


def coil(kind, T, per=10):
    """Coils in the real axis, polygons with vertices at the angles k pi / per on both arms; coordinates rounded to 10^-90."""
    mp.mp.dps = 100; pt = lambda rad, ang: tuple(Fr(int(mp.nint(w * mp.mpf(10) ** 90)), 10 ** 90) for w in (rad * mp.cos(ang), rad * mp.sin(ang)))
    L = [(Fr(12), Fr(0))]; neg = lambda p: (-p[0], -p[1]); m = int(T * per); h = mp.pi / per
    if kind == "line": return [(Fr(x), Fr(0)) for x in (-12, -1, 1, 12)]
    if kind == "theorem92":                                                 # rho(t) = sqrt(1 + 100^(-2^t)), time t = angle, T in units of pi
        f = lambda k: mp.sqrt(1 + mp.mpf(100) ** (-mp.mpf(2) ** (k * h)))
        A, B = [pt(f(k), k * h) for k in range(m + 1)], [neg(pt(f(k), k * h)) for k in range(m + per + 1)]
        return [neg(L[0])] + B + A[::-1] + L                                # B ends at time T + pi above the end of A (radial segment J)
    f = lambda k: mp.sqrt(1 - mp.mpf(k) / (m + 1))                          # Fermat: rho^2 linear in the angle; passes through 0
    A = [pt(f(k), k * h) for k in range(m + 1)]
    return [neg(L[0])] + [neg(p) for p in A] + A[::-1] + L


def coil_job(x):
    kind, T, r = x; return kind, T, str(r), arc_index(coil(kind, T), r)


def rectangles_closed(z, r):
    """All rectangles of ratio r on the closed polygon z, as sorted vertex tuples."""
    U = np.asarray(z, complex); E = np.roll(U, -1) - U; n = len(U); J = 1j * r; found = {}
    for ia in range(n):
        for ib in range(n):
            if ib == ia: continue
            a0, da, b0, db = U[ia], E[ia], U[ib], E[ib]
            D0, Dx, Dy = a0 + J * (b0 - a0), da - J * da, J * db; C0, Cx, Cy = b0 + J * (b0 - a0), -J * da, db + J * db
            l1 = [cr(w, E)[:, None] for w in (Dx, Dy)] + [cr(D0 - U, E)[:, None]]; l2 = [cr(w, E)[None] for w in (Cx, Cy)] + [cr(C0 - U, E)[None]]
            det = l1[0] * l2[1] - l1[1] * l2[0]
            with np.errstate(divide="ignore", invalid="ignore"):
                x, y = (l1[1] * l2[2] - l2[1] * l1[2]) / det, (l2[0] * l1[2] - l1[0] * l2[2]) / det
            for i, k in zip(*np.nonzero((x > 0) & (x < 1) & (y > 0) & (y < 1))):
                a, b = a0 + x[i, k] * da, b0 + y[i, k] * db; d, c = a + J * (b - a), b + J * (b - a)
                if 0 < ((d - U[i]) * np.conj(E[i])).real < abs(E[i]) ** 2 and 0 < ((c - U[k]) * np.conj(E[k])).real < abs(E[k]) ** 2 and abs(b - a) > 1e-9 * abs(E).min():
                    found.setdefault(tuple(sorted((round(w.real, 9), round(w.imag, 9)) for w in (a, b, c, d))), (a, b, c, d))
    return list(found.values())


def random_polygon(seed, n=9):
    g = np.random.default_rng(seed); t = np.sort(g.uniform(0, 2 * np.pi, n))
    return np.exp(1j * t) * g.uniform(.35, 1, n)


def capped_sink(depth=28, seed=0):
    """Sink with the outer vertices joined by a random arc and the inner ones by a chord."""
    mu, (p,), (q,) = SINK; g = np.random.default_rng(seed)
    a = np.array([p * mu ** k for k in range(depth)]); b = np.array([q * mu ** k for k in range(depth)])
    # both arms turn counter-clockwise by arg mu per step; continue them outwards by half a turn, then close up
    back = np.exp(1j * np.linspace(np.angle(q) - .35, .55, 5)) * g.uniform(1.6, 2.6, 5)
    return np.concatenate([a, b[::-1], [q * 1.5 * np.exp(-.1j)], back, [1.5 * np.exp(-.25j)]])


def simple(z):
    z = np.asarray(z); e = np.roll(z, -1) - z; n = len(z)
    for i in range(n):
        w = z - z[i]; det = cr(e[i], e)
        with np.errstate(divide="ignore", invalid="ignore"): x, y = cr(w, e) / det, cr(w, e[i]) / det
        hit = (x >= 0) & (x <= 1) & (y >= 0) & (y <= 1); hit[[i, i - 1, (i + 1) % n]] = False
        if hit.any(): return False
    return True


def count_job(x):
    kind, seed, r = x
    if kind == "random": return kind, seed, r, len(rectangles_closed(random_polygon(seed), r)), None
    if kind == "ellipse": return kind, seed, r, len(rectangles_closed((lambda t: 2 * np.cos(t) + 1j * np.sin(t))(np.linspace(0, 2 * np.pi, 41)[:-1] + .01), r)), None
    z = capped_sink(seed=seed); assert simple(z)
    R = rectangles_closed(z, r)
    return kind, seed, r, len(R), int(sum(max(map(abs, q)) < .5 for q in R))


if __name__ == "__main__":
    t0 = time.time(); good = []; out = {}
    def check(ok, text): good.append(bool(ok)); print("PASS" if ok else "FAIL", text, f"({time.time() - t0:.0f} s)", flush=True)
    with ProcessPoolExecutor(4) as ex:
        cuts = [(LO, .45), (.45, HI), (CE, 1.), (1., 1 / CE), (1 / HI, 2.), (2., 1 / LO)]
        W = [ex.submit(window, c) for c in cuts]; ctrl = ex.submit(window, (.89, .9))
        jobs = [(r, s0, t0_) for r in (Fr(9, 20), Fr(11, 20), Fr(19, 20), Fr(1), Fr(21, 20), Fr(9, 5), Fr(12, 5)) for s0, t0_ in (("1/3", "1/3"), ("1/7", "2/5"), ("3/5", "1/9"), ("2/9", "8/9"))]
        E = [ex.submit(exactW, j) for j in jobs]
        rs = [float(r) for r in np.exp(np.linspace(np.log(1 / 12), np.log(12), 161))]; S = ex.map(scan, rs, chunksize=4)
        angles = [15, 40, 60, 75, 85, 89, 90, 91, 100, 120, 150, 165]
        cj = [(k, T, Fr(round(np.tan(np.radians(a / 2)) * 997), 997)) for k, Ts in (("line", [0]), ("theorem92", [.7, 1.6]), ("fermat", [1.3, 3.6])) for T in Ts for a in angles]
        C = ex.map(coil_job, cj, chunksize=4)
        kj = [("random", s, r) for s in range(24) for r in (.35, .8, 1.13)] + [("ellipse", 0, r) for r in (.3, .7, 1.4)] + [("sink", s, r) for s in range(3) for r in (.45, .55, .95, 1.05, 1.8, 2.4)]
        N = ex.map(count_job, kj, chunksize=1)
        R = [w.result() for w in W]
        check(all(ok for _, _, ok, _ in R), "no rectangle of ratio r on the sink for r in " + ", ".join(f"[{a:.5f}, {b:.5f}]" for _, a, b in WINDOWS) + f"; {sum(r[3] for r in R if r[2])} cells")
        check(not ctrl.result()[2], "control: ratios in [0.89, 0.9] are not certified; undecided cell at a rectangle")
        out["windows"] = [dict(r0=a, r1=b, angle0=deg(a), angle1=deg(b), certified=ok, cells=i) for a, b, ok, i in R]
        ew = {}
        for f in E: r, w = f.result(); ew.setdefault(r, set()).add(w)
        print("   exact W_r:", {k: sorted(map(str, v)) for k, v in ew.items()})
        num = {k: {w for w in v if isinstance(w, int)} for k, v in ew.items()}
        check(all(num[k] == {1} for k in ("9/20", "11/20", "19/20", "1", "21/20")) and all(num[k] == {-2} for k in ("9/5", "12/5")), "exact W_r = 1, 1, -2 in the three windows (the path does not matter)")
        out["exact_W"] = {k: sorted(map(str, v)) for k, v in ew.items()}
        S = list(S); inside = lambda r: next((i for i, (_, a, b) in enumerate(WINDOWS) if a <= r <= b), None)
        ins = [(r, w) for r, w in S if inside(r) is not None]; outs = [(r, w) for r, w in S if not (.3995 < r < .5923 or .9059 < r < 1.10384 or 1.6883 < r < 2.50284)]
        check(all(set(w) - {None} == {[1, 1, -2][inside(r)]} for r, w in ins), f"scan: W_r constant for {len(ins)} ratios inside the windows")
        dep = sum(len(set(w) - {None}) > 1 for _, w in outs); check(dep > .5 * len(outs), f"scan: the value depends on the path for {dep} of {len(outs)} ratios outside")
        out["scan"] = [dict(r=r, angle=deg(r), W=w) for r, w in S]
        C = list(C); und = sum(w is None for *_, w in C); check(all(w in (0, None) for *_, w in C) and und < len(C) / 10, f"coils and line: W_r = 0 for {len(C) - und} pairs of coil and angle, {und} paths through a vertex")
        out["coils"] = [dict(kind=k, half_turns=T, r=r, W=w) for k, T, r, w in C]
        N = list(N); rnd = [n for k, _, _, n, _ in N if k == "random"]
        check(all(n % 2 == 0 for n in rnd), f"random polygons: the number of rectangles is always even; residues modulo 4: 0 for {sum(n % 4 == 0 for n in rnd)}, 2 for {sum(n % 4 == 2 for n in rnd)} of {len(rnd)}")
        check(all(n == 2 for k, _, _, n, _ in N if k == "ellipse"), "control: 2 rectangles on the ellipse")
        sk = [(r, n, m) for k, _, r, n, m in N if k == "sink"]; print("   cut-off sinks (r, all, small):", sk)
        check(all(n % 2 == 0 and m % 2 == (0 if .9 < r < 1.11 else 1) for r, n, m in sk), "cut-off sinks: total even; small ones even in the central window (r != 1), odd in the outer windows")
        out["counts"] = [dict(kind=k, seed=s, r=r, all=n, small=m) for k, s, r, n, m in N]
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True); json.dump(out, open(os.path.join(HERE, "data", "theta_index.json"), "w"), indent=1)
    print("ALL PASS" if all(good) else "SOME CHECK FAILED"); sys.exit(not all(good))
