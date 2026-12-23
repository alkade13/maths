"""Attempts to build an odd-index bad point that is not Liouville regular.

    python3 coil_sink.py          about 1 minute; writes data/coil_sink.json, prints PASS or FAIL for every check

Attempt 1: a coil on every edge of the square sink.  Coil k lies in a disc of radius R |mu|^k, may have any shape and any number of
turns.  Certified (branch and bound with slack 1e-10): no square uses points of two different scales, up to a threshold for R.  The
germ is square-free if the coils are, is not Liouville regular if the coils have enough turns, and has the same index W = 1.  The
case of coils on the first arm with R = 1/50 is proved in Lean (../../formal/SinkFree.lean).
Attempt 2: coils around the bad point itself, i.e. arcs that cross a thin round ring with many turns.  They always contain squares
(formal/RingCoil.lean).  Here: random arcs of this kind, a square is found on each of them.
Controls: larger discs are not certified, and an explicit square with a vertex in a slightly larger disc is exhibited; W of the mirror image is -1.
"""
import json, os, sys, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import least_squares
from certify import exclude, spiral_pieces
from fastgerm import Germ, SINK, index

HERE = os.path.dirname(os.path.abspath(__file__))
MU, P0, Q0 = SINK


def insertion(x):
    arms, R, cells = x
    P, first = spiral_pieces(MU, P0, Q0, coils=[(a, 0, .5, R) for a in arms], k0=-4, k1=60, full=True)
    return arms, R, *exclude(P, first, 1., 1., max_cells=cells)


def nearest_square(arm):
    """Smallest distance from the centre of a coil disc of an arm (scale 0) to a vertex a of a square a, b, c, d (either orientation)
    whose other vertices are on edges of the germ, not all next to a.  Returns (distance, square)."""
    from fastgerm import cr
    g = Germ(*SINK); U, V = g.edges(-12, 45); E = V - U; w = (P0 if arm == 1 else Q0)[0]; m = w * (1 + MU) / 2; best = (9, None)
    for sg in (1j, -1j):
        for ib in range(len(U)):
            # b = U + y E_b, c = U_c + x E_c, a = b + sg (c-b), d = a + (c-b); d on the line of edge id
            b0, bb = U[ib], E[ib]
            for ic in range(len(U)):
                if ic == ib: continue
                c0, cc = U[ic], E[ic]
                a0, ax, ay = b0 + sg * (c0 - b0), sg * cc, bb - sg * bb
                if min(abs(np.array([a0, a0 + ax, a0 + ay, a0 + ax + ay]) - m)) > abs(ax) + abs(ay) + .1: continue
                d0, dx, dy = a0 + c0 - b0, ax + cc, ay - bb
                k0, kx, ky = cr(d0 - U, E), cr(dx, E), cr(dy, E)                    # k0 + kx x + ky y = 0
                for i in np.nonzero(abs(kx) + abs(ky) > 1e-12)[0]:
                    n = np.array([kx[i], ky[i]]); p = -k0[i] * n / (n @ n); t = np.array([-n[1], n[0]]) / (n @ n) ** .5
                    q0, q1 = a0 + ax * p[0] + ay * p[1] - m, ax * t[0] + ay * t[1]
                    lo, hi = -9e9, 9e9
                    lam = [(p[0], t[0]), (p[1], t[1])]; e2 = abs(E[i]) ** 2
                    lam.append((((d0 + dx * p[0] + dy * p[1] - U[i]) * np.conj(E[i])).real / e2, ((dx * t[0] + dy * t[1]) * np.conj(E[i])).real / e2))
                    for u, v in lam:
                        if abs(v) < 1e-13:
                            if not 0 <= u <= 1: lo, hi = 1, 0
                        else: r0, r1 = sorted((-u / v, (1 - u) / v)); lo, hi = max(lo, r0), min(hi, r1)
                    if lo > hi: continue
                    s = float(np.clip(-(q0 * np.conj(q1)).real / abs(q1) ** 2, lo, hi)); x, y = p + s * t; r = abs(q0 + s * q1)
                    b, c = b0 + y * bb, c0 + x * cc; a = b + sg * (c - b)
                    if r < best[0] and abs(b - c) > .1 * abs(w):
                        best = (float(r), [complex(z) for z in (a, b, c, a + c - b)])
    return arm, best


def fermat_points(u, v, R, turns, per=16):
    """Coil +- rho e^{i phi} of radius R |v-u| ... from u towards v, centred at the midpoint."""
    c, d = (u + v) / 2, (v - u) / abs(v - u); m = int(turns * per)
    A = [np.sqrt(1 - k / (m + 1)) * np.exp(2j * np.pi * k / per) for k in range(m + 1)]
    return [c - R * d * w for w in A] + [c + R * d * w for w in A[::-1]]


def coil_index(x):
    arms, turns, conj, path = x
    mu, p, q = MU, P0[0], Q0[0]
    pp, qq = [p], [q]
    if 1 in arms: pp += fermat_points(p, p * mu, .02, turns)
    if 2 in arms: qq += fermat_points(q, q * mu, .02, turns)
    if conj: mu, pp, qq = np.conj(mu), [np.conj(z) for z in pp], [np.conj(z) for z in qq]
    g = Germ(mu, pp, qq); (f1, f2) = path
    # end points on the first edge pieces, outside the discs
    w, m = index(g, 1., (0, f1), (0, f2), depth=40, up=12)
    return arms, turns, conj, w, float(m)


def ring_path(seed, turns=5):
    """Random arc: radius^2 goes from 22/21 to 20/21, stays within 1/70 of 1 for `turns` turns, with backtracking of the angle."""
    g = np.random.default_rng(seed); L = 2 * np.pi * turns; am = g.uniform(-1, 1, (2, 6)); fr = g.uniform(.2, 3, (2, 6)); ph = g.uniform(0, 6.28, (2, 6))
    wig = lambda t, j: (am[j][:, None] * np.sin(fr[j][:, None] * t + ph[j][:, None])).sum(0)
    def z(t):
        t = np.atleast_1d(np.asarray(t, float)); s = np.clip(t, 0, L); up, dn = np.clip(1 + t / 2, 0, 1), np.clip(1 - (t - L) / 2, 0, 1)
        rho = np.clip(wig(s, 0) / 250 + (.5 - s / L) / 60, -1 / 70, 1 / 70)
        rho = 1 + rho * up * dn + (1 - up) / 21 - (1 - dn) / 21
        return np.sqrt(rho) * np.exp(1j * (t + .25 * wig(t, 1)))
    return z, -2., L + 2.


def ring_square(seed):
    z, a, b = ring_path(seed); g = np.random.default_rng(1000 + seed); best = None
    for _ in range(400):
        t0 = g.uniform(a + 1, b - 1); k = g.integers(-3, 4, 4); t = t0 + np.arange(4) * np.pi / 2 + 2 * np.pi * k
        t = np.where(t < a, t + 2 * np.pi * np.ceil((a - t) / (2 * np.pi)), t); t = np.where(t > b, t - 2 * np.pi * np.ceil((t - b) / (2 * np.pi)), t)
        if len(set(np.round(t, 6))) < 4 or (t < a).any(): continue
        def F(t):
            v = z(t); e1, e2 = v[2] - v[1] - 1j * (v[1] - v[0]), v[3] - v[0] - 1j * (v[1] - v[0]); return [e1.real, e1.imag, e2.real, e2.imag]
        s = least_squares(F, t, bounds=(a, b), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if max(map(abs, s.fun)) < 1e-11 and abs(np.diff(z(s.x))).min() > .5:
            return seed, [float(x) for x in s.x], float(max(map(abs, s.fun)))
    return seed, None, None


if __name__ == "__main__":
    t0 = time.time(); good = []; out = {}
    def check(ok, text): good.append(bool(ok)); print("PASS" if ok else "FAIL", text, f"({time.time() - t0:.0f} s)", flush=True)
    with ProcessPoolExecutor(4) as ex:
        A = ex.map(insertion, [((1,), .02, 10 ** 6), ((1,), .03, 10 ** 6), ((2,), .03, 10 ** 6), ((1, 2), .02, 10 ** 6), ((1,), .06, 60000), ((1, 2), .05, 60000)])
        I = ex.map(coil_index, [(arms, T, c, p) for arms, T, c in (((1,), 1.25, 0), ((1,), 3, 0), ((2,), 2, 0), ((1, 2), 2, 0), ((1, 2), 2, 1), ((), 1, 0)) for p in ((.6, .37), (.13, .91))])
        Z = ex.map(nearest_square, (1, 2)); G = ex.map(ring_square, range(12))
        A = list(A); print("  ", [(a, R, ok, info) for a, R, ok, info in A])
        check(all(a[2] for a in A[:4]), "arbitrary square-free coils in the discs create no square: first arm R <= 0.03, second arm R <= 0.03, both arms R <= 0.02")
        check(not any(a[2] for a in A[4:]), "control: R = 0.06 (first arm) and R = 0.05 (both arms) are not certified")
        out["insertions"] = [dict(arms=a, R=R, certified=ok, info=str(i)) for a, R, ok, i in A]
        gap = abs(1 - MU) ** 0 * abs((1 + MU) / 2 - MU * (1 + MU) / 2); s = {R: gap / (R * (1 + abs(MU))) for R in (.02, .03)}
        check(all(v < 10 for v in s.values()), f"distance of the centres / sum of the radii = {s[.02]:.2f} (R = 0.02), {s[.03]:.2f} (R = 0.03): below 10, so the coils are not separated")
        out["separation"] = {str(k): v for k, v in s.items()}
        I = list(I); print("  ", I)
        check(all(w == (-1 if c else 1) for _, _, c, w, _ in I), "W = 1 with coils on one or both arms, W = -1 for the mirror image")
        out["index"] = [dict(arms=a, turns=T, mirrored=bool(c), W=w, margin=m) for a, T, c, w, m in I]
        Z = list(Z); print("  ", Z)
        check(all(.03 < r < .06 for _, (r, _) in Z), "control: squares with one vertex at distance %.4f (first arm) and %.4f (second arm) from the centre of a disc exist" % (Z[0][1][0], Z[1][1][0]))
        out["nearest_square"] = [dict(arm=a, distance=r, square=[[z.real, z.imag] for z in q]) for a, (r, q) in Z]
        G = list(G); check(all(t for _, t, _ in G), f"rings: a square on each of {len(G)} random arcs through a thin ring, residual <= {max(r or 9 for *_, r in G):.0e}")
        out["rings"] = [dict(seed=s, times=t, residual=r) for s, t, r in G]
    json.dump(out, open(os.path.join(HERE, "data", "coil_sink.json"), "w"), indent=1)
    print("ALL PASS" if all(good) else "SOME CHECK FAILED"); sys.exit(not all(good))
