"""Exp 2 (ii): constant-speed ring rho = 1 - pt, 0 <= t <= N; lam = w N/R = p N^2.  For which lam are there inscribed squares?

python3 exp2_phase.py free N [l1 l2]   certified: no square of any size for ALL lam in [l1, l2] (default [1/20, 2 - 3/(4N^2)])
python3 exp2_phase.py squares          certified squares (Krawczyk) just above the threshold 2 - 1/(2N^2), N = 8 ... 256
python3 exp2_phase.py gaps             certified: no square at some lam > 2 (the set of lam with squares has gaps for finite N)
python3 exp2_phase.py map              floating point: the set of lam with centred squares (t1 < t0, t2 < t3), its threshold and gaps"""
import sys
import numpy as np
from flint import arb, fmpq
from exp23_controls import Q, certify, controls, finish
from exp2_free import Arm, Free, RingCell
from exp2_ring import ring_piece


def E_end(p, e, end, N, it=60):
    """float: E = sum (-1)^k F(t_k) for the vectors e, with the smallest (end L) or largest (R) turn number at 0 or N"""
    b = np.zeros_like(e); r = np.arange(len(e)); kL, kR = np.argmin(e, 1), np.argmax(e, 1); sg = np.array([1, -1, 1, -1])
    for _ in range(it):
        x = e + b; j = -x[r, kL] if end == "L" else N - x[r, kR]
        t = x + j[:, None]; F = (1 - p[:, None] * t) ** 2; s = F @ sg; y = F - s[:, None] / 4 * sg
        W = (y[:, 0] - y[:, 2]) / 4 + 1j * (y[:, 1] - y[:, 3]) / 4; S = y.sum(1) / 4
        w = W / ((S + np.sqrt(np.maximum(S * S - 4 * abs(W) ** 2, 0))) / 2)
        b = np.stack([np.angle(1 + w * (1j) ** (-k)) / (2 * np.pi) for k in range(4)], 1)
    return s, t


def intervals(N, lmin=1.5, lmax=4.):
    """for M1, M2 the interval of lam with a square with turn numbers j + (0, 1/4-M1, 1/2+M2-M1, 3/4+M2) in [0,N]"""
    lmax = min(lmax, .6 * N)
    M1, M2 = [a.ravel() for a in np.meshgrid(range(N + 1), range(N + 1), indexing="ij")]
    e = np.stack([0 * M1, .25 - M1, .5 + M2 - M1, .75 + M2], 1); q = e[:, 1] ** 2 + e[:, 3] ** 2 - e[:, 2] ** 2
    ok = (np.ptp(e, axis=1) < N) & (q + N > N * N / lmax / 1.5); e, M1, M2 = e[ok], M1[ok], M2[ok]; out = []
    for end in "LR":
        lo, hi = np.full(len(e), lmin / N ** 2), np.full(len(e), lmax / N ** 2)
        a, c = E_end(lo, e, end, N)[0], E_end(hi, e, end, N)[0]
        for _ in range(45):
            m = (lo + hi) / 2; v = E_end(m, e, end, N)[0]; lo, hi = np.where(v > 0, m, lo), np.where(v > 0, hi, m)
        r = lo * N ** 2; r[a <= 0] = lmin; r[c >= 0] = np.inf; out.append(r)
    a, b = np.minimum(*out), np.minimum(np.maximum(*out), lmax); ok = np.isfinite(a)
    return M1[ok], M2[ok], a[ok], b[ok]


def union(a, b):
    u = []
    for i in np.argsort(a):
        if u and a[i] <= u[-1][1]: u[-1][1] = max(u[-1][1], b[i])
        else: u.append([a[i], b[i]])
    return [(float(x), float(y)) for x, y in u]


def find(N, lam):
    """float square on the ring, by bisection in j over the vectors of `intervals`"""
    p = float(lam) / N ** 2; M1, M2, a, b = intervals(N, float(lam) - .3, float(lam) + .3); ok = (a < lam) & (lam < b)
    if not ok.any(): return None
    i = np.nonzero(ok)[0][np.argmax(np.minimum(lam - a[ok], b[ok] - lam))]; m1, m2 = int(M1[i]), int(M2[i])
    return (m1, m2), np.array([0, .25 - m1, .5 + m2 - m1, .75 + m2])


def square(N, lam):
    q = find(N, float(Q(lam)))
    if q is None: return None
    P = [ring_piece(Q(lam) / N ** 2)] * 4; e = q[1]
    for j in np.linspace(max(0, -e.min()), N - e.max(), 7):
        z = certify(P, list(e + j), cap=.05)
        if z and all(t - arb(z[1]) > 0 and t + arb(z[1]) < N for t in z[0]): return q[0], [round(float(t), 5) for t in z[0]], z[1]
    return None


def free_range(N, l1, l2, rel=0.02):
    """cells [l, l'] in lam with l' - l about min(rel l, (2 - l)/4), refined on failure"""
    l1, l2 = Q(l1), Q(l2); n = nb = 0; l = l1; st = []
    while l < l2:
        g = min(rel * float(l), abs(2 - 1 / (2 * N * N) - float(l)) / 3); g = Q("%.12f" % max(g, 1e-7)); st.append((l, min(l + g, l2))); l += g
    while st:
        a, b = st.pop(); f = Free(RingCell(a / N ** 2, b / N ** 2, N), minwidth=1e-3)
        if f.run(verbose=False): n += 1; nb += f.boxes; continue
        if float(b - a) < 1e-7: print("  unresolved near lam =", float(a), f.left[:2]); return False
        m = (a + b) / 2; st += [(a, m), (m, b)]
    print("N = %d: no square of any size for all lam in [%s, %s] = [%.8f, %.8f]; cells %d, boxes %d" % (N, l1, l2, float(l1), float(l2), n, nb), flush=True)
    return True


def main(a):
    ok = True
    if a[0] == "free":
        N = int(a[1]); l1, l2 = (a[2], a[3]) if len(a) > 2 else ("1/20", str(2 - fmpq(3, 4 * N * N)))
        ok = free_range(N, l1, l2)
    elif a[0] == "squares":
        for N in (8, 12, 16, 32, 64, 128, 256):
            l = 2 - fmpq(49, 100 * N * N); s = square(N, str(l)); print("N = %d lam = %.8f:" % (N, float(l)), s, flush=True); ok &= s is not None
            for l in ("2", "2.002") if N <= 16 else ():
                s = square(N, l); print("   lam = %s:" % l, s); ok &= s is not None
        # control: the exclusion routine must not exclude rings with squares
        for N, l in ((8, "2"), (16, "2.002")):
            f = Free(Arm(Q(l) / N ** 2, [0], [2], N)); f.centred(); f.small(); print("control: exclusion refused at N, lam =", N, l, f.left); ok &= len(f.left) > 0
        s = square(16, "1.99"); print("control: no square found at N = 16, lam = 1.99:", s); ok &= s is None
    elif a[0] == "gaps":
        for N in (8, 16, 32):
            M1, M2, x, y = intervals(N); u = union(x, y); g = [(u[i][1], u[i + 1][0]) for i in range(len(u) - 1)]
            g = [c for c in g if c[1] - c[0] > 2e-3 and c[1] / N < .28]; w = max(g, key=lambda c: c[1])
            for c in (g[0], w):
                l = "%.6f" % ((c[0] + c[1]) / 2); f = Free(Arm(Q(l) / N ** 2, [0], [2], N)); r = f.run(); ok &= r
                print("N = %d lam = %s > 2: no square of any size: %s" % (N, l, r), flush=True)
    elif a[0] == "map":
        for N in (6, 8, 12, 16, 24, 32, 48, 64, 96, 128):
            M1, M2, x, y = intervals(N, 1.9, 3.5); u = union(x, y); g = [(u[i][1], u[i + 1][0]) for i in range(len(u) - 1) if u[i + 1][0] - u[i][1] > 1e-7]
            print("N = %4d  threshold %.7f  (2 - threshold) N^2 = %.4f  gaps in [threshold, %.2f]: %3d, total length %.4f, last one ends at %.4f"
                  % (N, u[0][0], (2 - u[0][0]) * N * N, min(3.5, .6 * N), len(g), sum(d - c for c, d in g), g[-1][1]), flush=True)
            if N >= 12: ok &= abs((2 - u[0][0]) * N * N - .5) < .01
    else: ok = False
    return ok


if __name__ == "__main__":
    finish(controls() and main(sys.argv[1:] or ["squares"]))
