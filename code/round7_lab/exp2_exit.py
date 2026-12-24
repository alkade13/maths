"""Exp 2 (iii): a constant-speed ring rho = 1 - pt, 0 <= t <= N, continued on the inner side (and on the outer side).  lam = w N/R = p N^2.

free      certified: NO square of any size on ring + accelerating exit (F = rho^2, F'' = 2p^2 on [0,N], kappa p^2 on [N,T])
fermat    certified small squares if the exit follows Fermat's law exactly (F'' = 0), and if kappa is too small; exclusion must refuse them
exits     certified squares for a radial, a tangential and a zigzag exit
corridor  random exits: the strip |y - t - nu - pD^2/R| < 1/2 + C w/R (y = depth in units of p) against certified squares; depth range
          of the curve of fourth vertices (floating point)"""
import sys
import numpy as np
from flint import arb, fmpq
from exp23_controls import Q, A, PI, certify, segment
from exp2_free import Arm, Free
from exp2_ring import ring_piece


def arm_piece(arm, i):
    """the i-th law of the arm as a curve (t is the parameter)"""
    b, f, g, q = arm.pc[i]
    def P(t):
        h = t - b; F = f + h * (g + q * h / 2); r = F.sqrt(); dr = (g + q * h) / (2 * r); s, c = (2 * PI() * t).sin_cos()
        return r * c, r * s, dr * c - 2 * PI() * r * s, dr * s + 2 * PI() * r * c
    return P


def cyl_line(p, a, b):
    """segment in the coordinates (t, y): point (1 - p y) e^{2 pi i t}, parameter in [0,1]"""
    t0, y0, dt, dy = A(a[0]), A(a[1]), A(b[0]) - A(a[0]), A(b[1]) - A(a[1])
    def P(u):
        t, r = t0 + u * dt, 1 - p * (y0 + u * dy); s, c = (2 * PI() * t).sin_cos(); w = 2 * PI() * dt
        return r * c, r * s, -p * dy * c - w * r * s, -p * dy * s + w * r * c
    return P


def inside(z, lo, hi):
    return z is not None and all(t - arb(z[1]) > a and t + arb(z[1]) < b for t, a, b in zip(z[0], lo, hi))


# ---------- squares with three vertices on the ring
def family(N, p, D, n=1201):
    """v0, v1, v2 at turns j + (0, 1/4 - D, 1/2) + beta on the ring; returns t (n,3), t3, depth y3"""
    e = np.array([0, .25 - D, .5]); j = np.linspace(D - .5, N, n); b = np.zeros((n, 3))
    for _ in range(60):
        t = j[:, None] + e + b; x = (1 - p * t) ** 2; x3 = x[:, 0] + x[:, 2] - x[:, 1]; S = (x.sum(1) + x3) / 4
        W = (x[:, 0] - x[:, 2]) / 4 + 1j * (x[:, 1] - x3) / 4; w = W / ((S + np.sqrt(S * S - 4 * abs(W) ** 2)) / 2)
        b = np.stack([np.angle(1 + w * (1j) ** (-k)) / (2 * np.pi) for k in range(3)], 1)
    ok = (t.min(1) >= 0) & (t.max(1) <= N)
    return t[ok], (j + .75 + np.angle(1 + w * 1j) / (2 * np.pi))[ok], ((1 - np.sqrt(x3)) / p)[ok]


def crossings(fam, t, y):
    """indices i such that the polyline (t,y) (lifted to the cylinder) crosses the curve of fourth vertices between i and i+1"""
    T, t3, y3 = fam; out = []
    for m in range(int(np.floor(t3.min() - t.max())), int(np.ceil(t3.max() - t.min())) + 1):
        u = t + m; g = y - np.interp(u, t3, y3); ok = (u >= t3.min()) & (u <= t3.max())
        for i in np.nonzero(ok[:-1] & ok[1:] & (g[:-1] * g[1:] < 0))[0]:
            l = g[i] / (g[i] - g[i + 1]); q = u[i] + l * (u[i + 1] - u[i])
            out.append((int(i), float(l), [float(np.interp(q, t3, T[:, k])) for k in range(3)]))
    return out


def squares_on_exit(N, p, pieces, sample, Ds, first=True):
    """pieces: list of curves on [0,1]; sample(i, u) -> (t, y) lifted, float"""
    ring = ring_piece(p); found = []; u = np.linspace(0, 1, 401)
    for D in Ds:
        fam = family(N, float(p), D)
        for i, P in enumerate(pieces):
            t, y = sample(i, u)
            for k, l, t012 in crossings(fam, t, y):
                z = certify([ring] * 3 + [P], t012 + [float(u[k] + l * (u[k + 1] - u[k]))], cap=.05)
                if inside(z, (0, 0, 0, 0), (N, N, N, 1)):
                    found.append((D, i, [round(float(q), 5) for q in z[0]], z[1]))
                    if first: return found
    return found


def lift(P):
    """float (t, depth) of a plane curve, continuous"""
    def f(u):
        z = np.array([[float(a) for a in P(arb(float(x)))[:2]] for x in u]); return np.unwrap(np.arctan2(z[:, 1], z[:, 0])) / (2 * np.pi), np.hypot(z[:, 0], z[:, 1])
    return f


# ---------- modes
def mode_free():
    ok = True
    for lam, k, T in (("1/2", "1/5", 20), ("1/2", "1/5", 30), ("1/2", "1/2", 22), ("1/2", "1", 14), ("1/4", "1/5", 20), ("1/2", "1/20", 16), ("1/10", "1/2", 24)):
        arm = Arm(Q(lam) / 64, [0, 8], [2, k], T); f = Free(arm); r = f.run(); ok &= r
        s = float(arm.slope_ratio())
        print("N = 8, lam = %s, kappa = %s, T = %d: no square of any size: %s   (|rho'(T)|/p = %.4f)" % (lam, k, T, r, s), flush=True)
    # ring in the middle: entry and exit both with F'' = kappa p^2; the constant-speed law needs F'' = F'^2/(2F) at the junction
    for lam, k, a, b, T in (("1/2", "1/5", 6, 14, 20), ("1/2", "1/2", 4, 12, 16), ("1/2", "1/5", 8, 16, 16)):
        p = Q(lam) / 64; f0, g0, _ = Arm(p, [0], [k], a).exact(a); arm = Arm(p, [0, a, b], [k, g0 * g0 / (2 * f0 * p * p), k], T)
        r = Free(arm).run(verbose=False); ok &= r
        print("entry on [0,%d], constant speed on [%d,%d], exit on [%d,%d], pN^2/R = %s, kappa = %s: no square of any size: %s" % (a, a, b, b, T, lam, k, r), flush=True)
    return ok


def mode_fermat():
    ok = True
    for N, T, lam, k in ((8, 12, "1/2", "0"), (4, 8, "1/4", "0"), (4, 8, "1/20", "0"), (16, 20, "1/2", "0"), (8, 16, "1/2", "1/50")):
        p = Q(lam) / N ** 2; arm = Arm(p, [0, N], [2, k], T); f = Free(arm); f.small(); hit = []
        for tag, a, b in f.left:
            n = tag[1:]; t = f.guess((tag, a, b)); i = [int(bool(c > N)) for c in t]
            z = certify([arm_piece(arm, c) for c in i], t, rads=(1e-8, 1e-10, 1e-12, 1e-14, 1e-17, 1e-20, 1e-24), cap=.01)
            if inside(z, [N * c for c in i], [T if c else N for c in i]):
                x = [arm_piece(arm, c)(q) for c, q in zip(i, z[0])]; s = ((x[0][0] - x[1][0]) ** 2 + (x[0][1] - x[1][1]) ** 2).sqrt()
                hit.append((n, [round(float(q), 5) for q in z[0]], "side/p = %.4f" % float(s / arb(p))))
        four = any(sorted(h[0]) == list(range(min(h[0]), min(h[0]) + 4)) for h in hit)
        print("N = %d, lam = %s, exit F'' = %s p^2 on [%d,%d]: certified small squares %d of %d unresolved vectors, one on four consecutive turns: %s\n   %s"
              % (N, lam, k, N, T, len(hit), len(f.left), four, hit[:2]), flush=True)
        ok &= len(hit) == len(f.left) and len(hit) > 0 and (four or k != "0")
    return ok


def mode_exits():
    ok = True
    for N, lam in ((8, "1/2"), (8, "1/10"), (9, "1/2"), (16, "1")):
        p = Q(lam) / N ** 2; D = N // 2; r = 1 - p * N; pf = float(p)
        depth = lambda P: (lambda f: (lambda i, u: (lambda a: (a[0] + N, (1 - a[1]) / pf))(f(u))))(lift(P))
        # radial: segment of the positive axis, from depth N to depth N + D + 1
        P = segment((arb(r), 0), (arb(1 - p * (N + D + 1)), 0)); s = squares_on_exit(N, p, [P], depth(P), range(1, D + 1))
        print("N = %d lam = %s radial    :" % (N, lam), s[:1]); ok &= len(s) > 0
        # tangential: circle of half the radius, touching the circle |z| = r(N) from inside at the end of the ring (half a turn of it)
        h = arb(r) / 2
        def C(u, h=h):
            s, c = (PI() * u).sin_cos(); return h + h * c, h * s, -PI() * h * s, PI() * h * c
        s = squares_on_exit(N, p, [C], depth(C), range(1, D + 1))
        print("N = %d lam = %s tangential:" % (N, lam), s[:1]); ok &= len(s) > 0
        # zigzag: t = N + (0, 1/10, -1/10, 1/10, ...), depth grows by 1/2 per leg
        V = [(fmpq(N), fmpq(N))] + [(N + fmpq((-1) ** (i + 1), 10), N + fmpq(i, 2)) for i in range(1, 2 * D + 3)]
        Ps = [cyl_line(arb(p), a, b) for a, b in zip(V, V[1:])]
        sm = lambda i, u: tuple(float(V[i][c]) + u * float(V[i + 1][c] - V[i][c]) for c in (0, 1))
        s = squares_on_exit(N, p, Ps, sm, range(1, D + 1)); print("N = %d lam = %s zigzag    :" % (N, lam), s[:1], flush=True); ok &= len(s) > 0
    return ok


def mode_corridor(cnt=30):
    ok = True; rng = np.random.default_rng(7)
    for N, lam in ((8, "1/2"), (9, "1/2"), (16, "1/2")):
        p = Q(lam) / N ** 2; D = N // 2; pf = float(p); y3 = family(N, pf, D)[2]; y4 = family(N, pf, D - 1)[2]
        print("N = %d lam = %s: depth of the 4th vertex from N %+.3f to N+D-1 %+.3f for D = %d; from N %+.3f to N+D-1 %+.3f for D-1"
              % (N, lam, y3.min() - N, y3.max() - N - D + 1, D, y4.min() - N, y4.max() - N - D + 1))
        c0 = pf * D * D; tol = .2 * float(p) * N; out = ins = cert = quiet = bad = 0
        for q in range(cnt):
            # polyline from (N,N) to depth N+D-1/2; y increasing; drift of y - t random
            m = 8; y = N + np.concatenate([[0], np.sort(rng.random(m - 1)), [1]]) * (D - .5)
            amp = [.25, 1.5][q % 2]; dr = np.concatenate([[0], np.cumsum(rng.normal(0, amp / np.sqrt(m), m))]); t = y - dr
            V = [(Q("%.4f" % a), Q("%.4f" % b)) for a, b in zip(t, y)]; V[0] = (fmpq(N), fmpq(N))
            f = np.array([[float(a), float(b)] for a, b in V]); d = f[:, 1] - f[:, 0] - c0; keep = f[:, 1] <= N + D - 1
            d = d[keep]; dev = min(abs(d - nu).max() for nu in range(-4, 5))
            Ps = [cyl_line(arb(p), a, b) for a, b in zip(V, V[1:])]; sm = lambda i, u: (f[i, 0] + u * (f[i + 1, 0] - f[i, 0]), f[i, 1] + u * (f[i + 1, 1] - f[i, 1]))
            s = squares_on_exit(N, p, Ps, sm, (D, D - 1))
            if dev > .5 + tol:
                out += 1; cert += bool(s); bad += not s
            elif dev < .5 - tol:
                ins += 1; quiet += not squares_on_exit(N, p, Ps, sm, (D,))
        print("   random exits: outside every strip %d, of these with a certified square %d; inside a strip %d, of these without a square of the family %d"
              % (out, cert, ins, quiet), flush=True)
        ok &= bad == 0 and out > 0 and ins > 0
    return ok


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "free"
    r = dict(free=mode_free, fermat=mode_fermat, exits=mode_exits, corridor=mode_corridor)[m]()
    print("PASS" if r else "FAIL"); sys.exit(0 if r else 1)
