"""Annular unwinding of Fermat's double spiral: the sweep over ALL angles of the two radial bridges (rem:sweep).

CURVE.  B(phi, N): the arms +-sqrt(u) e^{iu} for 0 <= u <= phi and for u >= phi + 2 pi N, and the two radial bridges
+-[sqrt(phi), sqrt(phi + 2 pi N)] e^{i phi}.  So N turns of both arms in the annulus phi <= |z|^2 <= phi + 2 pi N are replaced by two bridges, and nothing
is rotated, because N is an integer.  phi runs through a full turn [phi0, phi0 + 2 pi].  The spiral itself has no square (thm:F, Lean).
CERTIFIED (Arb, 128 bits, Krawczyk's test with parameter: phi runs over intervals that cover the full turn)
  sweep    for (n0, N) = (3,1), (3,2), (6,1), (6,3), (12,2) and EVERY angle phi in the full turn [2 pi n0, 2 pi n0 + 2 pi] there is a square on
           B(phi, N) with exactly one vertex on a bridge.  Several connected families are needed in general; nothing is claimed for other n0, N
  real     control: certified squares of the double Archimedean spiral +-(u/12) e^{iu}; for every phi of a full turn one of them has no vertex
           in the removed turns, so there the sweep does find a square of the original curve
  refuse   controls that must fail: a box with a shifted centre; an interval of phi that is too long.  On the spiral itself the search finds no
           candidate at all (thm:F: there is no square), so this last line does not test the Krawczyk step
Floating point: the search for starting squares, the printed sizes and actions.
usage: s2_sweep.py [sweep | real | refuse | all]        time: about 30 s"""
import cmath, math, random, sys, time
from flint import arb, arb_mat, ctx
ctx.prec = 128
TWO = 2 * math.pi


def I(a, b): return arb(a).union(arb(b))                         # contains [a, b]


# ---------------------------------------------------------------- pieces: name -> (point, derivative in the parameter, derivative in phi)
def fermat(sg):
    def f(u, phi, A):
        if A: s, c = u.sin_cos(); r = u.sqrt()
        else: s, c, r = math.sin(u), math.cos(u), math.sqrt(u)
        x, y = sg * r * c, sg * r * s
        return (x, y), (x / (2 * u) - y, y / (2 * u) + x), (0, 0)
    return f


def archimedes(sg, k=12):
    def f(u, phi, A):
        if A: s, c = u.sin_cos()
        else: s, c = math.sin(u), math.cos(u)
        x, y = sg * u * c / k, sg * u * s / k
        return (x, y), (x / u - y, y / u + x), (0, 0)
    return f


def bridge(sg):
    def f(y, phi, A):
        if A: s, c = phi.sin_cos()
        else: s, c = math.sin(phi), math.cos(phi)
        return (sg * y * c, sg * y * s), (sg * c, sg * s), (-sg * y * s, sg * y * c)
    return f


PIECE = {"in+": fermat(1), "in-": fermat(-1), "out+": fermat(1), "out-": fermat(-1), "br+": bridge(1), "br-": bridge(-1), "ar+": archimedes(1), "ar-": archimedes(-1)}


def limits(name, phi, N, A=False):
    """allowed parameters of a piece"""
    q = (lambda x: arb(x).sqrt()) if A else math.sqrt; w = (2 * arb.pi() * N) if A else TWO * N
    if name[:2] == "in": return 0, phi
    if name[:2] == "ou": return phi + w, None
    if name[:2] == "br": return q(phi), q(phi + w)
    return 0, None


# ---------------------------------------------------------------- v1 = v0 + d, v2 = v0 + d + i d, v3 = v0 + i d (counterclockwise)
def system(names, u, phi, A):
    """the 4 equations v2 = v1 + i (v1 - v0), v3 = v0 + i (v1 - v0), the Jacobian and the derivative in phi"""
    P = [PIECE[n](x, phi, A) for n, x in zip(names, u)]; p, d, e = [a[0] for a in P], [a[1] for a in P], [a[2] for a in P]
    x = [a[0] for a in p]; y = [a[1] for a in p]
    F = [x[2] - x[1] + (y[1] - y[0]), y[2] - y[1] - (x[1] - x[0]), x[3] - x[0] + (y[1] - y[0]), y[3] - y[0] - (x[1] - x[0])]
    def lin(X, Y):  # the same linear map, column by column
        return [[Y0 for Y0 in row] for row in (
            [-Y[0], -X[1] + Y[1], X[2], 0], [X[0], -Y[1] - X[1], Y[2], 0], [-X[0] - Y[0], Y[1], 0, X[3]], [-Y[0] + X[0], -X[1], 0, Y[3]])]
    J = lin([a[0] for a in d], [a[1] for a in d]); E = [sum(r[1:], r[0]) for r in lin([a[0] for a in e], [a[1] for a in e])]
    return F, J, E


def solve(M, b):
    n = len(b); M = [list(map(float, r)) + [float(v)] for r, v in zip(M, b)]
    for i in range(n):
        j = max(range(i, n), key=lambda k: abs(M[k][i]))
        if abs(M[j][i]) < 1e-14: return None
        M[i], M[j] = M[j], M[i]
        for k in range(n):
            if k != i:
                q = M[k][i] / M[i][i]; M[k] = [a - q * c for a, c in zip(M[k], M[i])]
    return [M[i][n] / M[i][i] for i in range(n)]


def newton(names, u, phi, it=60):
    u = list(u)
    for _ in range(it):
        if any(x <= 1e-6 for x in u): return None
        F, J, _e = system(names, u, phi, False); s = solve(J, F)
        if s is None: return None
        m = max(map(abs, s)); k = min(1, .3 / m) if m else 1; u = [a - k * b for a, b in zip(u, s)]
        if m < 1e-13: return u
    return None


def inside(names, u, phi, N, tol=1e-9):
    for n, x in zip(names, u):
        lo, hi = limits(n, phi, N)
        if not (x > lo + tol and (hi is None or x < hi - tol)): return False
    return True


def side(names, u, phi): a, b = [PIECE[n](x, phi, False)[0] for n, x in zip(names[:2], u[:2])]; return math.hypot(a[0] - b[0], a[1] - b[1])


# ---------------------------------------------------------------- Krawczyk with parameter
class Cell:
    """a certified family of squares over phi in [a, b]: u(phi) in c + S (phi - m) + [-r, r]"""
    def __init__(self, names, a, b, m, c, S, r, K): self.names, self.a, self.b, self.m, self.c, self.S, self.r, self.K = names, a, b, m, c, S, r, K
    def at(self, phi, tight): return [arb(c) + arb(s) * (arb(phi) - arb(self.m)) + (k if tight else arb(0, self.r)) for c, s, k in zip(self.c, self.S, self.K)]


def krawczyk(names, a, b, u, N, shift=0.0, rads=(1e-9, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 3e-3, 1e-2)):
    """u: approximate solution at the midpoint.  Returns a Cell or None."""
    m = (a + b) / 2; F, J, E = system(names, u, m, False); C = [solve(J, [float(i == j) for i in range(4)]) for j in range(4)]
    if None in C: return None
    C = [[C[j][i] for j in range(4)] for i in range(4)]; S = [-sum(C[i][j] * E[j] for j in range(4)) for i in range(4)]
    dphi = I(a, b) - arb(m); phi = arb(m) + dphi; CA = arb_mat(C); u = [x + shift for x in u]
    F0 = arb_mat(4, 1, [arb(x) for x in system(names, [arb(x) for x in u], arb(m), True)[0]])
    for r in rads:
        X = [arb(x) + arb(s) * dphi + arb(0, r) for x, s in zip(u, S)]
        if any(not bool(x > 0) for x in X): return None
        _f, JX, EX = system(names, X, phi, True); JX = arb_mat(4, 4, [arb(v) for row in JX for v in row]); G = JX * arb_mat(4, 1, [arb(s) for s in S])
        R = arb_mat(4, 1, [G[i, 0] + arb(EX[i]) for i in range(4)])                                 # d/dphi of F along the predictor, over the box
        D = arb_mat(4, 4, [arb(int(i == j)) for i in range(4) for j in range(4)]) - CA * JX
        K = -(CA * F0) - (CA * R) * dphi + D * arb_mat(4, 1, [arb(0, r)] * 4)
        K = [K[i, 0] for i in range(4)]
        if all(bool(abs(k) < arb(r)) for k in K):                                                    # a NaN gives False
            c = Cell(names, a, b, m, u, S, r, K)
            for n, x in zip(names, c.at(phi, False)):
                lo, hi = limits(n, phi, N, True)
                if not (bool(x > lo) and (hi is None or bool(x < hi))): return None                  # strictly inside the pieces
            return c
    return None


def joined(c, d):
    """the solutions of two adjacent cells agree at the common phi: the tight enclosure of c lies in the uniqueness box of d"""
    assert c.b == d.a and c.names == d.names
    return all(bool(abs(x - y) < arb(d.r)) for x, y in zip(c.at(c.b, True), [arb(q) + arb(s) * (arb(d.a) - arb(d.m)) for q, s in zip(d.c, d.S)]))


# ---------------------------------------------------------------- search
def starts(phi, N, rng, tries, kinds=("in+", "in-", "out+", "out-")):
    out = []
    for _ in range(tries):
        k = rng.randrange(4); names = [rng.choice(kinds) for _ in range(4)]; names[k] = rng.choice(("br+", "br-")); u = []
        for n in names:
            lo, hi = limits(n, phi, N); u.append(rng.uniform(max(lo, .2), hi if hi else phi + TWO * N + 12))
        q = newton(names, u, phi)
        if q is None or not inside(names, q, phi, N) or side(names, q, phi) < 1e-3: continue
        if not any(n == names and max(abs(a - b) for a, b in zip(q, w)) < 1e-6 for n, w in out): out.append((names, q))
    return out


def follow(names, u, phi, end, N, h0):
    """cells from phi on, until end or until the square leaves its pieces"""
    cells, h = [], h0
    while phi < end - 1e-12:
        b = min(phi + h, end); q = newton(names, u, (phi + b) / 2); c = None if q is None else krawczyk(names, phi, b, q, N)
        if c is None or (cells and not joined(cells[-1], c)):
            h /= 2
            if h < h0 / 100: break                                       # nearly singular: another family takes over
            continue
        cells.append(c); u = q; phi = b; h = min(h * 1.5, h0)
    return cells


def action(names, u, phi, N):
    """sum (-1)^k U(v_k), U = primitive of (x dy - y dx)/2 along B(phi, N) from 0"""
    cut = ((phi + TWO * N) ** 2 - phi ** 2) / 4; s = 0
    for k, (n, x) in enumerate(zip(names, u)):
        U = x * x / 4 if n[:2] == "in" else x * x / 4 - cut if n[:2] == "ou" else phi * phi / 4
        s += (-1) ** k * U * (1 if n[-1] == "+" else -1)
    return s


def check(ok, text):
    print(("PASS  " if ok else "FAIL  ") + text, flush=True); RES.append(bool(ok)); return ok


RES = []


def sweep():
    rng = random.Random(8)
    for n0, N in ((3, 1), (3, 2), (6, 1), (6, 3), (12, 2)):
        t0 = time.time(); a0 = TWO * n0; end = a0 + TWO + 1e-9; phi = a0; paths = []; longest = None
        while phi < end - 1e-12 and time.time() - t0 < 30:
            best = []
            for t in range(12):
                for names, u in starts(phi, N, rng, 250):
                    c = follow(names, u, phi, end, N, TWO / 300)
                    if c and (not best or c[-1].b > best[-1].b): best = c
                    if best and best[-1].b >= end - 1e-12: break
                if best and best[-1].b - phi > .3: break
            if not best: break
            paths.append(best); phi = best[-1].b
        ok = bool(paths) and phi >= end - 1e-12
        L = [(c[-1].b - c[0].a) / TWO for c in paths]; j = max(range(len(L)), key=L.__getitem__) if L else 0
        S = [side(c.names, c.c, c.m) / math.sqrt(c.m + TWO * N) for p in paths for c in p]; A = [action(c.names, c.c, c.m, N) / (math.pi * (c.m + TWO * N)) for c in paths[j]] if L else [0]
        check(ok, "N = %d, annulus from turn %d on: for EVERY angle of a full turn a square with one vertex on a bridge (certified, %d families, %d cells); sides %.2f to %.2f of the outer radius;"
              " the longest family %s makes %.2f turns, its action goes from %.3f to %.3f of the disc (%.0f s)"
              % (N, n0, len(paths), sum(map(len, paths)), min(S or [0]), max(S or [0]), " ".join(paths[j][0].names) if L else "-", L[j] if L else 0, min(A), max(A), time.time() - t0))


def real():
    """squares of the double Archimedean spiral: vertices u_k; the N turns [phi, phi + 2 pi N] of both arms are removed"""
    rng = random.Random(3); found = []
    for _ in range(6000):
        names = [rng.choice(("ar+", "ar-")) for _ in range(4)]; q = newton(names, [rng.uniform(6, 90) for _ in range(4)], 1.0)
        if q is None or min(q) < 6 or max(q) > 120 or side(names, q, 1.0) < 1e-3: continue
        if any(n == names and max(abs(a - b) for a, b in zip(q, w)) < 1e-6 for n, w in found): continue
        if krawczyk(names, 1.0, 1.0, q, 1): found.append((names, q))
    check(len(found) >= 10, "Archimedean double spiral: %d certified squares" % len(found))
    a0, N, h, good, n = TWO * 6, 1, TWO / 720, 0, 720
    for i in range(n):
        a, b = a0 + i * h, a0 + (i + 1) * h                    # the square survives for all phi in [a, b] if no vertex is in [a, b + 2 pi N]
        good += any(all(x < a - 1e-6 or x > b + TWO * N + 1e-6 for x in q) for _n, q in found)
    check(good == n, "for %d of %d intervals of angles that cover a full turn some of these squares avoids the bridges, so it is a square of the original curve" % (good, n))


def refuse():
    rng = random.Random(5); phi, N = TWO * 6 + 1, 1; names, u = starts(phi, N, rng, 1500)[0]; h = TWO / 300
    check(krawczyk(names, phi, phi + h / 4, newton(names, u, phi + h / 8), N) is not None, "a square with a vertex on a bridge is certified: %s" % " ".join(names))
    q = newton(names, u, phi + h / 8); small = (1e-9, 1e-7, 1e-6, 1e-5, 1e-4)
    check(krawczyk(names, phi + h / 8, phi + h / 8, q, N, rads=small) is not None and krawczyk(names, phi + h / 8, phi + h / 8, q, N, shift=1e-3, rads=small) is None,
          "boxes of radius at most 1e-4 with their centre moved by 1e-3 are refused")
    check(krawczyk(names, phi, phi + 2.0, newton(names, u, phi + 1.0) or u, N) is None, "an interval of angles of length 2 is refused")
    bad = 0; rng = random.Random(6)
    for _ in range(3000):
        nm = [rng.choice(("in+", "in-")) for _ in range(4)]; q = newton(nm, [rng.uniform(1, 60) for _ in range(4)], 100.0)
        if q and min(q) > .05 and max(q) < 99 and side(nm, q, 100.0) > 1e-6 and krawczyk(nm, 100.0, 100.0, q, 1): bad += 1
    check(bad == 0, "on the spiral itself the search finds no candidate (3000 starts), as thm:F requires; this does not test the Krawczyk step")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"; t = time.time()
    for name, f in (("refuse", refuse), ("real", real), ("sweep", sweep)):
        if mode in (name, "all"): print("\n" + name); f()
    print("time %.0f s\n%s  (%d of %d checks)" % (time.time() - t, "PASS" if all(RES) else "FAIL", sum(RES), len(RES))); sys.exit(0 if all(RES) else 1)
