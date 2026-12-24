"""s1_gate: closed curves that contain F_N: how small can the largest inscribed square be?
Polygons with vertices on F_N and on a smooth completion; ALL squares of the polygon with side >= the given bound are enumerated exactly by
../square_finder (integer arithmetic).  The step from the smooth curve to the polygon is not certified (two resolutions are compared).
The number 0.1547 of the manuscript is s_max / (radius of the largest enclosed disc about 0); s_max/diam of that polygon is 0.02041.  Reported here:
s_max/diam, s_max/inradius, s_max/sqrt(area), area/(pi R0^2).
python3 s1_gate.py family N      completions: half ellipses, Fermat's continuation to x and then a half ellipse
python3 s1_gate.py double N M    back beside the arm through the core to the other end, M points per turn
python3 s1_gate.py anneal N s    spline completions from the end of arm + to the end of arm -, inside |z| <= 2 R0, simulated annealing of s_max/diam, s seconds"""
import time
from scipy.interpolate import CubicSpline
from s1_lib import *
sys.path.insert(0, os.path.join(HERE, "..", "round7_lab"))
import controls as C
C.LOG.clear()


def spiral(N, M, a=None, b=None):
    """points of s e^{is^2}, about M per turn, from s = a to b"""
    S = math.sqrt(2 * pi * N); a, b = -S if a is None else a, S if b is None else b; ra, rb = math.copysign(a * a, a), math.copysign(b * b, b); n = int(abs(rb - ra) / 2 / pi * M) + 2; r = np.linspace(ra, rb, n); s = np.sign(r) * np.sqrt(abs(r)); return s * np.exp(1j * s * s)


def measures(z, min_rel=.02):
    """(s_max/diam, /inradius, /sqrt(area), area, number of squares above the bound, simple)"""
    sc = 10 ** 7 / abs(z).max(); P = [(round(c.real * sc), round(c.imag * sc)) for c in z]; P = [p for p, q in zip(P, P[1:] + P[:1]) if p != q]; w = np.array([complex(*p) for p in P]); d = 0.
    for i in range(0, len(w), 200): d = max(d, abs(w[i:i + 200, None] - w[None]).max())
    r = C.finder(P, min_side=int(min_rel * d)); A = abs(sum((w.conj() * np.roll(w, -1)).imag)) / 2; s = r["s_max_over_diam"] * r["diam"]; return s / d, s / inradius(w), s / math.sqrt(A), A / sc ** 2, r["num_squares"], r["simple"], s / sc


def inradius(w, n=90):
    """float: the largest disc inside the polygon (grid, then local refinement)"""
    a, e = w, np.roll(w, -1)
    def dist(p):
        out = []
        for i in range(0, len(p), 300):
            q = p[i:i + 300, None]; t = np.clip(((q - a) * (e - a).conj()).real / abs(e - a) ** 2, 0, 1); D = abs(q - a - t * (e - a)).min(1)
            c = ((a.imag > q.imag) != (e.imag > q.imag)) & (q.real < (e.real - a.real) * (q.imag - a.imag) / np.where(e.imag == a.imag, 1, e.imag - a.imag) + a.real); out.append(np.where(c.sum(1) % 2, D, -D))
        return np.concatenate(out)
    x = np.linspace(w.real.min(), w.real.max(), n); y = np.linspace(w.imag.min(), w.imag.max(), n); g = (x[:, None] + 1j * y).ravel(); v = dist(g); h = x[1] - x[0]; best = 0.
    for k in np.argsort(-v)[:12]:
        c, f, st = g[k], v[k], h
        for _ in range(14):
            q = c + st * np.exp(2j * pi * np.arange(12) / 12); u = dist(q); j = u.argmax()
            if u[j] > f: c, f = q[j], u[j]
            else: st /= 2
        best = max(best, f)
    return best


def show(name, z): m = measures(z); print("  %-62s s/diam %.4f  s/R0 %.4f  s/inradius %6.3f  s/sqrt(area) %.4f  area/(pi R0^2) %.4f  squares %d  simple %s" % ((name, m[0], m[6] / math.sqrt(show.T)) + m[1:3] + (m[3] / show.T / pi, m[4], m[5])), flush=True); return m


def family(N):
    T = 2 * pi * N; S = math.sqrt(T); show.T = T; out = []
    for M in (40, 64) if N <= 5 else (32,):
        F = spiral(N, M); th = np.linspace(0, pi, 4 * M)[1:-1]
        for b in (1.05, 1.2, 1.5, 2., 3.): out.append(("half ellipse b = %.2f, M = %d" % (b, M), show("half ellipse b = %.2f R0, %d points per turn" % (b, M), np.r_[F, S * (np.cos(th) + 1j * b * np.sin(th))])))
        for x in (.5, .9, 1.1):
            V = S * math.sqrt(1 + x); G = spiral(N * (1 + x), M); e = G[-1]; out.append(("Fermat to x = %.1f, half circle" % x, show("Fermat to x = %.1f, then half ellipse b = 1.2, %d per turn" % (x, M), np.r_[G, e * (np.cos(th) + 1.2j * np.sin(th))])))
    save("gate_%s" % N, out); return True


def double(N, M, ds=(.1, .03, .01, .003, .001)):
    """back beside the arm through the core.  As the distance goes to 0 the largest square of the SMOOTH curve goes to 0 (compactness, F_N has no
    square); the polygon of F_N itself has squares when M is too small (first line)"""
    T = 2 * pi * N; S = math.sqrt(T); show.T = T; F = spiral(N, M); s = np.sqrt(abs(np.linspace(-T, T, len(F)))) * np.sign(np.linspace(-T, T, len(F))); out = []
    for d in ds:
        E = s * np.exp(1j * s * s) + d * (1 - (s / S) ** 2) * 1j * np.exp(1j * s * s) * (1 + 2j * s * s) / np.sqrt(1 + 4 * s ** 4); out.append(show("beside the arm, distance %.3f (1-(s/S)^2), %d per turn" % (d, M), np.r_[F, E[::-1][1:-1]]))
    save("double_%s" % N, out); return True


def anneal(N, seconds):
    T = 2 * pi * N; S = math.sqrt(T); show.T = T; M = 24; F = spiral(N, M); rng = np.random.default_rng(1); K = 9; res = []; t0 = time.time()
    def comp(q):
        """completion: polar coordinates of the knots (log radius >= 0, angle)"""
        v = np.linspace(0, 1, K); r = np.r_[0, abs(q[0]), 0]; a = np.r_[0, q[1], pi]; u = np.linspace(0, 1, 160)[1:-1]; return S * np.exp(np.clip(CubicSpline(v, r)(u), 0, math.log(2)) + 1e-3 * np.sin(pi * u) + 1j * CubicSpline(v, a)(u))
    def cost(q):
        m = measures_fast(np.r_[F, comp(q)]); return m
    def measures_fast(z):
        sc = 10 ** 6 / abs(z).max(); P = [(round(c.real * sc), round(c.imag * sc)) for c in z]; P = [p for p, q in zip(P, P[1:] + P[:1]) if p != q]; w = np.array([complex(*p) for p in P]); A = abs(sum((w.conj() * np.roll(w, -1)).imag)) / 2
        r_d = np.ptp(w.real); r = C.finder(P, min_side=int(.05 * r_d)); return r["s_max_over_diam"] if r["simple"] else 9.
    for k in range(3):
        q = [abs(rng.normal(.4, .3, K - 2)), np.linspace(0, pi, K)[1:-1] + rng.normal(0, .15, K - 2)]; c = c0 = cost(q); best = (c, q); end = t0 + seconds * (k + 1) / 3; a = time.time(); n = 0
        while time.time() < end:
            f = max(0., (end - time.time()) / (end - a)); i = rng.integers(0, K - 2); p = [q[0].copy(), q[1].copy()]; p[0][i] = abs(p[0][i] + rng.normal(0, .3 * f + .02)); p[1][i] += rng.normal(0, .3 * f + .02); d = cost(p); n += 1
            if d < c or rng.random() < math.exp((c - d) / (.05 * f + .002)): q, c = p, d
            if c < best[0]: best = (c, q)
        print("  N = %s start %d: s_max/diam %.4f -> %.4f (%d steps)" % (N, k, c0, best[0], n)); m = show("best curve", np.r_[spiral(N, 40), comp(best[1])]); res.append(m); save("anneal_%s" % N, res)
    return True


if __name__ == "__main__":
    C.run_controls(); ok = all(C.LOG); a = sys.argv[1:]; V = np.array([complex(*p) for p in C.pinching()]); m = measures(V, .001); print("control, 42-gon: s/diam %.5f, s/inradius %.5f, squares %d" % (m[0], m[1], m[4])); ok &= abs(m[0] - .02041) < 1e-4 and abs(m[1] - .1504) < 1e-3
    th = np.linspace(0, 2 * pi, 200, endpoint=False); m = measures(2 * np.cos(th) + 1j * np.sin(th)); print("control, ellipse 2:1: s/diam %.4f (exact %.4f)" % (m[0], 1 / math.sqrt(5))); ok &= abs(m[0] - 5 ** -.5) < 1e-3
    finish({"double": lambda: double(int(a[1]), int(a[2])), "family": lambda: family(int(a[1])), "anneal": lambda: anneal(int(a[1]), float(a[2]))}[a[0]]() and ok)
