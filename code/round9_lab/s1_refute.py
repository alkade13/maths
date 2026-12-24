"""s1_refute: attempt to REFUTE the barrier claim by optimisation: a free exit curve with as few squares (three vertices on F_N, one on the exit)
as possible.  Simulated annealing over cubic splines in (x, W), x = rho/T - 1, W = phase; first the crossings with a table of the barrier curves are
minimised (fast, incomplete), then the number of squares in the complete search.
FLOATING POINT; a positive minimum proves nothing.
python3 s1_refute.py leave N     the exit must reach W = +pi/2 or -pi/2 (half a gap off Fermat's continuation) at x = 0.3 with 0 <= x <= 0.39
python3 s1_refute.py close N     the exit must end at the end of the other arm (W = +-pi, x = 0); knots may use -0.9 <= x <= 3          ~1 min
python3 s1_refute.py free N      the exit must reach x = 1.05 at any angle; does it find Fermat's continuation?                          ~1 min
Starts: straight lines, random curves, and (close, free) Fermat's continuation with noise."""
import time
from scipy.interpolate import CubicSpline
from s1_curves import *


XMIN, XMAX = -.98, 9.


def curve(pk, X, W):
    """spline through the knots; the first knot is the end of the arm"""
    c = np.concatenate([[0], np.cumsum(np.hypot(np.diff(X), np.diff(W) / 2) + .02)]); c /= c[-1]; sx, sw = CubicSpline(c, X), CubicSpline(c, W); T = pk.rho1
    def g(u): x = np.clip(sx(u), XMIN, XMAX); return np.sqrt(1 + x) * np.exp(1j * (T * x + sw(u)))
    return Piece("spline", g, None)


class Table:
    """barrier curves of F_N as a table W_j(rho); cost = number of crossings (fast); `cost` below is the complete search"""
    def __init__(self, N, dJ):
        self.T = 2 * pi * float(N); self.R = level_curves(self.T, dJ); self.g = np.linspace(.02 * self.T, 2.02 * self.T, 6000)
        self.tab = np.stack([np.interp(self.g, r[3], r[4], left=np.nan, right=np.nan) for r in self.R] + [np.where(self.g < self.T, 0., np.nan)])
    def crossings(self, X, W, n=1500):
        c = np.concatenate([[0], np.cumsum(np.hypot(np.diff(X), np.diff(W) / 2) + .02)]); c /= c[-1]; u = np.linspace(0, 1, n); x, w = np.clip(CubicSpline(c, X)(u), XMIN, XMAX), CubicSpline(c, W)(u)
        q = ((1 + x) * self.T - self.g[0]) / (self.g[1] - self.g[0]); i = np.clip(q.astype(int), 0, len(self.g) - 2); f = q - i; bad = (q < 0) | (q > len(self.g) - 2)
        v = self.tab[:, i] * (1 - f) + self.tab[:, i + 1] * f; v[:, bad] = np.nan; d = w - v; d = d - pi * np.round(d / pi)
        with np.errstate(all="ignore"): return int(((d[:, 1:] * d[:, :-1] < 0) & (abs(d[:, 1:] - d[:, :-1]) < pi / 2)).sum())


def cost(pk, X, W):
    """number of squares; exits that cross the spiral itself inside the disc (W in pi Z, x < 0) are penalised"""
    p = curve(pk, X, W); n = len(hits(pk, p, h=.8)); u = np.linspace(.002, .998, 1500); z = p.f(pk, u); D, r = pk.D(z); q = D / pi; q = q - np.round(q)
    return n + 5 * int(((r[1:] < pk.rho1) & (r[:-1] < pk.rho1) & (abs(q[1:]) < .25) & (q[1:] * q[:-1] < 0)).sum())


def run(mode, N, seconds=50):
    global XMIN, XMAX; XMIN, XMAX = (0., .39) if mode == 'leave' else (-.98, 9.); pk = Fermat(N); tb = Table(N, .02 if N < 4 else .05); rng = np.random.default_rng(7); K = 7; res = []; t0 = time.time(); evals = 0; ends = {"leave": [(.3, pi / 2), (.3, -pi / 2)], "close": [(0, pi), (0, -pi)], "free": [(1.05, 0), (1.05, 1.), (1.05, -1.)]}[mode]
    starts = [(e, s) for e in ends for s in ("line", "random", "random", "fermat")]
    for k, (e, s) in enumerate(starts):
        v = np.linspace(0, 1, K); X, W = v * e[0], v * e[1]
        if mode == "close" and s != "line": X = X + (1.1 if s == "fermat" else .8) * np.sin(pi * v)
        if s == "random": X[1:-1] += rng.normal(0, .15, K - 2); W[1:-1] += rng.normal(0, .8, K - 2)
        if s == "fermat" and mode == "close": W = np.interp(v, [0, .5, .5001, 1], [0, 0, e[1], e[1]]) + np.r_[0, rng.normal(0, .02, K - 2), 0]; X = np.interp(v, [0, .5, 1], [0, 1.3, 0])
        c = c0 = tb.crossings(X, W); best = (c, X, W); full = 10 ** 9; n = 0; a = time.time(); D = seconds / len(starts); lo = -.9 if mode == "close" else 0. if mode == "leave" else -.5; hi = 3 if mode != "leave" else .39
        # stage 0: crossings with the table (40 % of the time); stage 1: complete search, from the best curve of stage 0
        for stage, f_, end in ((0, tb.crossings, a + .4 * D), (1, lambda X, W: cost(pk, X, W), a + D)):
            b0 = time.time()
            if stage: X, W = best[1], best[2]; c = f_(X, W); best = (c, X, W)
            while time.time() < end and best[0] > 0:
                f = max(0., (end - time.time()) / (end - b0)) * (.4 if stage else 1); X1, W1 = X.copy(), W.copy(); i = rng.integers(1, K - 1); X1[i] = np.clip(X1[i] + rng.normal(0, .3 * f + .01), lo, hi); W1[i] += rng.normal(0, 1.2 * f + .02)
                if mode == "free": W1[-1] += rng.normal(0, .5 * f + .02)
                c1 = f_(X1, W1); n += 1
                if c1 <= c or rng.random() < math.exp((c - c1) / (.5 + .1 * c0 * f)): X, W, c = X1, W1, c1
                if c < best[0]: best = (c, X, W)
        evals += n; full = best[0]; res.append(full); print("  N = %s %s, end W = %+.2f, start %-7s crossings at the start %4d, squares (complete search) at the end %4d (%d steps); knots x %s W %s" % (N, mode, e[1], s, c0, full, n, np.round(best[1], 2).tolist(), np.round(best[2], 2).tolist()), flush=True)
    print("  N = %s %s: smallest number of squares found %d (%d evaluations)" % (N, mode, min(res), evals)); save("refute_%s_%s" % (mode, str(N).replace("/", "_")), res); return True


if __name__ == "__main__":
    ok = controls(); pk = Fermat(2); a = cost(pk, np.linspace(0, .95, 7), np.zeros(7)); b = cost(pk, np.linspace(0, .3, 7), np.linspace(0, 1.5, 7)); print("control: cost of Fermat's continuation", a, ", of a drifting curve", b); finish(run(sys.argv[1], Fr(sys.argv[2])) and ok and a == 0 and b > 0)
