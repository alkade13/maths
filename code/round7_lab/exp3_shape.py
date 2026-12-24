"""Spiral rings over a shape: z(t) = g(2 pi t) (1 - p t) e^{2 pi i t}, 0 <= t <= N, g(x) = 1 + sum a_i cos(m_i x).
Library for exp2_fourfold.py and exp3_fractal.py: candidates from second-order asymptotics (floating point), certificates by Krawczyk.

Asymptotics used for the candidates (q = (log g)', K = (q' - 1 - q^2)/(1 + iq)^2; |K| = |1 + q^2 - q'|/(1 + q^2)):
 centred squares, t_k = j + e_k, e_k = k/4 mod 1, a = t2 - t0, b = t3 - t1, s = t1 + t3 - t0 - t2 = +-1/2:
     w = (p/2)(a + ib)/(1 + iq),   s = (p/4) Re[(a + ib)^2 K(phi)]            (K = -1 for the circle)
  (p at the depth of the square: p/(1 - p t))
 so they appear at lam = p N^2 ~ 2/max M, M = |K|^2/|Re K| if |Im K| <= |Re K|, else 2|Im K|   (2 for the circle).
 small squares v_k = m(1 + i^k u) on turns n0, n1, n2, n3 = n0 + n2 - n1, a = n2 - n0, b = n3 - n1 (a = b mod 2):
     u = (p/2)(a - ib)/(1 + iq) (m = 1), condition (1 + q^2 - q') Re[(a - ib)^2/(1 + iq)^2] = 0 to second order.
 So they sit (i) at inflection points of the shape, for every (a,b), in particular (1,+-1) on two neighbouring turns, and
 (ii) where arctan|q| = 45 deg - arctan|b/a|, that is |q| = 1/(k+1) for (a,b) = (k+2,k), which needs a little more than k+2 turns."""
import numpy as np
from flint import arb, fmpq
from exp23_controls import Q, PI, certify


class Shape:
    def __init__(self, coef):
        """coef: list of (a_i, m_i), a_i rational or decimal string or Arb ball"""
        self.co = [(a if isinstance(a, arb) else arb(Q(a)), int(m)) for a, m in coef]; self.fl = [(float(a), m) for a, m in self.co]
        self.m = max(m for _, m in self.fl)

    def g(self, x):
        x = np.asarray(x, float); return 1 + sum(a * np.cos(m * x) for a, m in self.fl)

    def lq(self, x):
        """q, q' (float)"""
        x = np.asarray(x, float); g = self.g(x); d = sum(-a * m * np.sin(m * x) for a, m in self.fl); e = sum(-a * m * m * np.cos(m * x) for a, m in self.fl)
        q = d / g; return q, e / g - q * q

    def K(self, x):
        q, r = self.lq(x); return (r - 1 - q * q) / (1 + 1j * q) ** 2

    def piece(self, p):
        p = arb(p); w = 2 * PI()
        def f(t):
            x = w * t; g, d = arb(1), arb(0)
            for a, m in self.co:
                s, c = (m * x).sin_cos(); g += a * c; d -= a * m * s
            s, c = x.sin_cos(); h = 1 - p * t; r = g * h; dr = w * d * h - p * g
            return r * c, r * s, dr * c - w * r * s, dr * s + w * r * c
        return f

    def grid(self, n=None):
        n = n or max(4096, 64 * self.m); return np.arange(n) * 2 * np.pi / n


def inside(z, N):
    return z is not None and all(t - arb(z[1]) > 0 and t + arb(z[1]) < N for t in z[0])


def show(z): return [round(float(t), 5) for t in z[0]]


def side(piece, z):
    a, b = piece(z[0][0]), piece(z[0][1]); return float(((a[0] - b[0]) * (a[0] - b[0]) + (a[1] - b[1]) * (a[1] - b[1])).sqrt())


def pred_threshold(sh):
    K = sh.K(sh.grid()); r, i = abs(K.real), abs(K.imag); M = np.where(i <= r, abs(K) ** 2 / np.maximum(r, 1e-300), 2 * i); return 2 / M.max()


def vector_candidates(sh, e, N, p, n, per=6):
    """start values (|w|, [t0..t3]) for t_k = j + e_k, e_k = k/4 mod 1, |s| = 1/2: roots j of the second-order condition"""
    e = np.asarray(e, float); lo, hi = max(0, -e.min()), min(1, N - e.max())
    if hi <= lo: return []
    a, b, s = e[2] - e[0], e[3] - e[1], e[1] + e[3] - e[0] - e[2]
    j = lo + (hi - lo) * np.linspace(0, 1, max(3, int(n * (hi - lo)) + 1)); K = sh.K(2 * np.pi * j)
    pe = p / (1 - p * (j + e.mean())); E = s - pe / 4 * ((a + 1j * b) ** 2 * K).real; out = []; hits = np.nonzero(E[:-1] * E[1:] < 0)[0]
    for i in hits[::max(1, len(hits) // per)]:
        x = j[i] + (j[i + 1] - j[i]) * E[i] / (E[i] - E[i + 1]); q = sh.lq(2 * np.pi * x)[0]
        w = p / (1 - p * (x + e.mean())) / 2 * (a + 1j * b) / (1 + 1j * q)
        out.append((abs(w), list(x + e + np.angle(1 + w * (1j) ** (-np.arange(4))) / (2 * np.pi))))
    return out


def centred_candidates(sh, N, p, per=6):
    """start values (t0..t3) for centred squares, all integer vectors with |s| = 1/2"""
    n = max(48, 12 * sh.m); out = []; rg = range(-1, N + 1)
    for n0 in rg:
        for n2 in rg:
            a = n2 - n0 + .5
            if a < 0: continue                                  # renumbering v_k -> v_{k+2}
            for n1 in rg:
                for s0 in (0, -1):                             # s = s0 + 1/2
                    n3 = s0 + n0 + n2 - n1; b = n3 - n1 + .5
                    if p * (a * a + b * b) * 50 < .5: continue
                    out += vector_candidates(sh, [n0, n1 + .25, n2 + .5, n3 + .75], N, p, n, per)
    out.sort(key=lambda c: c[0]); return [t for _, t in out]


def small_candidates(sh, N, p, a, b, n0=0):
    """start values for small squares on turns n0 + (0, (a-b)/2, a, (a+b)/2); a = b mod 2"""
    n = np.array([0, (a - b) // 2, a, (a + b) // 2]); x = sh.grid()
    if sh.m > 1024: x = x[:64 * 256]                            # 256 of the shortest periods are enough
    q, r = sh.lq(x)
    E = (1 + q * q - r) * ((a - 1j * b) ** 2 / (1 + 1j * q) ** 2).real; i = np.nonzero(E[:-1] * E[1:] < 0)[0]; out = []
    for k in i[::max(1, len(i) // 24)]:
        h = x[1] - x[0]; e1, e2 = E[k], E[k + 1]; y = x[k] + h * e1 / (e1 - e2); qq = float(sh.lq(y)[0]); tau = y / (2 * np.pi)
        w = p / 2 * (a - 1j * b) / (1 + 1j * qq) / (1 - p * (tau + n0 + a / 2.))
        t = tau + n0 + n + np.angle(1 + w * (1j) ** np.arange(4)) / (2 * np.pi)
        if t.min() > 0 and t.max() < N: out.append(list(t))
    return out
