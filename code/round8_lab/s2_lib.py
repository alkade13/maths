"""s2_lib: certified absence of inscribed squares of EVERY size on two (or one) interleaved arms of a thin round ring.

OBJECT.  Arm sigma in {0,1}: points (R - p tau) e^{2 pi i (tau - sigma s0)}, 0 <= tau <= N, R = 1.  lam = p N^2 (= w N/R).
A square v_k = m + i^k d has turn coordinates tau_k = J + e_k + arg(1 + z_k)/2pi with one real J, |z_k| = min(|m|,|d|)/max(|m|,|d|),
 centred (|m| < |d|): e_k in k/4 + Z + sigma_k s0, z_k = i^{-k} m/d;     small (|d| < |m|): e_k in Z + sigma_k s0, z_k = i^k d/m.
Only the LEVEL VECTOR e modulo translation and cyclic rotation matters.  With S_e = e0-e1+e2-e3, a = tau2-tau0, b = tau3-tau1:
    sum (-1)^k tau_k = S_e + delta = (p/4 r)(a^2 - b^2)      EXACTLY, r = R - p (mean of tau_k),
    delta = arg((1-z^2)/(1+z^2))/2pi, z = z_0.                                                                (*)
METHOD (Arb, 128 bits; p runs over small intervals, "cells")
 1. all level vectors with spread <= N + 2 th are enumerated exactly (rational numbers);
 2. (*) with bounds for delta and for a - a_e, b - b_e excludes most of them;
 3. the others: branch and bound in J with contraction of z (exp2_free.Free.test of round 7);
 4. all levels equal: contraction, as in round 7;
 5. S_e = 0 and |a_e| = |b_e| = A > 0 (a pair of vertices on each of two levels): s2_diag.py, windows of A.
Any vertex may lie on any arm.  `Rings.run` returns True only if every square is excluded for all p of the cell."""
import itertools, os, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "round7_lab"))
from flint import arb, fmpq, ctx
import s2_diag
ctx.prec = 128
from exp23_controls import Q, box, certify, controls, finish, krawczyk, newton, PI
from exp2_free import Free, RingCell, arg1, powers


def up(x, bits=60):
    """rational >= the Arb number x"""
    k = 2 ** bits; return Fr(int((arb(x).upper() * k).ceil().unique_fmpz()) + 1, k)


def fq(x): return fmpq(x.numerator, x.denominator)
def fr(x): return Fr(int(x.p), int(x.q))


def level_vectors(N, s0, slack=Fr(1, 5)):
    """{(kind, e): e = level vector with minimum 0, the least of its four rotations}, spread <= N + slack; sigma = arms used"""
    s0, N = Fr(s0), Fr(N); out = set()
    for kind in ("centred", "small"):
        q = Fr(1, 4) if kind == "centred" else Fr(0)
        for sg in itertools.product((0, 1), repeat=4) if s0 else [(0, 0, 0, 0)]:
            base = [k * q + sg[k] * s0 for k in range(4)]
            r = range(-int(N) - 3, int(N) + 4)
            for n1 in r:
                x1 = base[1] + n1 - base[0]
                if abs(x1) > N + slack: continue
                for n2 in r:
                    x2 = base[2] + n2 - base[0]
                    if max(0, x1, x2) - min(0, x1, x2) > N + slack: continue
                    for n3 in r:
                        x3 = base[3] + n3 - base[0]; m = min(0, x1, x2, x3)
                        if max(0, x1, x2, x3) - m > N + slack: continue
                        e = (-m, x1 - m, x2 - m, x3 - m); out.add((kind, min(e[i:] + e[:i] for i in range(4))))
    return sorted(out)


class Rings(Free):
    def __init__(self, p1, p2, N, s0, minwidth=1e-3, vectors=None):
        self.cell = RingCell(p1, p2, N); super().__init__(self.cell, minwidth); self.s0 = Fr(s0); self.N = Fr(N)
        self.p1, self.p2 = fr(p1), fr(p2); self.P = box(p1, p2)
        self.thq = up(self.th); assert 2 * self.thq <= Fr(1, 5)
        z2 = 2 * self.B * self.B                                   # |Im z^2| <= 2 B^2
        self.dq = up((2 * z2 / (1 - self.wmax ** 4)).atan() / (2 * PI()))
        self.vec = vectors if vectors is not None else level_vectors(N, s0); self.diag = []; self.equal = 0; self.quick = 0

    # ---------- step 2
    def excluded_quick(self, e):
        S, a, b, th = e[0] + e[2] - e[1] - e[3], abs(e[2] - e[0]), abs(e[3] - e[1]), 2 * self.thq
        mean = sum(e) / 4; hi = self.N - max(e) + mean + th
        rmin = 1 - self.p2 * min(hi, self.N); assert rmin > 0
        up2, dn2 = lambda x: (x + th) ** 2, lambda x: max(x - th, 0) ** 2
        if S:
            M = up2(a) - dn2(b) if S > 0 else up2(b) - dn2(a)
            return 4 * rmin * (abs(S) - self.dq) > self.p2 * max(M, 0)
        m = max(dn2(a) - up2(b), dn2(b) - up2(a))
        return self.p1 * m > 4 * self.dq

    # ---------- step 3
    def pieces(self, e, w=Fr(1, 2)):
        lo, hi = -min(e) - self.thq, self.N - max(e) + self.thq
        if hi < lo: return []                                      # spread > N + 2 th: impossible
        n = int((hi - lo) / w) + 1; return [(lo + (hi - lo) * i / n, lo + (hi - lo) * (i + 1) / n) for i in range(n)]

    def bnb_levels(self, kind, e, stop=False):
        E = [arb(fq(x)) for x in e]; small = kind == "small"
        if not stop:
            for lo, hi in self.pieces(e): self.bnb(E, fq(lo), fq(hi), small, (kind, *map(str, e)))
            return
        self.tuples += 1; st = [(arb(fq(lo)), arb(fq(hi))) for lo, hi in self.pieces(e)]
        while st:                                                  # the same, but give up at the first unresolved box
            a, b = st.pop()
            if self.test(E, box(a, b), small): continue
            if float(b - a) < self.minw: self.left.append(((kind, *map(str, e)), float(a), float(b))); return
            m = ((a + b) / 2).mid(); st += [(a, m), (m, b)]

    # ---------- step 5
    def zbox(self, e, J, small):
        """enclosure of z_0 for all squares with this level vector and this J (None: impossible)"""
        W = (arb(0, self.B), arb(0, self.B))
        for _ in range(12):
            t = [J + e[k] + arg1(z) for k, z in enumerate(powers(W, small))]
            t = [x.intersection(box(0, self.TT)) if x.overlaps(box(0, self.TT)) else None for x in t]
            if None in t: return None
            f = [(1 - self.P * x) ** 2 for x in t]; D = sum(f) / 4 / (1 + W[0] * W[0] + W[1] * W[1])
            # F0 - F2 = P (t2 - t0)(2 - P(t0 + t2)); t2 - t0 = e2 - e0 + difference of the args
            g = [arg1(z) for z in powers(W, small)]
            d = lambda i, j: self.P * (e[j] - e[i] + g[j] - g[i]) * (2 - self.P * (t[i] + t[j]))
            X, Y = d(0, 2) / (4 * D), d(1, 3) / (4 * D)
            if small: Y = -Y
            if not (X.overlaps(W[0]) and Y.overlaps(W[1])): return None
            W = (X.intersection(W[0]), Y.intersection(W[1]))
        return W

    def diagonal_level(self, kind, e):
        """True if no square has e = (c, c, c+A, c+A) up to rotation"""
        for _ in range(4):
            if e[0] == e[1] and e[2] == e[3] and e[2] > e[0]: break
            e = e[1:] + e[:1]
        else: raise AssertionError(e)
        A = arb(fq(e[2] - e[0])); small = kind == "small"; E = [arb(fq(x)) for x in e]; T = s2_diag.tables()
        if not bool(A > 4 * self.th): return False                 # then tau2 > tau0 and tau3 > tau1
        smax = arb(0); zmax = arb(0)
        for lo, hi in self.pieces(e):
            W = self.zbox(E, box(fq(lo), fq(hi)), small)
            if W is None: continue
            x, y = W
            if small:                                              # U = z(1+i), (side/D) e^{i zeta'} = U/(1+U/2)
                ux, uy = x - y, x + y; den = (1 + ux / 2) * (1 + ux / 2) + uy * uy / 4; s = ((ux * ux + uy * uy) / den).sqrt()
                re, im = ux * (1 + ux / 2) + uy * uy / 2, uy
                if not bool(re > 0): return False
                smax = smax.max(s.upper()); zmax = zmax.max(abs((im / re).atan()).upper())
            else:                                                  # half side 1: m = (x+y, y-x)
                X, Y = x + y, y - x
                if not (bool(X > 0) and bool(abs(Y) < X / 4)): return False
                smax = smax.max(X.upper())
        if small and not bool(zmax < arb("0.35")): return False
        for s1, l, u in reversed(T[kind]):                         # smallest tabulated s1 >= smax
            if bool(smax <= s1):
                if not (bool(A < l) or bool(A > u)): return False
                if small: return bool(A >= arb("0.36")) or (bool(A >= arb("0.19")) and bool(smax <= arb("0.1")))
                return bool(A >= arb("0.45"))
        return False

    # ----------
    def run(self, verbose=False, stop=False):
        for kind, e in self.vec:
            if stop and self.left: break
            S, a, b = e[0] + e[2] - e[1] - e[3], abs(e[2] - e[0]), abs(e[3] - e[1])
            if S == 0 and a == b:
                if a == 0: self.equal += 1; assert kind == "small"
                else: self.diag.append((kind, a, self.diagonal_level(kind, e)))
            elif self.excluded_quick(e): self.quick += 1
            else: self.bnb_levels(kind, e, stop)
        w = self.wmax; M = self.f1 / (1 + w * w)                    # step 4, as in exp2_free.diagonal
        self.zero = bool(self.arm.pa * arb(2).sqrt() / (2 * PI() * M * (1 - w * w).sqrt()) < 1)
        self.baddiag = sorted({(k, float(a)) for k, a, r in self.diag if not r})
        ok = self.zero and not self.baddiag and not self.left
        if verbose: print("  level vectors %d: excluded by (*) %d, by branch and bound %d (%d boxes), two-level classes %d, unresolved %s %s"
                          % (len(self.vec), self.quick, self.tuples, self.boxes, len(self.diag), self.left[:3], self.baddiag), flush=True)
        return ok


def reduce_vectors(vec, p1, p2, N, s0):
    """vectors with S_e != 0 that (*) excludes at the largest p are excluded at every smaller p (all bounds are monotone in p)"""
    r = Rings(p2, p2, N, s0, vectors=[]); return [(k, e) for k, e in vec if e[0] + e[2] == e[1] + e[3] or not r.excluded_quick(e)]


def free_range(N, s0, l1, l2, rel=0.03, verbose=True, floor=1e-7, minwidth=1e-3):
    """certifies: no square for ALL lam in [l1, l2]; cells are refined on failure; returns (ok, list of failures)"""
    l1, l2, N = Q(l1), Q(l2), int(N); full = level_vectors(N, s0); st = []; l = l1; n = nb = 0; bad = []
    vec = reduce_vectors(full, l1 / N ** 2, l2 / N ** 2, N, s0)
    while l < l2:
        g = rel * float(l)
        g = Q("%.12f" % g); st.append((l, min(l + g, l2))); l += g
    while st:
        a, b = st.pop(); f = Rings(a / N ** 2, b / N ** 2, N, s0, minwidth=minwidth, vectors=vec)
        if f.run(stop=True): n += 1; nb += f.boxes; continue
        if float(b - a) < floor: bad.append((float(a), float(b), f.left[:2], f.baddiag)); break
        m = (a + b) / 2; st += [(a, m), (m, b)]
    if verbose:
        print("N = %d, s0 = %s: %s for all lam in [%s, %s] = [%.6f, %.6f]; level vectors %d, after reduction %d, cells %d, boxes %d %s"
              % (N, s0, "NO square of any size" if not bad else "NOT certified", l1, l2, float(l1), float(l2), len(full), len(vec), n, nb, bad), flush=True)
    return not bad, bad


# ------------------------------------------------------------------ existence
def certify_inside(P, u, lo, hi, rads=(1e-6, 1e-8, 1e-10, 1e-12, 1e-14, 1e-17, 1e-20, 1e-24), cap=.02):
    """Newton + Krawczyk with the largest box that lies strictly inside the parameter ranges [lo, hi]; None or (root, radius)"""
    q = newton(P, u, cap=cap)
    if q is None: return None
    A_ = lambda x: arb(fq(x)) if isinstance(x, Fr) else arb(x)
    for r in rads:
        if all(bool(x - arb(r) > A_(a)) and bool(x + arb(r) < A_(b)) for x, a, b in zip(q, lo, hi)) and krawczyk(P, q, r): return q, r
    return None


def ring_arm(p, sigma, s0):
    """tau -> point and derivative on arm sigma, Arb"""
    p, h = arb(p) if isinstance(p, fmpq) else p, arb(fq(Fr(s0) * sigma))
    def f(t):
        s, c = (2 * PI() * (t - h)).sin_cos(); r = 1 - p * t
        return r * c, r * s, -p * c - 2 * PI() * r * s, -p * s + 2 * PI() * r * c
    return f


def sigma_of(kind, e, s0):
    """arms of the vertices of a level vector: all patterns (up to the common translation) that produce it"""
    s0 = Fr(s0); q = Fr(1, 4) if kind == "centred" else Fr(0); out = []
    for sg in itertools.product((0, 1), repeat=4):
        for r in range(4):
            x = [e[(k + r) % 4] - k * q - sg[k] * s0 for k in range(4)]
            if all((y - x[0]).denominator == 1 for y in x): out.append((r, sg, x[0]))
    return out


def certify_level(kind, e, p, N, s0, tries=9, cap=.05):
    """Newton + Krawczyk for a square with this level vector, all vertices strictly inside the arms (0 < tau < N).
    Returns (tau, sigma, radius, side) or None"""
    small = kind == "small"; pa = arb(p)
    for r, sg, _ in sigma_of(kind, e, s0)[:2]:
        E = [e[(k + r) % 4] for k in range(4)]; P = [ring_arm(p, s, s0) for s in sg]; lo, hi = -min(E), Fr(N) - max(E)
        for i in range(tries):
            J = arb(fq(lo + (hi - lo) * (2 * i + 1) / (2 * tries))); w = (arb(0), arb(0))
            for _ in range(60):
                t = [(J + fq(E[k]) + arg1(z)).mid() for k, z in enumerate(powers(w, small))]
                f = [(1 - pa * x) ** 2 for x in t]; D = sum(f, arb(0)) / 4 / (1 + w[0] * w[0] + w[1] * w[1])
                w = (((f[0] - f[2]) / (4 * D)).mid(), ((f[3] - f[1] if small else f[1] - f[3]) / (4 * D)).mid())
            z = certify(P, t, cap=cap)
            if z is None: continue
            q, rad = z
            # which level vector did Newton converge to?  accept any square inside the arms
            if all(x - arb(rad) > 0 and x + arb(rad) < N for x in q):
                v = [c(x) for c, x in zip(P, q)]; side = ((v[0][0] - v[1][0]) ** 2 + (v[0][1] - v[1][1]) ** 2).sqrt()
                if bool(side > 1e-9): return [float(x) for x in q], sg, rad, float(side)
    return None


def windows(N, s0, lmax, lmin=0):
    """floating point, leading formula lam = N^2/((a^2-b^2)/(4S) + mean tau): windows of lam of the level vectors with S != 0"""
    out = []
    for kind, e in level_vectors(N, s0, Fr(0)):
        S, a, b = e[0] + e[2] - e[1] - e[3], e[2] - e[0], e[3] - e[1]; D = a * a - b * b
        if S == 0 or S * D <= 0: continue
        g = float(D / (4 * S) + sum(e) / 4); l1, l2 = N * N / (g + float(N - max(e))), N * N / g
        if l1 < lmax and l2 > lmin: out.append((l1, l2, kind, e, S))
    return sorted(out)
