"""Certified exclusion of inscribed rectangles by subdivision.

A germ is a union of pieces: segments, closed round annuli (or discs), and one disc around the bad point 0 that covers all deeper
pieces.  Every piece belongs to an edge, numbered along the curve.  `exclude(pieces, first, r0, r1)` proves:

    no rectangle a, b, b + r i(b-a), a + r i(b-a) with r0 <= r <= r1, a in a piece of `first`, |b|, |c|, |d| <= |a|, has all its
    vertices in the union of the pieces, except rectangles whose vertices all lie (i) on two consecutive edges without annuli
    (an angle contains no rectangle) or (ii) on a single edge together with its annulus (treated by a separate theorem).

If a is the vertex of largest modulus and b the next one counterclockwise, every rectangle of side ratio r has this form with
ratio r or 1/r.  So for a self-similar germ it is enough to let a run through one period, for [r0, r1] and [1/r1, 1/r0].

Method: a cell is a box of parameters of a, b, r.  With centres a_c, b_c, r_c and radii, the points c and d lie in explicit discs;
the cell is discarded if one of these discs misses all pieces, or if case (i) or (ii) applies to all pieces that the
rectangle can reach.  Otherwise it is split.  All estimates carry the slack SLACK, which is far larger than the rounding errors of
double precision for numbers of the size that occurs here (at most 10^3; relative error below 10^-14).
"""
import numpy as np

SLACK = 1e-10


class Pieces:
    """kind 0: segment u v;  kind 1: annulus centre u, radii rho0 <= rho1 (rho0 = 0: disc)."""
    def __init__(self): self.rows = []
    def seg(self, u, v, edge): self.rows.append((0, u, v, 0., 0., edge))
    def ann(self, c, rho0, rho1, edge): self.rows.append((1, c, c, rho0, rho1, edge))

    def freeze(self):
        k, u, v, p, q, e = zip(*self.rows)
        self.kind, self.u, self.v = np.array(k), np.array(u, complex), np.array(v, complex)
        self.p, self.q, self.edge = np.array(p, float), np.array(q, float), np.array(e)
        return self

    def dist(self, z):
        """Matrix of distances from the points z to the pieces (lower bounds up to rounding)."""
        z = z[:, None]; d = self.v - self.u; n = np.where(self.kind == 0, abs(d) ** 2, 1.0)
        t = np.clip(((z - self.u) * np.conj(d)).real / n, 0, 1)
        s = abs(z - self.u - t * d)
        return np.where(self.kind == 0, s, np.maximum(np.maximum(self.p - s, s - self.q), 0))


def point(P, i, x, y):
    """Point of piece i with parameters x, y in [0,1]."""
    w = P.p[i] + y * (P.q[i] - P.p[i])
    return np.where(P.kind[i] == 0, P.u[i] + x * (P.v[i] - P.u[i]), P.u[i] + w * np.exp(2j * np.pi * x))


def radius(P, i, hx, hy):
    """Bound for the distance of points of the cell from its centre; hx, hy half widths."""
    return np.where(P.kind[i] == 0, hx * abs(P.v[i] - P.u[i]), 2 * np.pi * hx * P.q[i] + hy * (P.q[i] - P.p[i]))


def exclude(P, first, r0, r1, max_cells=4_000_000, min_size=1e-6, batch=20000, verbose=False):
    """Returns (True, cells) or (False, an undecided cell)."""
    n = len(P.kind); ia, ib = [w.ravel() for w in np.meshgrid(np.array(first), np.arange(n), indexing="ij")]
    m = len(ia); H = .5
    cells = dict(ia=ia, ib=ib, x=np.full(m, H), y=np.full(m, H), hx=np.full(m, H), hy=np.full(m, H),
                 s=np.full(m, H), t=np.full(m, H), hs=np.full(m, H), ht=np.full(m, H), r=np.full(m, (r0 + r1) / 2), hr=np.full(m, (r1 - r0) / 2))
    stack, done = [cells], 0
    while stack:
        C = stack.pop()
        if len(C["ia"]) > batch:
            stack.append({k: v[batch:] for k, v in C.items()}); C = {k: v[:batch] for k, v in C.items()}
        done += len(C["ia"])
        if done > max_cells: return False, "too many cells"
        a, b = point(P, C["ia"], C["x"], C["y"]), point(P, C["ib"], C["s"], C["t"])
        ra, rb = radius(P, C["ia"], C["hx"], C["hy"]), radius(P, C["ib"], C["hs"], C["ht"])
        r, hr = C["r"], C["hr"]; w = b - a; R = r + hr
        c, d = b + 1j * r * w, a + 1j * r * w
        extra = hr * abs(w)
        rc, rd = rb * np.sqrt(1 + R * R) + R * ra + extra + SLACK, ra * np.sqrt(1 + R * R) + R * rb + extra + SLACK
        keep = abs(b) - rb <= abs(a) + ra + SLACK                                  # a has the largest modulus
        keep &= (abs(c) - rc <= abs(a) + ra) & (abs(d) - rd <= abs(a) + ra)
        idx = np.nonzero(keep)[0]
        if not len(idx): continue
        near_d = (P.dist(d[idx]) <= rd[idx][:, None]).any(1); idx = idx[near_d]
        if not len(idx): continue
        near_c = (P.dist(c[idx]) <= rc[idx][:, None]).any(1); idx = idx[near_c]
        if not len(idx): continue
        # local cases: pieces within reach of a
        reach = np.maximum(np.maximum(abs(w[idx]) + rb[idx], abs(c - a)[idx] + rc[idx]), abs(d - a)[idx] + rd[idx]) + ra[idx] + SLACK
        hit = P.dist(a[idx]) <= reach[:, None]
        lo = np.where(hit, P.edge, 10 ** 6).min(1); hi = np.where(hit, P.edge, -10 ** 6).max(1); ann = (hit & (P.kind == 1)).any(1)
        idx = idx[~((lo == hi) | ((hi - lo == 1) & ~ann))]
        if not len(idx): continue
        S = {k: v[idx] for k, v in C.items()}
        sa, sb = np.where(P.kind[S["ia"]] == 0, abs(P.v - P.u)[S["ia"]], 2 * np.pi * P.q[S["ia"]]), np.where(P.kind[S["ib"]] == 0, abs(P.v - P.u)[S["ib"]], 2 * np.pi * P.q[S["ib"]])
        ta, tb = np.where(P.kind[S["ia"]] == 0, 0, (P.q - P.p)[S["ia"]]), np.where(P.kind[S["ib"]] == 0, 0, (P.q - P.p)[S["ib"]])
        size = np.stack([S["hx"] * sa, S["hy"] * ta, S["hs"] * sb, S["ht"] * tb, S["hr"] * abs(w[idx])])
        which = size.argmax(0)
        if size.max(0).min() < min_size:
            j = size.max(0).argmin(); return False, (complex(a[idx][j]), complex(b[idx][j]), complex(c[idx][j]), complex(d[idx][j]), float(S["r"][j]))
        A, B = {k: v.copy() for k, v in S.items()}, S
        for q, (x, h) in enumerate((("x", "hx"), ("y", "hy"), ("s", "hs"), ("t", "ht"), ("r", "hr"))):
            z = which == q
            for T, sg in ((A, 1), (B, -1)):
                T[h] = np.where(z, T[h] / 2, T[h]); T[x] = np.where(z, T[x] + sg * T[h], T[x])
        stack.append({k: np.concatenate([A[k], B[k]]) for k in A})
        if verbose and done % 10 == 0: print(done, len(stack))
    return True, done


def spiral_pieces(mu, p, q, coils=(), k0=-6, k1=60, full=False):
    """Pieces of the germ with vertices mu^k p_j (arm 1), mu^k q_j (arm 2).  coils: list of (arm, j, fraction, R) - the edge that
    starts at vertex j (counted from the outside) carries a coil of radius R |mu|^k with centre at this fraction.
    Returns the pieces and the indices of the pieces of period 0."""
    P, first = Pieces(), []
    m, n = len(p), len(q)
    for arm, pts in ((1, p), (2, q)):
        L = len(pts)
        for k in range(k0, k1):
            for j in range(L):
                u = pts[j] * mu ** k; v = pts[j + 1] * mu ** k if j + 1 < L else pts[0] * mu ** (k + 1)
                num = k * L + j; edge = num if arm == 1 else 100000 - num
                own = [c for c in coils if c[0] == arm and c[1] == j]
                i0 = len(P.rows)
                if own:
                    f, R = own[0][2], own[0][3] * abs(mu) ** k
                    z, e = u + f * (v - u), (v - u) / abs(v - u)
                    P.seg(u, z - R * e, edge); P.ann(z, 0 if full else R, R * 1.005, edge); P.seg(z + R * e, v, edge)
                else: P.seg(u, v, edge)
                if k == 0: first += range(i0, len(P.rows))
    deep = max(max(map(abs, p)), max(map(abs, q))) * abs(mu) ** k1
    P.ann(0j, 0., deep, 50000)
    return P.freeze(), first
