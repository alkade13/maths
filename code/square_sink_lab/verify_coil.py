"""Interval verification of the small squares on the coils of Theorem 9.2, for ALL T at once, corners and tip included.

The theorem itself is proved in Lean (formal/Coil.lean).  This is an independent check of the delicate case, a small
square near a point of the unit circle, with positive controls.

Normal form.  Let v1 be the vertex with the largest height d = |v|^2 - 1 on the earliest strand that carries a vertex, and
D = d(v1).  Other points are described by the offset X = (angle - angle(v1))/D and the height E = d/D.  Near v1 the coil is
  S  first strand        E = d(t1 + D X)/D,  -tau0 <= X <= tau   (d(t) = 100^(-2^t), so E = D^(2^(D X) - 1))
  R  ray                 X = -tau0,  E >= S(-tau0)                (only if the start of the arm is in view)
  J  tip                 X = tau,    0 <= E <= S(tau)             (only if the end of the arm is in view)
  L  all later strands   0 <= E <= D^(2^pi - 1),  any X           (and later tips and corners)
0 < D <= 0.02 and the corner positions tau0, tau in [0,3] are free parameters (3 = out of view), so ray/arm, arm/tip and
tip/arm corners, any two corners at once, and every T > 0 are covered.  If v1 lies on a ray, the arm starts below it.
Squares with all vertices on S+R+J have chord directions in an arc of 92 degrees; a square needs 135.  So one vertex is
on L, which bounds the side: 0.34 <= side/D <= 0.51.

Branch and bound over (D, tau0, tau, position of v2).  A box is discarded if v3 or v4 cannot lie on any piece, or by one
of the exact relations (E1 + E3 = E2 + E4 for every square)
  R1  if a neighbour w of v1 is on L and the other neighbour x on S or J, then E1 - Ex = Ew - E3 <= Ew.
  R2  v1 is the highest vertex on its strand, so no vertex on S or R has E > 1.
Interval arithmetic: float64 with an outward margin of 1e-12 on O(1) quantities.
Controls: blobs are planted at the two missing vertices of squares with two vertices at a corner, on the tip, ...; the
verifier must keep a box around each planted square.
"""
import json
import os
import sys
import numpy as np

EPS, KAPPA, LN2 = 1e-12, 0.01, np.log(2)
CAP = 0.02 ** (2 ** np.pi - 2) / (LN2 * np.log(50))              # sup over D <= 0.02 of (height of L)/(D lambda(D))


def mul(a, b):
    p = np.stack([a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]])
    return p.min(0), p.max(0)


add = lambda a, b: (a[0] + b[0], a[1] + b[1])
sub = lambda a, b: (a[0] - b[1], a[1] - b[0])
sq = lambda a: (np.where((a[0] <= 0) & (a[1] >= 0), 0, np.minimum(a[0] ** 2, a[1] ** 2)), np.maximum(a[0] ** 2, a[1] ** 2))
wide = lambda a, m=EPS: (a[0] - m, a[1] + m)
hit = lambda a, b: (a[0] <= b[1]) & (b[0] <= a[1])


def g(D, X):                                                     # -log of S at offset X; D log(1/D) is monotone here
    with np.errstate(divide="ignore", invalid="ignore"):
        v = -np.log(D) * np.expm1(LN2 * D * X)
    return np.where(D <= 0, 0.0, v)


def strand(D, X, ray):
    """Enclosure of the first strand over offsets X; for v1 on a ray the arm starts at offset 0 and height KAPPA/D."""
    if ray:
        f = lambda d, x: KAPPA ** (2 ** (d * x)) / d
        return wide((np.minimum(f(D[1], X[1]), f(D[1], X[0])), np.maximum(f(D[0], X[0]), f(D[0], X[1]))))
    lo = np.where(X[0] >= 0, g(D[0], X[0]), g(D[1], X[0]))
    hi = np.where(X[1] >= 0, g(D[1], X[1]), g(D[0], X[1]))
    return wide((np.exp(-hi), np.exp(-lo)))


def to_plane(D, X, E):
    r = (np.sqrt(1 + D[0] * np.minimum(E[0], 0)), np.sqrt(1 + D[1] * np.maximum(E[1], 0)))
    r = (np.minimum(r[0], 1), r[1])
    m2 = (D[1] * np.maximum(abs(X[0]), abs(X[1]))) ** 2
    x = mul(mul(r, X), (1 - m2 / 6, np.ones_like(m2)))
    q = E[0] / np.where(E[0] >= 0, 1 + r[1], 1 + r[0]), E[1] / np.where(E[1] >= 0, 1 + r[0], 1 + r[1])
    y = sub(q, mul(mul(r, mul(D, sq(X))), (0.5 * (1 - m2 / 12), 0.5 * np.ones_like(m2))))
    return wide(x), wide(y)


def to_polar(D, x, y):
    h = add((1.0, 1.0), mul(D, y))
    m2 = (D[1] * np.maximum(abs(x[0]), abs(x[1])) / h[0]) ** 2
    X = mul(mul(x, (1 / h[1], 1 / h[0])), (1 - m2 / 3, np.ones_like(m2)))
    E = add((2 * y[0], 2 * y[1]), mul(D, add(sq(x), sq(y))))
    return wide(X), wide(E)


def pieces(D, t0, t1, X, E, ray, bump):
    """Which pieces may contain the box (X, E)?"""
    s = strand(D, (np.maximum(X[0], -t0[1] if not ray else 0), np.minimum(X[1], t1[1])), ray)
    onS = (X[1] >= (0 if ray else -t0[1]) - EPS) & (X[0] <= t1[1] + EPS) & hit(E, s) & (E[0] <= 1)
    top = strand(D, t1, ray)[1]
    onJ = hit(X, t1) & (E[1] >= -EPS) & (E[0] <= top)
    low = strand(D, (0 * D[0], 0 * D[0]), True)[0] if ray else 1 - EPS
    onR = hit(X, (0 * D[0], 0 * D[0]) if ray else (-t0[1], -t0[0])) & (E[1] >= low) & (E[0] <= 1)
    onL = (E[1] >= -EPS) & (E[0] <= 1e-12)
    onB = np.zeros_like(onL)
    for b in bump or []: onB |= hit(X, b[:2]) & hit(E, b[2:])
    return onS, onJ, onR, onL, onB


def verify(ray=False, bump=None, box=None, depth=40, tol=0.0, limit=4_000_000):
    """Returns (number of boxes examined, list of undecided boxes).  tol: boxes smaller than this are left undecided."""
    Dr = (KAPPA, 2 * KAPPA) if ray else (0.0, KAPPA)
    seen, left = 0, []
    top = max(b[3] for b in bump) if bump else None
    for kind in ["S", "J", "L"] + (bump or []):
        rng = [Dr, (0.0, 0.0) if ray else (0.0, 3.0), (0.0, 3.0), (0.0, 1.0) if kind == "J" else (-0.75, 0.75)]
        if box: rng[:3] = box
        lo, hi = np.array([[r[0] for r in rng]]), np.array([[r[1] for r in rng]])
        if kind != "J":                                          # start with a fixed grid in the position of v2
            e = np.linspace(-0.75, 0.75, 31)
            lo, hi = np.repeat(lo, 30, 0), np.repeat(hi, 30, 0)
            lo[:, 3], hi[:, 3] = e[:-1], e[1:]
        scale = np.array([0.02, 1.0, 1.0, 1.0])
        for _ in range(depth):
            if len(lo) == 0: break
            seen += len(lo)
            if seen > limit: raise RuntimeError("too many boxes")
            D, t0, t1, p = [(lo[:, i], hi[:, i]) for i in range(4)]
            one, zero = np.ones(len(lo)), np.zeros(len(lo))
            if kind == "S":
                X2 = (np.maximum(p[0], 0 if ray else -t0[1]), np.minimum(p[1], t1[1])); E2 = strand(D, X2, ray)
                ok = (X2[0] <= X2[1]) & (E2[0] <= 1)
                if not ray: ok &= p[1] >= 0                      # R2: S is strictly decreasing and S(0) = 1
                X2 = np.minimum(X2[0], X2[1]), np.maximum(X2[0], X2[1])
            elif kind == "J":
                X2, E2 = t1, p; ok = p[0] <= strand(D, t1, ray)[1]
            else:
                X2, E2 = p, (zero, 1e-12 * one); ok = one > 0
                if kind != "L": E2 = kind[2] * one, kind[3] * one; ok = hit(p, kind[:2])
            x1, y1 = to_plane(D, (zero, zero), (one, one))
            x2, y2 = to_plane(D, X2, E2)
            ux, uy = sub(x2, x1), sub(y2, y1)
            side = np.sqrt(sq(ux)[0] + sq(uy)[0]), np.sqrt(sq(ux)[1] + sq(uy)[1])
            ok &= (side[1] >= 0.34) & (side[0] <= 0.51)
            X4, E4 = to_polar(D, sub(x1, uy), add(y1, ux))
            X3, E3 = to_polar(D, sub(x2, uy), add(y2, ux))
            P4, P3 = pieces(D, t0, t1, X4, E4, ray, bump), pieces(D, t0, t1, X3, E3, ray, bump)
            E13 = add((one, one), E3), add(E2, E4)               # E1 + E3 = E2 + E4
            ok &= (P3[0] | P3[1] | P3[2] | P3[3] | P3[4]) & hit(*map(wide, E13))

            def r1(Xx, height):
                """neighbours x on S or J at offset Xx, w on L (height 1e-12) or on the bump: possible?"""
                with np.errstate(divide="ignore", invalid="ignore"):
                    lam = np.where(D[1] > 0, LN2 * -np.log(D[1]), np.inf)
                if height is None: return 0.9 * Xx[0] * (KAPPA / D[1] if ray else 1) <= CAP
                return 0.9 * Xx[0] * np.maximum(D[0], 0) * lam * (KAPPA / D[1] if ray else 1) <= height
            low2 = kind not in ("S", "J")
            f4 = P4[0] | P4[1]                                   # v4 on S or J
            good = np.zeros(len(lo), bool)
            if low2:                                             # w = v2, x = v4
                good |= f4 & r1((np.maximum(X4[0], -9), X4[1]), None if kind == "L" else top)
                good |= P4[3] | P4[4]
            else:                                                # x = v2
                good |= P4[3] & r1(X2, None)
                if bump: good |= P4[4] & r1(X2, top)
                good |= f4 | P4[2]
            ok &= good
            lo, hi = lo[ok], hi[ok]
            w = (hi - lo) / scale
            fine = w.max(1) < tol if len(lo) else np.zeros(0, bool)
            left += [(kind, l.tolist(), h.tolist()) for l, h in zip(lo[fine], hi[fine])]
            lo, hi, w = lo[~fine], hi[~fine], w[~fine]
            if len(lo) == 0: break
            i = w.argmax(1); j = np.arange(len(lo)); mid = (lo[j, i] + hi[j, i]) / 2
            lo2, hi2 = lo.copy(), hi.copy(); lo2[j, i] = mid; hi2[j, i] = mid
            lo, hi = np.concatenate([lo, lo2]), np.concatenate([hi2, hi])
        left += [(kind, l.tolist(), h.tolist()) for l, h in zip(lo, hi)]
    return seen, left


def controls():
    """Plant blobs of size 0.01 at the two missing vertices of squares that have two vertices at prescribed places."""
    tol, out = 0.02, []
    def pt(D, X, E):
        r = np.sqrt(1 + D * E); return np.array([r * np.sin(D * X), r * np.cos(D * X) - 1]) / D
    def pol(D, v):
        return np.arctan2(D * v[0], 1 + D * v[1]) / D, 2 * v[1] + D * (v @ v)
    J = np.array([[0, -1], [1, 0]])
    S = lambda D, x: float(np.exp(np.log(D) * np.expm1(LN2 * D * x)))
    D = 0.005
    cases = [  # name, ray, D, tau0, tau, vertex known besides v1 (offset, height), which one it is
        ("corner arm/tip with the arm", False, D, 3, 0.45, (0.45, S(D, 0.45)), 4),
        ("corner ray/arm with corner arm/tip", False, KAPPA, 0, 0.45, (0.45, S(KAPPA, 0.45)), 4),
        ("corner arm/tip with corner tip/arm B", False, D, 3, 0, (0, 1e-13), 2),
        ("arm with the middle of the tip", False, D, 3, 0.4, (0.4, 0.6), 2),
        ("arm with a later strand", False, D, 3, 3, (0, 1e-13), 2),
        ("ray with the arm", True, 1.02 * KAPPA, 0, 3, (0.45, KAPPA ** 2 ** (0.45 * 1.02 * KAPPA) / (1.02 * KAPPA)), 4),
    ]
    for name, ray, D, t0, t1, (X, E), which in cases:
        v1, w = pt(D, 0, 1), pt(D, X, E)
        if which == 4: v4 = w; v2 = v1 - J @ (v4 - v1)
        else: v2 = w; v4 = v1 + J @ (v2 - v1)
        v3 = v2 + v4 - v1
        miss = [pol(D, v) for v in ((v2 if which == 4 else v4), v3)]
        blobs = [(x - 0.005, x + 0.005, e - 0.005, e + 0.005) for x, e in miss]
        n, left = verify(ray, blobs, [(D * 0.999, D * 1.001), (t0, t0), (t1, t1)], tol=tol)
        x2 = pol(D, v2)
        found = [b for b in left if any(b[1][3] - 1e-9 <= q <= b[2][3] + 1e-9 for q in x2)]
        far = max((min(abs(b[1][3] - q) for q in x2) for b in left), default=None)
        out.append(dict(control=name, side=float(np.hypot(*(v2 - v1))), boxes=n, undecided=len(left), planted_square_kept=bool(found),
                        distance_of_undecided_boxes=None if far is None else round(float(far), 4)))
    return out


if __name__ == "__main__":
    res = {}
    for ray in (False, True):
        n, left = verify(ray)
        res["v1 on a ray" if ray else "v1 on an arm"] = dict(boxes=n, undecided=len(left))
    res["controls"] = controls()
    print(json.dumps(res, indent=1))
    ok = all(res[k]["undecided"] == 0 for k in ("v1 on a ray", "v1 on an arm")) and all(c["planted_square_kept"] for c in res["controls"])
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "verify_coil.json"), "w"), indent=1)
    print("PASS" if ok else "FAIL"); sys.exit(not ok)
