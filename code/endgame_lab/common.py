"""Shared helpers: exact squares of a polygon (Rust finder), their action, the sweep-out width."""
import heapq, json, math, os, subprocess, tempfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "..", "square_finder", "target", "release", "square_finder")


def squares(pts, scale=10**6, min_side=0):
    """All inscribed squares of the closed polygon `pts` (floats, rounded to integers / scale), exactly.
    Returns (integer polygon, finder output)."""
    P = [(round(x * scale), round(y * scale)) for x, y in pts]
    P = [p for i, p in enumerate(P) if p != P[i - 1]]
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write("\n".join(f"{x} {y}" for x, y in P))
    try:
        r = subprocess.run([BIN, f.name, "--json", "--top", "100000000", "--min-side", str(min_side)],
                           capture_output=True, text=True, check=True)
    finally:
        os.unlink(f.name)
    return P, json.loads(r.stdout)


def cross(a, b): return a[0] * b[1] - a[1] * b[0]


def area2(P): return sum(cross(P[i - 1], P[i]) for i in range(len(P)))


def action(P, sq):
    """The action of a square with vertices v1..v4, IN THE ORDER AROUND THE SQUARE, as an exact rational: the two loops
    v1->v2->c and v3->v4->c, where v->w runs along P, in units of the area of P, reduced to [0, 1/2]."""
    n = len(P)
    A = F(area2(P))
    v = [(e, F(t)) for e, t in zip(sq["edges"], sq["t"])]
    pt = lambda e, t: tuple(F(P[e][i]) + t * (P[(e + 1) % n][i] - P[e][i]) for i in (0, 1))
    w = [pt(e, t) for e, t in v]
    assert all(w[0][i] + w[2][i] == w[1][i] + w[3][i] for i in (0, 1)), "vertices are not in the order around the square"
    c = tuple(sum(x[i] for x in w) / 4 for i in (0, 1))

    def loop(i, j):
        e0, e1 = v[i][0], v[j][0]
        if v[j] < v[i]: e1 += n
        path = [w[i]] + [P[k % n] for k in range(e0 + 1, e1 + 1)] + [w[j]]
        q = [(x[0] - c[0], x[1] - c[1]) for x in path]
        return sum(cross(q[k], q[k + 1]) for k in range(len(q) - 1))
    a = (loop(0, 1) + loop(2, 3)) / A
    a -= math.floor(a)
    return min(a, 1 - a)


def width(pts, m=None):
    """Sweep-out width: min over paths (s,t) from the diagonal t=s to t=s+n of the largest |z_s - z_t| (on a grid,
    every edge divided into m parts; an upper bound up to the step)."""
    if m and m > 1:
        pts = [(p[0] + (q[0] - p[0]) * j / m, p[1] + (q[1] - p[1]) * j / m) for p, q in zip(pts, pts[1:] + pts[:1]) for j in range(m)]
    n = len(pts)
    d = lambda i, j: math.dist(pts[i % n], pts[j % n])
    best, heap = {}, []
    for i in range(n):
        best[(i, 0)] = 0.0
        heap.append((0.0, i, 0))
    heapq.heapify(heap)
    while heap:
        b, i, k = heapq.heappop(heap)
        if k == n:
            return b
        if b > best[(i, k)]:
            continue
        for ni, nk in (((i + 1) % n, k - 1), ((i - 1) % n, k + 1), (i, k + 1), (i, k - 1)):
            if 0 <= nk <= n:
                nb = max(b, d(ni, ni + nk))
                if nb < best.get((ni, nk), math.inf):
                    best[(ni, nk)] = nb
                    heapq.heappush(heap, (nb, ni, nk))
