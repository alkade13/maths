"""Certified squares on smooth pieces: Newton's method in multiprecision, then Krawczyk's test in interval arithmetic.

A piece is a function box(u) -> ((x, y), (x', y')) that works for mpmath numbers and for mpmath intervals alike: it gets the
arithmetic context `c` (mp or iv).  A square has its vertices v0, v1, v2, v3 (counterclockwise) on four pieces."""
from mpmath import mp, iv, mpf, matrix, lu_solve, inverse


def system(c, pieces, u):
    v, d = zip(*(p(c, t) for p, t in zip(pieces, u)))
    z = c.mpf(0)
    F = [v[3][0] - v[0][0] + v[1][1] - v[0][1], v[2][0] - v[1][0] - v[3][0] + v[0][0],
         v[3][1] - v[0][1] - v[1][0] + v[0][0], v[2][1] - v[1][1] - v[3][1] + v[0][1]]
    J = [[-d[0][0] - d[0][1], d[1][1], z, d[3][0]], [d[0][0], -d[1][0], d[2][0], -d[3][0]],
         [-d[0][1] + d[0][0], -d[1][0], z, d[3][1]], [d[0][1], -d[1][1], d[2][1], -d[3][1]]]
    return F, J, v


def newton(pieces, u, steps=40, cap=None):
    """Returns the root and the inverse of the Jacobian there, or None."""
    u = [mpf(t) for t in u]
    tol = mpf(10) ** (-mp.dps * 3 // 4)
    for _ in range(steps):
        try:
            F, J, _v = system(mp, pieces, u)
            s = lu_solve(matrix(J), matrix(F))
        except (ZeroDivisionError, ValueError, TypeError): return None
        m = max(abs(x) for x in s)
        f = min(mpf(1), cap / m) if cap and m > 0 else 1
        u = [a - f * b for a, b in zip(u, s)]
        if m < tol: break
    else: return None
    try: return u, inverse(matrix(system(mp, pieces, u)[1]))
    except (ZeroDivisionError, ValueError, TypeError): return None


def krawczyk(pieces, u, Y, rad):
    """True if there is exactly one root in the box u +- rad and the square has positive side."""
    rad = [mpf(r) for r in rad] if isinstance(rad, (list, tuple)) else [mpf(rad)] * 4
    m = [iv.mpf(t) for t in u]
    X = [iv.mpf([t - r, t + r]) for t, r in zip(u, rad)]
    F = system(iv, pieces, m)[0]
    _, J, v = system(iv, pieces, X)
    for i in range(4):
        y = [iv.mpf(Y[i, j]) for j in range(4)]
        k = m[i] - sum(y[j] * F[j] for j in range(4))
        for l in range(4):
            k += ((1 if i == l else 0) - sum(y[j] * J[j][l] for j in range(4))) * (X[l] - m[l])
        if not (k.a > X[i].a and k.b < X[i].b): return False
    return ((v[1][0] - v[0][0]) ** 2 + (v[1][1] - v[0][1]) ** 2).a > 0


def certify(pieces, u, rad, cap=None):
    q = newton(pieces, u, cap=cap)
    if q is None or not krawczyk(pieces, q[0], q[1], rad): return None
    return q[0]
