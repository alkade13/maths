"""Polygonal approximations of multi-scale Jordan curves (deterministic).

Every generator returns a list of complex vertices.  `to_int` rounds to the
integer grid used by the exact square finder.
"""
import cmath, math, random

SCALE = 2 ** 26          # integer half-width used for export


def to_int(z, half=None):
    """Scale so that max(|x|,|y|) = SCALE; return (int vertices, scale factor)."""
    half = half or max(max(abs(w.real), abs(w.imag)) for w in z)
    f = SCALE / half
    out = []
    for w in z:
        p = (round(w.real * f), round(w.imag * f))
        if not out or out[-1] != p:
            out.append(p)
    if out[0] == out[-1]:
        out.pop()
    return out, f


def ellipse(n=200, b=0.6, rot=0.1):
    return [cmath.exp(1j * rot) * complex(math.cos(t), b * math.sin(t))
            for t in (2 * math.pi * (k + .3) / n for k in range(n))]


def circle(n=101):
    return [cmath.exp(2j * math.pi * k / n) for k in range(n)]


def triangle(base=1.0, height=0.8, apex=0.35):
    return [0, base, complex(apex * base, height)]


SCALENE = [0, 1, 0.28 + 0.83j]          # base triangle with no symmetry


def snowflake(depth, base=SCALENE, h=math.sqrt(3) / 6):
    """Koch-type snowflake; h = bump height / edge length (outward bumps)."""
    z = list(map(complex, base))
    for _ in range(depth):
        w = []
        for a, b in zip(z, z[1:] + z[:1]):
            d = b - a
            w += [a, a + d / 3, a + d / 2 - 1j * h * d, a + 2 * d / 3]
        z = w
    return z


def spiral_pair(alpha, theta=1.1, u0=2.0, turns=6, per_turn=48):
    """Double spiral z_pm(u) = u^-alpha exp(i(u +- theta/2)), u >= u0, joined by a circular
    arc outside; the infinite tail beyond `turns` turns is replaced by one segment."""
    f = lambda u, s: u ** -alpha * cmath.exp(1j * (u + s * theta / 2))
    U = [u0 + 2 * math.pi * k / per_turn for k in range(turns * per_turn + 1)]
    arc = [u0 ** -alpha * cmath.exp(1j * (u0 + theta / 2 + (2 * math.pi - theta) * k / per_turn))
           for k in range(1, per_turn)]
    # counter-clockwise: along the outer arc from z_+(u0) to z_-(u0), in along z_-, out along z_+
    return [f(U[0], 1)] + arc + [f(u, -1) for u in U] + [f(u, 1) for u in reversed(U[1:])]


def lipschitz_pair(L, n=24, seed=1):
    """Union of two graphs over [0,1]: slopes +-L on a random fine partition."""
    r = random.Random(seed)
    def graph(sign):
        xs = sorted(r.random() for _ in range(n))
        xs = [0.0] + xs + [1.0]
        y, ys = 0.0, [0.0]
        for a, b in zip(xs, xs[1:]):
            s = L * (b - a)
            up = y + s <= L * (1 - b) and (y - s < 0.02 * L or r.random() < 0.5)
            if not up and y - s <= 0.0:
                s = min(y * 0.5, L * (b - a))
            y = y + s if up else y - s
            ys.append(y)
        ys[-1] = 0.0
        # enforce the Lipschitz bound at the right endpoint
        for i in range(len(xs) - 2, 0, -1):
            ys[i] = min(ys[i], ys[i + 1] + L * (xs[i + 1] - xs[i]))
        return [complex(x, sign * max(v, 0)) for x, v in zip(xs, ys)]
    up, lo = graph(1), graph(-1)
    return lo + up[-2:0:-1]


def quasicircle(depth, ratio=0.25, seed=3, base=SCALENE):
    """Random midpoint displacement, |displacement| <= ratio * edge."""
    r = random.Random(seed)
    z = list(map(complex, base))
    for _ in range(depth):
        w = []
        for a, b in zip(z, z[1:] + z[:1]):
            w += [a, (a + b) / 2 + 1j * (b - a) * ratio * (2 * r.random() - 1)]
        z = w
    return z


FAMILIES = {
    "ellipse": lambda d: ellipse(25 * 2 ** d),
    "snowflake_h.289": lambda d: snowflake(d),
    "snowflake_h.2": lambda d: snowflake(d, h=0.2),
    "quasicircle_.25": lambda d: quasicircle(d + 2, 0.25),
    "quasicircle_.33": lambda d: quasicircle(d + 2, 0.33, seed=7),
    "spiral_a1": lambda d: spiral_pair(1.0, turns=2 ** d),
    "spiral_a.5": lambda d: spiral_pair(0.5, turns=2 ** d),
    "spiral_a.25": lambda d: spiral_pair(0.25, turns=2 ** d),
    "lipschitz_L1": lambda d: lipschitz_pair(1.0, 6 * 2 ** d),
    "lipschitz_L2.4": lambda d: lipschitz_pair(2.4, 6 * 2 ** d),
    "lipschitz_L5": lambda d: lipschitz_pair(5.0, 6 * 2 ** d),
}
