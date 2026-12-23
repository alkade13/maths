"""Polygonal stages P_k -> gamma for curves outside (and, as controls, inside) the Liouville regular class.

Each family function returns (vertices, sigma) with complex vertices of a simple closed polygon and a list of
points sampling the non-regular locus Sigma of the limit curve (empty for controls).

Building blocks inserted in a straight edge at a centre c lying on the edge:
  s_spiral  both arms r(psi) = R (1 + psi/2)^(-1/2) run into c.  Swept area = int r^2/2 dpsi diverges
            logarithmically, so the limit is not Liouville regular at c (Asano-Ike, Thm 6.3 / Lemma 6.2).
  coil      N turns with r^2 linear in the angle ("Fermat").  One arm sweeps pi N R^2 / 2.  Coils with
            N_j R_j^2 constant accumulating at a point (or a Cantor set) make the primitive jump there.
"""
import cmath, math, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "curve_lab"))
import curves

BASE = [0, 1, 0.28 + 0.83j]                    # scalene triangle, bottom edge on the real axis
PER = 20                                       # vertices per turn


def insertion(c, d, r, turns, per=PER):
    """S-shaped double spiral in the disc |z-c| <= r(0): enters at c - r(0) d, leaves at c + r(0) d."""
    m = max(2, math.ceil(turns * per))
    arm = [r(2 * math.pi * turns * k / m) * cmath.exp(2j * math.pi * turns * k / m) for k in range(m + 1)]
    return [c - d * w for w in arm] + [c + d * w for w in reversed(arm) if abs(w) > 1e-12]


def s_spiral(c, d, R, turns):
    return insertion(c, d, lambda p: R * (1 + p / 2) ** -0.5, turns)


def coil(c, d, R, N, per=PER):
    return insertion(c, d, lambda p: R * math.sqrt(max(0.0, 1 - p / (2 * math.pi * N))), N, per)


# ---------------------------------------------------------------- Tier 1
def t1_spiral(k):
    """One S-spiral in the middle of the bottom edge, 2^k turns resolved."""
    return [BASE[0]] + s_spiral(0.5, 1, 0.3, 2 ** k) + BASE[1:], [0.5]


def t1_coils(k):
    """Coils j = 0..k with R_j = .14 * 2^(-j/2), N_j = 2^j accumulating at x0 on the bottom edge."""
    z, x, parts = [], 0.02, []
    for j in range(k + 1):
        R = 0.14 * 2 ** (-j / 2) * 0.75
        parts.append(coil(x + R, 1, R, 2 ** j))
        x += 2 * R * 1.05
    x0 = 0.02 + sum(2 * 0.105 * 2 ** (-j / 2) * 1.05 for j in range(200))
    return [BASE[0]] + sum(parts, []) + BASE[1:], [x0]


def t1_adversarial(k):
    """Rectangle-free start: an ellipse with S-spirals centred at the four vertices of its only square."""
    b, n = 0.6, 120
    s = b / math.hypot(1, b)                                   # half side of the unique square
    out, sig = [], []
    for q in range(4):
        z = [s + 1j * s, -s + 1j * s, -s - 1j * s, s - 1j * s][q]
        tan = complex(-z.imag / b ** 2, z.real)
        d = tan / abs(tan)
        t0 = math.atan2(z.imag / b, z.real)
        w = [s + 1j * s, -s + 1j * s, -s - 1j * s, s - 1j * s][(q + 1) % 4]
        t1 = math.atan2(w.imag / b, w.real)
        if t1 < t0:
            t1 += 2 * math.pi
        out += s_spiral(z, d, 0.13, 2 ** k * 0.5)
        ts = [t0 + (t1 - t0) * i / (n // 4) for i in range(1, n // 4)]
        pts = [complex(math.cos(t), b * math.sin(t)) for t in ts]
        out += [p for p in pts if abs(p - z) > 0.16 and abs(p - w) > 0.16]
        sig.append(z)
    return out, sig


# ---------------------------------------------------------------- Tier 2
def cantor_gaps(level):
    """Gaps (start, length) of the Cantor set in [0,1] that removes the open middle 0.3 of each interval."""
    I, res = [(0.0, 1.0)], []
    for j in range(level):
        g = 0.3
        res.append([(a + l * (1 - g) / 2, l * g) for a, l in I])
        I = [x for a, l in I for x in ((a, l * (1 - g) / 2), (a + l * (1 + g) / 2, l * (1 - g) / 2))]
    return res, I


def t2_cantor(k):
    """Coils in all gaps up to level k; N_j R_j^2 constant, so the limit is non-regular at every point of a
    Cantor set and has measure zero (countably many smooth arcs plus the Cantor set)."""
    gaps, _ = cantor_gaps(k + 1)
    lo, L = 0.05, 0.9
    items = []
    for lev in gaps:
        for a, l in lev:
            R = 0.45 * l * L
            items.append((lo + L * (a + l / 2), R))
    R0 = max(R for _, R in items)
    z = [BASE[0]]
    for c, R in sorted(items):
        z += coil(c, 1, R, 0.5 * (R0 / R) ** 2, 12)
    _, I = cantor_gaps(8)
    return z + BASE[1:], [lo + L * a for a, l in I] + [lo + L * (a + l) for a, l in I]


def cesaro(theta_deg):
    """Control: Koch-type curve with base angle theta, dimension log 4 / log(2 + 2 cos theta) -> 2 as theta -> 90.
    Self-similar with finite p-variation for p = dimension < 2, hence Liouville regular."""
    th = math.radians(theta_deg)
    s = 1 / (2 + 2 * math.cos(th))
    def f(k):
        z = [0, 1, 0.5 + 0.9j]
        for _ in range(k):
            w = []
            for a, b in zip(z, z[1:] + z[:1]):
                d = (b - a) * s
                w += [a, a + d, a + d + d * cmath.exp(-1j * th), b - d]
            z = w
        return z, []
    return f


# ---------------------------------------------------------------- Tier 3
def osgood_arc(depth, f=lambda n: 0.3 / (n + 1) ** 2):
    """Knopp's construction from A=0 to B=1: triangle (A,B;C) -> (A,C;D1),(C,B;D2), D1 D2 the middle fraction f_n of AB."""
    T = [(0j, 1 + 0j, 0.5 - 0.5j)]
    for n in range(depth):
        U = []
        for A, B, C in T:
            t = ((C - A) * (B - A).conjugate()).real / abs(B - A) ** 2      # foot of the altitude
            h = f(n) / 2
            U += [(A, C, A + (t - h) * (B - A)), (C, B, A + (t + h) * (B - A))]
        T = U
    return [t[0] for t in T] + [1 + 0j], sum(abs(((B - A).conjugate() * (C - A)).imag) / 2 for A, B, C in T)


def t3_osgood(k):
    arc, _ = osgood_arc(2 * k + 1)
    return arc + [1.15 + 0.7j, 0.35 + 0.95j], []


def t3_osgood_spiral(k):
    arc, _ = osgood_arc(2 * k + 1)
    a, b = 1.15 + 0.7j, 0.35 + 0.95j
    d = (b - a) / abs(b - a)
    c = (a + b) / 2
    return arc + [a] + s_spiral(c, d, 0.22, 2 ** k) + [b], [c]


# Stages whose full enumeration is too large: only squares with side >= MIN_SIDE * diam are listed (exactly).
MIN_SIDE = {("t2_cantor", 2): 0.03}

# name: (function, tier, limit Liouville regular?, max stage, description)
FAMILIES = {
    "t1_spiral": (t1_spiral, 1, False, 4, "one spiral r~u^(-1/2)"),
    "t1_coils": (t1_coils, 1, False, 3, "coils accumulating at one point"),
    "t1_adversarial": (t1_adversarial, 1, False, 3, "ellipse, spirals at the vertices of its only square"),
    "t2_cantor": (t2_cantor, 2, False, 2, "coils accumulating on a Cantor set"),
    "t3_osgood_spiral": (t3_osgood_spiral, 3, False, 3, "Osgood arc plus one spiral"),
    "t3_osgood": (t3_osgood, 3, None, 4, "Osgood arc (positive area)"),
    "control_dim1.79": (cesaro(85), 2, True, 4, "control: self-similar, dim 1.79"),
}
