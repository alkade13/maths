"""Dense strands must be round (Theorem 18.10), and a stress test on coils with irregular turns.

 1. exact: for a direction field with angle psi the determinant of the linearised square problem at a small square with centre z
    and half-diagonal d is 8 |d|^2 Re((psi_zz + 2i psi_z^2) d^2) + O(|d|^5) (polynomial identity over Q, terms up to third order in psi);
 2. arms R(theta) e^{i theta} whose turns change their shape: eccentric ellipses, rounded squares (fourfold symmetric), asymmetric
    rounded triangles, and all three alternating.  Random squares near the arm are moved onto it by Newton's method and
    CERTIFIED by Krawczyk's test.  The gap between the turns is 1/T, or tightens like 1/theta^2;
 3. controls: Fermat's spiral (R^2 linear in theta, square-free by Theorem 9.1) and the logarithmic spiral, the rigid cases of
    Theorem 18.10, give no square from the same starts; the interval test rejects a box without a root.
    (Round turns with UNEVEN gaps are printed for information; no theorem excludes squares there, and a few are found.)"""
import cmath, itertools, math, random, sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from mpmath import mp, iv, mpf
from cert import certify, krawczyk, newton
mp.dps = iv.dps = 30
OK = []


def check(name, c, info=""):
    OK.append(bool(c)); print(("PASS  " if c else "FAIL  ") + name + (f"   [{info}]" if info != "" else ""), flush=True)


# ---------- 1. the determinant ----------
class Pol(dict):                                           # polynomials: exponent tuple -> coefficient
    def __add__(a, b):
        c = Pol(a)
        for k, v in b.items():
            c[k] = c.get(k, 0) + v
            if c[k] == 0: del c[k]
        return c

    def __mul__(a, b):
        if not isinstance(b, dict): return Pol({k: v * b for k, v in a.items()} if b else {})
        c = Pol()
        for (k, v), (l, w) in itertools.product(a.items(), b.items()):
            if k[0] + l[0] > 4: continue                    # truncated: exponent 0 counts the order in |d|
            m = tuple(x + y for x, y in zip(k, l)); c[m] = c.get(m, 0) + v * w
            if c[m] == 0: del c[m]
        return c

    def __neg__(a): return a * Q(-1)
    def __sub__(a, b): return a + (-b)


def part1():
    names = "e d1 d2 x y xx xy yy a b c d".split(); n = len(names)
    g = {s: Pol({tuple(int(i == j) for j in range(n)): Q(1)}) for i, s in enumerate(names)}
    one = Pol({(0,) * n: Q(1)}); w = (g["e"] * g["d1"], g["e"] * g["d2"]); rows = []
    for _ in range(4):
        x, y = w
        p = g["x"] * x + g["y"] * y + (g["xx"] * x * x + g["xy"] * x * y * Q(2) + g["yy"] * y * y) * Q(1, 2) + g["a"] * x * x * x + g["b"] * x * x * y + g["c"] * x * y * y + g["d"] * y * y * y
        s = p - p * p * p * Q(1, 6); c = one - p * p * Q(1, 2) + p * p * p * p * Q(1, 24)
        rows.append([-s, c, y * c - x * s, x * c + y * s]); w = (-y, x)
    D = Pol()
    for q in itertools.permutations(range(4)):
        t = one * Q((-1) ** sum(q[i] > q[j] for i in range(4) for j in range(i + 1, 4)))
        for i in range(4): t = t * rows[i][q[i]]
        D = D + t
    d1, d2, X, Y = g["d1"], g["d2"], g["x"], g["y"]
    e4 = g["e"] * g["e"] * g["e"] * g["e"]
    want = e4 * (d1 * d1 + d2 * d2) * Q(2) * ((d1 * d1 - d2 * d2) * (g["xx"] - g["yy"] + X * Y * Q(4)) + d1 * d2 * Q(4) * (g["xy"] - X * X + Y * Y))
    check("determinant = 2|d|^2((d1^2-d2^2)(psi_xx-psi_yy+4 psi_x psi_y) + 4 d1 d2 (psi_xy-psi_x^2+psi_y^2)) + O(|d|^5)", not (D - want), f"{len(D)} terms")


# ---------- 2. arms ----------
def shape(c, kind, th, s):
    """radius and its derivatives in theta and s; s in [0, 1] is the depth in the coil"""
    def ell():
        k = c.mpf(16) / 25; u = 1 - k * c.cos(th) ** 2; r = c.mpf(4) / 5 / c.sqrt(u); return r, -r * k * c.sin(2 * th) / (2 * u)
    def four(): return 1 + c.cos(4 * th) * 2 / 25, -c.sin(4 * th) * 8 / 25
    def tri():
        a, b = 3 * th + c.mpf(1) / 3, 5 * th + 1; return 1 + c.cos(a) / 10 + c.cos(b) / 40, -3 * c.sin(a) / 10 - c.sin(b) / 8
    z = c.mpf(0)
    if kind == "ellipse": r, t = ell(); return r, t, z
    if kind == "fourfold": r, t = four(); return r, t, z
    if kind == "triangle": r, t = tri(); return r, t, z
    if kind == "alternating":                               # weights (1 + 2 cos(2 pi s + 2 pi j/3))/3 run through the shapes twice
        R = T = S = z
        for j, f in enumerate((ell, four, tri)):
            a = 4 * c.pi * s + 2 * c.pi * j / 3; w = (1 + c.cos(a)) / 3; r, t = f(); R += w * r; T += w * t; S -= 4 * c.pi * c.sin(a) / 3 * r
        return R, T, S
    raise ValueError(kind)


def depth(c, th, T, law):                                  # depth s(theta) and its derivative
    if law == "even": return th / (2 * c.pi * T), 1 / (2 * c.pi * c.mpf(T))
    u = 1 + 3 * th / (2 * c.pi * T); return (1 - 1 / u) * 4 / 3, 4 / (u * u) / (2 * c.pi * T)          # tightening gaps


def arm(kind, T, law):
    def f(c, th):
        s, ds = depth(c, th, T, law)
        if kind == "fermat": R = c.sqrt(1 - s * 3 / 4); dR = -3 * ds / (8 * R)
        elif kind == "log": R = c.exp(-s); dR = -ds * R
        else:
            L = 4 if kind == "alternating" else 1            # contraction, large enough that the turns are nested
            r, t, q = shape(c, kind, th, s); e = c.exp(-L * s); R = e * r; dR = e * (t + ds * (q - L * r))
        C, S = c.cos(th), c.sin(th)
        return (R * C, R * S), (dR * C - R * S, dR * S + R * C)
    return f


def nested(kind, T, law):                                  # numerical check that successive turns do not meet
    f = arm(kind, T, law); r = lambda t: math.hypot(*map(float, f(mp, mpf(t))[0]))
    return all(r(2 * math.pi * T * i / 400) > r(2 * math.pi * T * i / 400 + 2 * math.pi) for i in range(int(400 * (T - 1) / T)))


def job(a):
    kind, T, law, seed, n = a
    rng = random.Random(seed); f = arm(kind, T, law); hit = 0; sides = []
    table = [[math.hypot(*map(float, f(mp, mpf(2 * math.pi * (i + k / 24)))[0])) for i in range(T)] for k in range(24)]
    for _ in range(n):
        while True:                                         # random square in the middle of the coil
            m = cmath.rect(rng.uniform(0, 1), rng.uniform(0, 2 * math.pi)); d = cmath.rect(rng.uniform(.12, .9), rng.uniform(0, 2 * math.pi))
            u = []
            for k in range(4):
                v = m + 1j ** k * d; t = cmath.phase(v) % (2 * math.pi); row = table[int(t / (2 * math.pi) * 24)]
                i = min(range(T), key=lambda i: abs(row[i] - abs(v)))
                if not 1 < i < T - 2: break
                u.append(t + 2 * math.pi * i)
            if len(u) == 4: break
        z = certify([f] * 4, u, 1e-12, cap=.5)
        if z is None or not all(0 < x < 2 * math.pi * T for x in z): continue
        p = [complex(*map(float, f(mp, x)[0])) for x in z]
        if abs(p[0] - p[1]) > 1e-3: hit += 1; sides.append(abs(p[0] - p[1]))
    return kind, T, law, hit, n, min(sides, default=0)


def main():
    part1()
    jobs = [(k, T, law, s, 15) for k in ("ellipse", "fourfold", "triangle", "alternating", "fermat", "log") for law in ("even", "tight") for T in (24, 48, 96) for s in (0, 1)]
    with ProcessPoolExecutor(4) as ex: res = list(ex.map(job, jobs))
    tab = {}
    for k, T, law, h, n, m in res: a = tab.setdefault((k, law), {}).setdefault(T, [0, 0]); a[0] += h; a[1] += n
    for (k, law), v in tab.items():
        ctl = k in ("fermat", "log"); tot = sum(a[0] for a in v.values())
        info = ", ".join(f"T={T}: {a[0]}/{a[1]} starts" for T, a in v.items())
        if ctl and law == "tight": print(f"info  round turns, uneven gaps ({k}): {info}"); continue
        check(("control: " if ctl else "") + f"{k}, {law} gaps: " + ("no square" if ctl else "certified squares"), (tot == 0) if ctl else all(a[0] > 0 for a in v.values()) and all(nested(k, T, law) for T in v),
              info)
    f = arm("ellipse", 24, "even"); z = newton([f] * 4, [40, 41.5, 43, 44.5], cap=.5)
    from mpmath import eye
    check("control: Krawczyk's test rejects a box without a root", not krawczyk([f] * 4, [mpf(40), mpf(41.5), mpf(43), mpf(44.6)], eye(4), 1e-12))
    print("PASS" if all(OK) else "FAIL"); sys.exit(not all(OK))


if __name__ == "__main__": main()
