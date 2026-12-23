"""An infinite chain of linked coils without squares across discs (Theorem 18.6), and its simultaneous trimming.

Discs: centres P = {3^-n x : x in {1, (2+i)/3, (2-i)/3}}.  z_n = 3^-n, a_n = 3^-n (2+i)/3, b_n = 3^-n (2-i)/3, and
Q_n = (z_n, a_n, z_{n+1}, b_n) is a square.  Q_n and Q_{n+1} share the vertex z_{n+1}: the chain links all scales.
In the disc about x sits x + r x e^{i alpha_x} Gamma_T, Gamma_T the coil of Theorem 9.2 (radii sqrt(1 + 100^(-2^t))).

 1. exact arithmetic: Q_n is a square, the discs are disjoint, and four of them (or three and a neighbourhood of 0) can hold
    one vertex each of a square only if their centres are the vertices of some Q_n;
 2. interval arithmetic: the constant E of Lemma 18.5, and the inequalities used in the proof;
 3. positive controls: if one coil is shortened alone, or if the phases of a_n and b_n are equal, there ARE squares (certified)."""
import itertools, os, sys
from fractions import Fraction as F
from mpmath import mp, iv, mpf, mpc, matrix
from cert import certify
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "endgame_lab"))

mp.dps = 200; iv.dps = 200
R = F(1, 100)                                    # r
R1 = F(1011, 100000)                             # upper bound for r sqrt(1.02)
OK = []


def check(name, c, info=""):
    OK.append(bool(c)); print(("PASS  " if c else "FAIL  ") + name + (f"   [{info}]" if info != "" else ""), flush=True)


# ---------- 1. exact arithmetic in Q(i) ----------
fl = lambda x: "%.3g" % float(x.b if hasattr(x, 'b') else x)
mul_i = lambda p: (-p[1], p[0])
add = lambda p, q: (p[0] + q[0], p[1] + q[1])
sub = lambda p, q: (p[0] - q[0], p[1] - q[1])
n2 = lambda p: p[0] ** 2 + p[1] ** 2


def up(x):                                       # rational upper bound for sqrt(x)
    s = F(int((float(x) ** .5 + 1e-9) * 10 ** 12) + 1, 10 ** 12); assert s * s >= x
    return s


def exact(lam=F(1, 3), N=12, base=None):
    base = base or [("z", (F(1), F(0))), ("a", (F(2, 3), F(1, 3))), ("b", (F(2, 3), F(-1, 3)))]
    pts = {(k, n): (x * lam ** n, y * lam ** n) for k, (x, y) in base for n in range(N)}
    ids, tail = list(pts), ("0", 0)
    pts[tail] = (F(0), F(0))
    eps = {i: R1 * up(n2(pts[i])) for i in ids}
    eps[tail] = lam ** N * 2                      # contains all discs with n >= N
    dis = all(n2(sub(pts[i], pts[j])) > (eps[i] + eps[j]) ** 2 for i, j in itertools.combinations(ids + [tail], 2))
    hits = set()
    for p in [i for i in ids if i[1] == 0]:        # p: vertex with n = 0
        for q in ids + [tail]:
            if q == p: continue
            w = mul_i(sub(pts[q], pts[p])); a, b = add(pts[p], w), add(pts[q], w)
            near = lambda c, e: [i for i in ids + [tail] if n2(sub(pts[i], c)) <= (e + eps[i]) ** 2]
            for s in near(a, F(3, 2) * eps[p] + eps[q]):
                for t in near(b, F(3, 2) * eps[q] + eps[p]):
                    if len({p, q, s, t}) >= 2: hits.add(frozenset((p, q, t, s)))
    return dis, hits


def is_square(p, q, r, s):
    w = mul_i(sub(q, p)); return s == add(p, w) and r == add(q, w)


def part1():
    z, a, z1, b = (F(1), F(0)), (F(2, 3), F(1, 3)), (F(1, 3), F(0)), (F(2, 3), F(-1, 3))
    check("Q_0 = (1, (2+i)/3, 1/3, (2-i)/3) is a square", is_square(z, a, z1, b))
    dis, hits = exact()
    want = {frozenset({("z", 0), ("a", 0), ("z", 1), ("b", 0)})}
    check("discs are pairwise disjoint and do not contain 0", dis)
    # every square has a vertex in a disc of largest index range; after rescaling this is n = 0
    good = all(any(is_q(h, n) for n in range(0, 2)) for h in hits)
    check("a square with vertices in the discs, not all in one, has them in the four discs of one Q_n", good and want <= hits, f"{len(hits)} classes")
    _, h2 = exact(base=[("z", (F(1), F(0))), ("a", (F(0), F(1))), ("b", (F(1), F(1)))])
    check("control: discs at 1, i, 1+i are linked with all small discs", any(("0", 0) in h for h in h2))


def round5():
    """The arrangement of Proposition 17.14 contains triples x, (1+i)x, ix.  The fourth vertex of that square is the bad point 0,
    so for every r > 0 three coils there are linked with all sufficiently small discs, and not only by exact squares."""
    from resonance import ladder, times_i, times_unit, times_unit_inv, value, norm2, add as plus
    S, _ = ladder(64); S = set(S)

    def rep(x):
        while value(norm2(x)) < 1: x = times_unit_inv(x)
        while value(norm2(x)) >= 5.8284271247: x = times_unit(x)
        return x
    n = sum(rep(times_i(x)) in S and rep(plus(x, times_i(x))) in S for x in S)
    check("Round 5 arrangement: orbits x with x, ix, (1+i)x all present (fourth vertex 0)", n > 0, f"{n} of {len(S)}")


def is_q(h, n): return h == frozenset({("z", n), ("a", n), ("z", n + 1), ("b", n)}) or (n == 1 and h == frozenset({("z", 0), ("a", 0), ("z", 1), ("b", 0)}))


# ---------- 2. the constant E ----------
def offsets():
    """All squares with |e_k|^2 = 1 + d_k, 0 <= d_k <= 1/50, e_k = (v_k - x_k)/(r x_k): enclosures of arg e_k - arg e_0
    minus its value for d = 0, for both families."""
    H = iv.mpf([0, mpf(1) / 50]); de = iv.atan2(iv.mpf(3), iv.mpf(4)); worst = mpf(0)
    M = 6
    cells = [iv.mpf([mpf(i) / (50 * M), mpf(i + 1) / (50 * M)]) for i in range(M)]
    for d1, d2, d3 in itertools.product(cells, repeat=3):
        d0 = 5 * (d1 + d3) / 9 - d2 / 9
        if d0.b < 0 or d0.a > H.b: continue
        d0 = iv.mpf([max(d0.a, 0), min(d0.b, H.b)])
        g, c2 = d2 - d0, -5 * (d1 - d3) / 8
        B, K = 1 + d2 - g / 2, 9 * (g * g if g.a > 0 or g.b < 0 else iv.mpf([0, max(abs(g.a), abs(g.b)) ** 2])) / 64
        K += iv.mpf([0 if c2.a <= 0 <= c2.b else min(abs(c2.a), abs(c2.b)) ** 2, max(abs(c2.a), abs(c2.b)) ** 2])
        root = iv.sqrt(B * B - 16 * K / 9)
        big = (B + root) * 9 / 8
        for fam, Q in ((1, 2 * K / (B + root)), (2, big)):   # small root in the stable form
            c1 = Q / 3 - 3 * g / 8
            p2 = 1 + d2 + 2 * c1 - Q
            p = iv.sqrt(p2); q = (c1 / p, c2 / p)
            e = []
            for tx, ty in ((iv.mpf(1) / 3, iv.mpf(0)), (iv.mpf(1) / 5, iv.mpf(2) / 5), (iv.mpf(-1), iv.mpf(0)), (iv.mpf(1) / 5, iv.mpf(-2) / 5)):
                e.append((p + tx * q[0] - ty * q[1], tx * q[1] + ty * q[0]))
            ref = [0, 0, 0, 0] if fam == 1 else [0, de, iv.pi, -de]
            ph = [ (iv.atan2(y, x) if x.a > 0 else iv.atan2(-y, -x) + iv.pi) - w for (x, y), w in zip(e, ref)]
            for i in range(4):
                for j in range(i):
                    o = ph[i] - ph[j]; worst = max(worst, abs(o.a), abs(o.b))
    return worst


def part2():
    E = offsets()
    check("angles: |arg e_i - arg e_j - offset| <= E < 0.12 if all d_k <= 1/50", E < mpf("0.12"), "E <= " + fl(E))
    E = iv.mpf("0.12"); de = iv.atan2(iv.mpf(3), iv.mpf(4)); s = iv.pi / 2 - de / 2; two = lambda x: iv.exp(x * iv.log(2)); K = lambda x: iv.exp(-x * iv.log(100))
    sep = s - E
    check("(I) strands of opposite sign never tie: 100^-(2^(s-E)-1) < 1/10", K(two(sep) - 1).b < mpf(1) / 10, fl(K(two(sep) - 1)))
    check("(I) rays: d(s-E) < 1/1000", K(two(sep)).b < mpf(1) / 1000, fl(K(two(sep))))
    check("(II) caps of z: d(tau+2 pi) < d(tau+pi)/10 for tau >= 2", K(two(2 + 2 * iv.pi) - two(2 + iv.pi)).b < mpf(1) / 10)
    x = 4 * (two(sep) - two(de + E))
    check("(II) caps of a, b, case A: 2 d(tau+s-E) < d(tau+delta+E) for tau >= 2", (2 * K(x)).b < 1, fl(2 * K(x)))
    x = 4 * (1 - two(-sep))
    check("(II) caps of a, b, case B: d(tau) < d(tau-s+E)/10 and d(2) < 1/1000", K(x).b < mpf(1) / 10 and K(iv.mpf(4)).b < mpf(1) / 1000, fl(K(x)))


# ---------- 3. positive controls ----------
def arm(x, al, sign):
    def f(c, t):
        X, Y = c.mpf(x[0].numerator) / x[0].denominator, c.mpf(x[1].numerator) / x[1].denominator
        p = c.exp(t * c.log(2)); d = c.exp(-p * c.log(100)); r = c.sqrt(1 + d)
        rr = -d * c.log(100) * p * c.log(2) / (2 * r)
        th = t + al(c); C, S = sign * c.cos(th), sign * c.sin(th)
        e = (r * C, r * S); de = (rr * C - r * S, rr * S + r * C); q = c.mpf(1) / 100
        return (X + q * (X * e[0] - Y * e[1]), Y + q * (X * e[1] + Y * e[0])), (q * (X * de[0] - Y * de[1]), q * (X * de[1] + Y * de[0]))
    return f


def cap(x, al, T):                               # radial segment, parameter log2 of -log_100(d)
    def f(c, t):
        X, Y = c.mpf(x[0].numerator) / x[0].denominator, c.mpf(x[1].numerator) / x[1].denominator
        p = c.exp(t * c.log(2)); d = c.exp(-p * c.log(100)); r = c.sqrt(1 + d); rr = -d * c.log(100) * p * c.log(2) / (2 * r)
        th = c.mpf(T) + al(c); C, S = c.cos(th), c.sin(th); q = c.mpf(1) / 100
        return (X + q * r * (X * C - Y * S), Y + q * r * (X * S + Y * C)), (q * rr * (X * C - Y * S), q * rr * (X * S + Y * C))
    return f


X4 = [(F(1), F(0)), (F(2, 3), F(1, 3)), (F(1, 3), F(0)), (F(2, 3), F(-1, 3))]
DE = lambda c: c.atan2(c.mpf(3), c.mpf(4))
AL = [lambda c: c.pi / 2, lambda c: DE(c) / 2, lambda c: c.pi / 2, lambda c: c.pi - DE(c) / 2]
LINK = "a shortened alone to depth %s: a square with a vertex on the new cap"


def cap_square(k, T, al, depth):
    """Square of family 1 with vertex k on the cap at depth T of coil k; the others on their strands: the neighbour strand
    in the window (T, T+pi), all others at most `depth[j]` deep.  Returns the certified parameters or None."""
    ph = T + al[k](mp)
    W = [mpf(x[0].numerator) ** 2 / x[0].denominator ** 2 + mpf(x[1].numerator) ** 2 / x[1].denominator ** 2 for x in X4]
    d = lambda t: mpf(100) ** (-(2 ** t))

    def strand(j, lo):                           # first strand of coil j below depth lo at angle ph
        A = (ph - al[j](mp)) % (2 * mp.pi); B = (A - mp.pi) % (2 * mp.pi); c = []
        for s, t in ((1, A), (-1, B)):
            while t <= lo: t += 2 * mp.pi
            if t <= depth[j] + (0 if s == 1 else mp.pi): c.append((t, s))
        return min(c) if c else None
    for n in (1, 3):                             # neighbour that carries the first strand below T
        j, j2, o = (k + n) % 4, (k - n) % 4, (k + 2) % 4
        sj = strand(j, T)
        if sj is None or sj[0] > T + mp.pi: continue
        s2, so = strand(j2, sj[0]), strand(o, sj[0])
        if s2 is None or so is None: continue
        S = (W[j] * d(sj[0]) + W[j2] * d(s2[0]) - W[o] * d(so[0])) / W[k]
        if not d(T + mp.pi) < S < d(T): continue
        u, pc = [None] * 4, [None] * 4
        for i, st in ((j, sj), (j2, s2), (o, so)): u[i], pc[i] = st[0], arm(X4[i], al[i], st[1])
        u[k] = mp.log(-mp.log(S) / mp.log(100)) / mp.log(2); pc[k] = cap(X4[k], al[k], T)
        rad = [mpf(10) ** -30 * d(max(u))] * 4
        q = certify(pc, u, rad)
        if q is not None and T < q[k] < T + mp.pi: return q
    return None


def part3():
    for T in ("2", "2.5", "3.1"):                 # depths: b as before (T + 2 pi), z_n, z_{n+1} deeper
        depth = [30, mpf(T), 30, 30]
        old, mp.dps, iv.dps = mp.dps, 900, 900
        q = cap_square(1, mpf(T), AL, depth)
        mp.dps = iv.dps = old
        check("control: " + LINK % T, q is not None, "" if q is None else "t = " + ", ".join(mp.nstr(t, 5) for t in q))
    al = [AL[0], AL[1], AL[2], AL[1]]              # equal phases of a and b instead of opposite ones
    mp.dps = iv.dps = 900
    q = cap_square(1, mpf(2), al, [20, mpf(2), 20, mpf(2)])
    check("control: a and b equally deep but with equal phases: square on the cap of a", q is not None)
    q = cap_square(1, mpf(2), AL, [20, mpf(2), 20, mpf(2)])
    check("locked phases and equal depth: no such square", q is None)


if __name__ == "__main__":
    part1(); round5(); part2(); part3()
    print("PASS" if all(OK) else "FAIL"); sys.exit(not all(OK))
