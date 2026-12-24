"""Library of the s4_*.py scripts (Round 8, Stage 4): the geodesic zipper of Marshall and Rohde with certified evaluation, the labyrinth,
and exact polygon tools.  Not a script by itself; s4_controls.py tests it.

The zipper.  For real numbers beta, c > 0 the map
     g(w) = L/(1 + beta L),  L = sqrt(w^2 - c^2) (root in H),
is conformal from the upper half plane H onto H minus an arc of the hyperbolic geodesic from 0 to the point a = ic/(1 + i beta c).  The first map is
g_1(w) = (z_1 + w^2 z_0)/(1 + w^2), from H onto the complement of the segment [z_0,z_1].  So for ANY numbers beta_k, c_k > 0, x_0 the composition
g_1 o g_2 o ... o g_n maps H onto the complement of a simple arc, and the two sides of the geodesic from 0 to x_0 are mapped onto the two sides
Omega, Omega' of a Jordan curve through the points z_k = g_1 o ... o g_k(0) in this order.  This gives Phi: disc -> Omega.
   Parameters (floating point): beta_k = Re a/|a|^2, c_k = |a|^2/Im a, a = image of the k-th data point under the inverse of the maps before.
They are rounded to dyadic numbers, and from then on they are EXACT: Omega is defined by them.
   Evaluation (certified): each g_k is a contraction of the hyperbolic metric |dw|/Im w (Schwarz-Pick).  So the hyperbolic error of the result
is at most the sum of the rounding errors of the steps, each divided by Im w.  The last map g_1 has a pole
(its image is a neighbourhood of infinity), so Koebe's bound for the density is applied after z -> 1/(z-z_0): with K = |z-z_1| (e^(2 eta)-1)/|z_1-z_0|
the Euclidean error is at most K |z-z_0|/(1-K).  This is the function Zipper.error; the factor of eta is about 900 for the labyrinth.
Class Zipper returns eta with every value.  Certified: values of Phi, and that Omega passes within 1e-20 of the data points.  Not certified: how close Omega is
to the target domain between the data points, and the prevertices (floating point, relative error estimated by a second precision).

Environment: S4_OUT = folder for the cache (zipper constants, sampled curves); default: <temp>/s4_cache."""
import cmath, json, math, os, pickle, sys, tempfile, time
import numpy as np
from flint import arb, acb, fmpz, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "round7_lab"))
OUT = os.environ.get("S4_OUT", os.path.join(tempfile.gettempdir(), "s4_cache"))
os.makedirs(OUT, exist_ok=True)
SCALE = 1 << 25                                              # the square finder accepts |coordinate| <= 2^27
LOG = []


def check(ok, text):
    LOG.append(bool(ok)); print("PASS" if ok else "FAIL", " " + text, flush=True); return bool(ok)


def finish():
    print(("PASS" if all(LOG) else "FAIL") + "  (%d of %d checks)" % (sum(LOG), len(LOG)), flush=True)
    raise SystemExit(0 if all(LOG) else 1)


class prec:
    """with prec(bits): working precision of Arb."""
    def __init__(s, p): s.p = p
    def __enter__(s): s.old, ctx.prec = ctx.prec, s.p
    def __exit__(s, *a): ctx.prec = s.old


# ------------------------------------------------------------------ balls
def times_i(z): return acb(-z.imag, z.real)
def abs2(z): return z.real * z.real + z.imag * z.imag
def fl(x): return float(x.mid())
def cx(z): return complex(fl(z.real), fl(z.imag))
def ln(x): return float(x.mid().log().mid())                 # log of a positive ball, also if it underflows in double precision
def rad(z): return max(float(z.real.rad()), float(z.imag.rad()))
def pk(x): return tuple(tuple(int(t) for t in y.man_exp()) for y in (x.mid(), x.rad()))


def unpk(p):
    (a, b), (c, d) = p; m = arb(fmpz(a)) * arb(2) ** b if a else arb(0)
    return arb(m, arb(fmpz(c)) * arb(2) ** d) if c else m


def g1(w, z0, z1): q = w * w; return (z1 + q * z0) / (1 + q)


class Zipper:
    """Conformal map of the unit disc onto the domain Omega inside the zipper curve through the points pts (integers, unit 1/SCALE)."""
    hint, calls = 200, 0
    BLOCK = 24                                                 # steps of ball arithmetic between two midpoints

    def __init__(s, pts, base=(0, 0), bits=1000, key=None):
        s.pts, s.base, s.bits, s.n = [tuple(p) for p in pts], base, bits, len(pts) - 1
        s.z0, s.z1 = s.pt(s.pts[0]), s.pt(s.pts[1]); path = key and os.path.join(OUT, key + ".zip.pkl")
        with prec(bits):
            if path and os.path.exists(path):
                d = pickle.load(open(path, "rb"))
                if d["id"] == (s.pts, bits, base):
                    s.F = [tuple(map(unpk, t)) for t in d["F"]]; s.x0 = unpk(d["x0"]); s.side = d["side"]; s.w0 = acb(*map(unpk, d["w0"]))
                    s.pre = [unpk(x) for x in d["pre"]]; s.time = d["time"]; return
            t0 = time.time(); s.build(); s.time = time.time() - t0
            if path:
                pickle.dump(dict(id=(s.pts, bits, base), F=[tuple(map(pk, t)) for t in s.F], x0=pk(s.x0), side=s.side, w0=(pk(s.w0.real), pk(s.w0.imag)),
                                 pre=[pk(x) for x in s.pre], time=s.time), open(path, "wb"))

    @staticmethod
    def pt(p): return acb(arb(p[0]) / SCALE, arb(p[1]) / SCALE)

    # ---- floating point part: parameters and prevertices.  Radii are dropped.
    def back(s, z, k=None):
        """Inverse of g_1 o ... o g_k at z."""
        w = times_i(((z - s.z1) / (z - s.z0)).sqrt()); i = 0
        for beta, c, c2 in (s.F if k is None else s.F[:k]):
            L = w / (1 - w * beta); w = (-(L * L + c2)).sqrt(); w = acb(-w.imag, w.real); i += 1
            if not i & 15: w = w.mid()
        return w.mid()

    @staticmethod
    def real_step(x, f): L = x / (1 - x * f[0]); r = (L * L + f[2]).sqrt().mid(); return r if L > 0 else -r

    def build(s):
        s.F = []
        for k in range(2, s.n + 1):
            a = s.back(s.pt(s.pts[k])); q = abs2(a)
            if not a.imag > 0: raise ArithmeticError("data point %d: Im a <= 0" % k)
            c = (q / a.imag).mid(); s.F.append(((a.real / q).mid(), c, c * c))
        b = 1 / s.F[0][0]; r = (b * b + s.F[0][2]).sqrt(); x = (-r if b > 0 else r).mid()                # z_0: infinity -> -b -> ...
        for f in s.F[1:]: x = s.real_step(x, f)
        s.x0 = x; w = s.back(s.pt(s.base)); L = w / (1 - w / x); s.side = 1 if L.real > 0 else -1
        s.w0 = (L * L * s.side).mid(); s.pre = []
        for k in range(1, s.n):                              # prevertices of z_1..z_{n-1} seen from Omega; z_0 -> infinity, z_n -> 0
            hit = []
            for x in (s.F[k - 1][1], -s.F[k - 1][1]):
                for g in s.F[k:]: x = s.real_step(x, g)
                l = x / (1 - x / s.x0)
                if (l > 0) == (s.side > 0): hit.append((l * l * s.side).mid())
            if len(hit) != 1: raise ArithmeticError("prevertex %d: sides not separated" % k)
            s.pre.append(hit[0])
        s.pre.append(arb(0))

    # ---- certified part
    def steps(s, w, k, eta, deriv=None):
        """g_2 o ... o g_(k+1) at the exact point w in H.  Returns a midpoint, a float eta that is at least the hyperbolic error plus the sum of the
        relative rounding errors of the derivative, and the derivative (relative error: see s4_spectrum.LevelPiece)."""
        i = 0
        for j in range(k - 1, -1, -1):
            beta, c, _ = s.F[j]
            if deriv is not None: v = w
            r = ((c - w) * (c + w)).sqrt(); L = acb(-r.imag, r.real)
            if deriv is None: w = L / (1 + L * beta)
            else: q = 1 / (1 + L * beta); w = L * q; deriv = deriv * v / L * q * q
            i += 1
            if i == s.BLOCK or j == 0:
                i = 0; h = w.imag.lower()
                if not h > 0: return None, float("inf"), None
                e = (w.real.rad() + w.imag.rad()) / h; eta += float(e.upper()) * 1.001 + 1e-300; w = w.mid()
                if deriv is not None: eta += float(((deriv.real.rad() + deriv.imag.rad()) / abs(deriv.mid())).upper()) * 1.001; deriv = deriv.mid()
        return w, eta, deriv

    def value(s, w, eta=0.0, deriv=False):
        """w in H (a small ball) -> (z, eta[, dz/dw]).  z is a midpoint; the true value is within hyperbolic distance eta of it."""
        e = (w.real.rad() + w.imag.rad()) / w.imag.lower(); eta += float(e.upper()) * 1.001; w = w.mid()
        L = w.sqrt()
        if s.side < 0: L = times_i(L)
        q = 1 / (1 + L / s.x0); D = L / w / 2 * q * q if deriv else None; w = L * q
        if not w.imag.lower() > 0: return None, float("inf"), None
        e = (w.real.rad() + w.imag.rad()) / w.imag.lower(); eta += float(e.upper()) * 1.001; w = w.mid()
        w, eta, D = s.steps(w, len(s.F), eta, D)
        if w is None: return None, eta, None
        z = g1(w, s.z0, s.z1)
        return z, eta, (D * 2 * w * (s.z0 - s.z1) / (1 + w * w) ** 2 if deriv else None)

    def tip(s, k):
        """Certified position of the k-th point of the zipper curve, k = 2..n."""
        beta, c, _ = s.F[k - 2]; L = times_i(acb(c)); w = L / (1 + L * beta); e = (w.real.rad() + w.imag.rad()) / w.imag.lower()
        w, eta, _ = s.steps(w.mid(), k - 2, float(e.upper()) * 1.001); return g1(w, s.z0, s.z1), eta

    def error(s, z, eta):
        """Upper bound (float) for the Euclidean error of a value z with hyperbolic error eta; see the header."""
        with prec(128):
            z = acb(z); K = abs(z - s.z1) * arb(2 * eta).expm1() / abs(s.z1 - s.z0)
            if not K < .5: return float("inf")
            return float((K * abs(z - s.z0) / (1 - K) + z.real.rad() + z.imag.rad()).upper()) * 1.001 + 1e-300

    def disc_to_H(s, zeta): return (s.w0 - s.w0.conjugate() * zeta) / (1 - zeta)

    def polar(s, t, delta, tol=1e-12, deriv=False):
        """Phi((1-delta) e^{2 pi i t}) for exact numbers t, delta.  The precision is raised until eta <= tol.  Returns z, eta[, dz/dzeta]."""
        bits = s.hint; s.calls += 1
        if not s.calls % 32: bits = max(128, bits - 64)                        # try less from time to time
        while True:
            with prec(bits):
                ze = acb(2 * t).exp_pi_i() * (1 - delta); w = s.disc_to_H(ze)
                if w.imag > 0:
                    z, eta, D = s.value(w, deriv=deriv)
                    if eta <= tol:
                        s.hint = bits
                        return (z, eta, D * (s.w0 - s.w0.conjugate()) / (1 - ze) ** 2) if deriv else (z, eta)
            bits += 64
            if bits > 3 * s.bits: raise ArithmeticError("no precision left")

    def inverse(s, z):
        """Phi^{-1}(z) and 1 - |Phi^{-1}(z)|^2, floating point; the last value is the certified residual |Phi(result) - z| (without eta)."""
        with prec(s.bits):
            w = s.back(z); L = w / (1 - w / s.x0)
            if (L.real > 0) != (s.side > 0): raise ArithmeticError("point is outside")
            w = (L * L * s.side).mid(); d = w - s.w0.conjugate(); y, eta, _ = s.value(w)
            return (w - s.w0) / d, 4 * w.imag * s.w0.imag / abs2(d), (abs(cx(y - z)) if y is not None else float("inf")), eta

    def angle(s, x):
        """Argument in turns, in (0,1), of the boundary point of the disc that belongs to the boundary point x of H; increasing in x."""
        return (1 - (x - s.w0.conjugate()).arg() / arb.pi()).mid()

    def angles(s):
        with prec(s.bits): return [s.angle(x) for x in s.pre]         # of z_1, ..., z_n; z_0 has t = 0


# ------------------------------------------------------------------ the labyrinth
class Finger:
    """A corridor of width h from the body to the circle of radius R about c, tangent there, then turns r = R - p t, t in [0,T] (turns),
    angle th + 2 pi s t (s = +-1), closed by a radial segment.  Wall r+h/2 and wall r-h/2; their tangents at t = 0 are parallel.  inner = True: a fjord, that is, a finger of the
    outside that enters the body."""
    def __init__(f, c, R, p, h, T, s, th, inner=False):
        f.c, f.R, f.p, f.h, f.T, f.s, f.th, f.inner = c, R, p, h, T, s, th, inner
        u = cmath.exp(1j * th) * (-p + 2j * math.pi * s * R); f.u = u / abs(u)

    def spiral(f, t, e=0.0): return f.c + (f.R - f.p * t + e) * cmath.exp(1j * (f.th + 2 * math.pi * f.s * t))

    def turned(f, T): return Finger(f.c, f.R, f.p, f.h, T, f.s, f.th, f.inner)

    def foot(f, body, e):
        """distance back along -u from the start of wall e to the ellipse body = (A, B)."""
        z = f.spiral(0, e); A, B = body; X, Y, a, b = z.real / A, z.imag / B, -f.u.real / A, -f.u.imag / B
        qa, qb, qc = a * a + b * b, X * a + Y * b, X * X + Y * Y - 1
        return (-qb + (1 if f.inner else -1) * math.sqrt(qb * qb - qa * qc)) / qa

    def length(f, t): return abs(2 * math.pi * (f.R * t - f.p * t * t / 2))         # of the middle line (up to a factor 1+O((p/2 pi R)^2))


class Labyrinth:
    """Elliptic body (A,B) about 0 with fingers.  Pieces are listed counterclockwise; every piece has a formula piece(u), u in [0,1]."""
    def __init__(s, body, fingers, ds=.5, body_step=.07):
        s.body, s.fingers, s.ds, s.body_step = body, fingers, ds, body_step; A, B = body; s.pieces = []
        ang = lambda z: math.atan2(z.imag / B, z.real / A) % (2 * math.pi)
        L = []
        for j, f in enumerate(fingers):
            right, left = f.s * f.h / 2, -f.s * f.h / 2              # looking along u; s = +1: centre on the left, the right wall is the outer one
            if f.inner: right, left = left, right                         # `right` is the wall that is met first
            dr, dl = f.foot(body, right), f.foot(body, left); pr, pl = f.spiral(0, right) - dr * f.u, f.spiral(0, left) - dl * f.u
            L.append((ang(pr), ang(pl), j, right, left, dr, dl))
        start = math.pi; L.sort(key=lambda x: (x[0] - start) % (2 * math.pi)); a0 = start
        for a1, a2, j, right, left, dr, dl in L:
            a1 = start + (a1 - start) % (2 * math.pi); a2 = start + (a2 - start) % (2 * math.pi); s.add_body(a0, a1, a0 == start, False); s.add_finger(j, right, left, dr, dl); a0 = a2
        s.add_body(a0, start + 2 * math.pi, False, True)

    def add_body(s, a0, a1, first, last):
        A, B = s.body; hmin = min(f.h for f in s.fingers) * s.ds
        s.pieces.append(dict(kind="B", j=None, f=lambda u: complex(A * math.cos(a0 + u * (a1 - a0)), B * math.sin(a0 + u * (a1 - a0))), a=(a0, a1)))
        # step h ds near the mouths, growing by a factor 1.25 up to body_step
        L = abs(a1 - a0) * (A + B) / 2; x, st, left = [0.0], (s.body_step if first else hmin), L
        q = [0.0]
        while q[-1] < L:
            d = q[-1]; near = min(d if not first else 9e9, (L - d) if not last else 9e9); q.append(d + min(s.body_step, hmin + .22 * near))
        s.pieces[-1]["u"] = [x / q[-1] for x in q]

    def add_finger(s, j, right, left, dr, dl):
        f = s.fingers[j]; st = f.h * s.ds; n1 = lambda L: max(1, math.ceil(L / st))
        line = lambda e, d, rev: (lambda u: f.spiral(0, e) - d * f.u * ((1 - u) if not rev else u))
        def spir(e, rev): return lambda u: f.spiral(f.T * ((1 - u) if rev else u), e)
        def add(kind, fn, us, **k): s.pieces.append(dict(kind=kind, j=j, f=fn, u=us, **k))
        # equal steps of arc length on the spiral: solve R t - p t^2/2 = x R T' ...
        def us(e):
            R = f.R + e; tot = R * f.T - f.p * f.T ** 2 / 2; n = n1(2 * math.pi * tot)
            return [(R - math.sqrt(R * R - 2 * f.p * tot * k / n)) / f.p / f.T for k in range(n + 1)]
        add("L", line(right, dr, False), [k / n1(dr) for k in range(n1(dr) + 1)], e=right, d=dr, rev=False)
        add("S", spir(right, False), us(right), e=right, rev=False)
        n = max(2, math.ceil(1 / s.ds)); add("T", lambda u: f.spiral(f.T, right + u * (left - right)), [k / n for k in range(n + 1)], e=None)
        add("S", spir(left, True), [1 - u for u in reversed(us(left))], e=left, rev=True)
        add("L", line(left, dl, True), [k / n1(dl) for k in range(n1(dl) + 1)], e=left, d=dl, rev=True)

    def data(s, refine=1):
        """Integer points on the curve and for every edge its piece and parameters.  refine=2 halves all steps."""
        P, lab = [], []
        for i, q in enumerate(s.pieces):
            us = q["u"]
            if refine > 1: us = [us[k] + (us[k + 1] - us[k]) * r / refine for k in range(len(us) - 1) for r in range(refine)] + [us[-1]]
            for k in range(len(us) - 1):
                z = q["f"](us[k]); P.append((round(z.real * SCALE), round(z.imag * SCALE))); lab.append((i, us[k], us[k + 1]))
        return P, lab

    def middle(s, j, x):
        """Point of the middle line of finger j at distance x (arc length) behind the mouth, and the local transverse unit vector."""
        f = s.fingers[j]; d = s.mouth(j)
        if x < d: return f.spiral(0) + (x - d) * f.u, 1j * f.u
        y = (x - d) / (2 * math.pi); t = (f.R - math.sqrt(f.R ** 2 - 2 * f.p * y)) / f.p; z = f.spiral(t); return z, (z - f.c) / abs(z - f.c)

    def mouth(s, j): f = s.fingers[j]; return (f.foot(s.body, f.h / 2) + f.foot(s.body, -f.h / 2)) / 2      # length of the corridor

    def locate(s, j, z):
        """Depth coordinate x of a point of finger j (inverse of `middle`, transverse part dropped), or None."""
        f = s.fingers[j]; d = s.mouth(j); q = (z - f.spiral(0)) / f.u
        if abs(q.imag) <= .51 * f.h and -d - f.h < q.real <= 0: return d + q.real
        w = z - f.c; t0 = ((cmath.phase(w) - f.th) * f.s / (2 * math.pi)) % 1
        for m in range(int(f.T) + 2):
            t = t0 + m
            if t <= f.T + 1e-6 and abs(abs(w) - (f.R - f.p * t)) <= .51 * f.h: return d + f.length(t)
        return None

    def depth(s, j): return s.mouth(j) + s.fingers[j].length(s.fingers[j].T)

    def turn_at(s, j, x):
        f = s.fingers[j]; d = s.mouth(j)
        return (f.R - math.sqrt(f.R ** 2 - f.p * max(0, x - d) / math.pi)) / f.p if x > d else (x - d)

    def x_of_turn(s, j, t): return s.mouth(j) + s.fingers[j].length(t)


def standard(T=(2.0, 3.0, 3.0), h=.025, p=.05, ds=.5, body_step=.07):
    """The labyrinth of the experiments.  The body is the ellipse (2, 1.7).  The centres (2.6,-.6), (3.2,0), (2.6,.6) of the three coils are
    vertices of a square, the fourth vertex (2,0) is on the body.  So there are squares of side about .85 that link three coils and the body."""
    d = math.pi / 180
    return Labyrinth((2.0, 1.7), [Finger(2.6 - .6j, .24, p, h, T[0], 1, -107 * d), Finger(3.2 + 0j, .25, p, h, T[1], 1, -90 * d), Finger(2.6 + .6j, .25, p, h, T[2], -1, 98 * d)], ds, body_step)


def fjord(T=3.0, h=.025, p=.05, ds=.5):
    """One fjord: a spiral finger of the outside inside the body.  The inside has a corridor of width p-h between its turns, and a core."""
    return Labyrinth((1.0, .85), [Finger(.55 + 0j, .25, p, h, T, 1, math.pi / 2 + .1, True)], ds, .06)


# ------------------------------------------------------------------ exact polygon tools (64-bit integers; |coordinate| <= 2^27)
def edges(P): A = np.array(P, dtype=np.int64); return A, np.roll(A, -1, axis=0)


def winding(P, X):
    """Exact winding numbers of the closed integer polygon P about the integer points X (n,2); second result: point is on the polygon."""
    A, B = edges(P); X = np.asarray(X, dtype=np.int64); w = np.zeros(len(X), dtype=np.int64); on = np.zeros(len(X), dtype=bool)
    for lo in range(0, len(X), 4000):
        x = X[lo:lo + 4000]; ax, ay = A[None, :, 0] - x[:, None, 0], A[None, :, 1] - x[:, None, 1]; bx, by = B[None, :, 0] - x[:, None, 0], B[None, :, 1] - x[:, None, 1]
        cr = ax * by - ay * bx
        w[lo:lo + 4000] = ((ay <= 0) & (by > 0) & (cr > 0)).sum(1) - ((by <= 0) & (ay > 0) & (cr < 0)).sum(1)
        on[lo:lo + 4000] = ((cr == 0) & (ax * bx + ay * by <= 0)).any(1)
    return w, on


def crossings(P):
    """Number of pairs of non-adjacent edges of the closed polygon that meet, and of adjacent ones that fold back (exact).  0 = simple."""
    A, B = edges(P); n = len(P); bad = 0; D = B - A
    if (D == 0).all(1).any(): return -1
    sg = lambda O, Q, R: np.sign((Q[..., 0] - O[..., 0]) * (R[..., 1] - O[..., 1]) - (Q[..., 1] - O[..., 1]) * (R[..., 0] - O[..., 0]))
    lo, hi = np.minimum(A, B), np.maximum(A, B)
    for i in range(n):
        j = np.arange(i + 1, n)
        if not len(j): continue
        j = j[((lo[j] <= hi[i]) & (hi[j] >= lo[i])).all(1)]
        adj = (j == i + 1) | ((i == 0) & (j == n - 1)); j2 = j[~adj]
        if len(j2):
            a, b, c, d = A[i], B[i], A[j2], B[j2]; o1, o2, o3, o4 = sg(a[None], b[None], c), sg(a[None], b[None], d), sg(c, d, a[None]), sg(c, d, b[None])
            inb = lambda p, q, r: ((np.minimum(p, q) <= r) & (r <= np.maximum(p, q))).all(-1)
            m = ((o1 != o2) & (o3 != o4)) | ((o1 == 0) & inb(a[None], b[None], c)) | ((o2 == 0) & inb(a[None], b[None], d)) | ((o3 == 0) & inb(c, d, a[None])) | ((o4 == 0) & inb(c, d, b[None]))
            bad += int(m.sum())
    nx = np.roll(D, -1, axis=0); cr = D[:, 0] * nx[:, 1] - D[:, 1] * nx[:, 0]; dt = (D * nx).sum(1); bad += int(((cr == 0) & (dt < 0)).sum())
    return bad


def area2(P): A, B = edges(P); return sum(int(a) * int(d) - int(b) * int(c) for (a, b), (c, d) in zip(A.tolist(), B.tolist()))
def ipt(z): return (round(z.real * SCALE), round(z.imag * SCALE))


def iball(z):
    """Nearest integer point of a ball value; the ball must be smaller than 1e-3 units."""
    x, y = z.real * SCALE, z.imag * SCALE
    if float(x.rad()) > 1e-3 or float(y.rad()) > 1e-3: raise ArithmeticError("ball too large: %.1e" % max(float(x.rad()), float(y.rad())))
    return int(math.floor(fl(x) + .5)), int(math.floor(fl(y) + .5))


def dedupe(P):
    Q = [p for i, p in enumerate(P) if p != P[i - 1]]; return Q


# ------------------------------------------------------------------ level curves
def level_curve(Z, T, delta, step, key=None, refine=1, theta=.25):
    """Points Phi((1-delta(t)) e^{2 pi i t}) in the order of t.  Start: the prevertices T (as far as their distance is at least theta delta/2 pi) and 0;
    intervals whose image is longer than `step` are bisected; refine = 2: afterwards every interval once more.
    Returns the exact parameters t, the integer points (hyperbolic error <= 1e-12, so Euclidean error <= 1e-9 before rounding) and the largest eta."""
    path = key and os.path.join(OUT, key + ".lev.pkl")
    if path and os.path.exists(path):
        d = pickle.load(open(path, "rb"))
        if d["n"] == len(T) and d["w0"] == pk(Z.w0.real):
            with prec(Z.bits): return [unpk(x) for x in d["t"]], d["P"], d["eta"]
    eta = 0.0; two = 2 * math.pi
    def value(t):
        nonlocal eta; z, e = Z.polar(t, delta(t)); eta = max(eta, e); return cx(z)
    with prec(Z.bits):
        ts = [arb(0)]
        for t in T:
            if (t - ts[-1]) * two > theta * delta(t): ts.append(t)
        while len(ts) > 1 and (1 - ts[-1]) * two < theta * delta(ts[-1]): ts.pop()
        zs = [value(t) for t in ts]; ts.append(arb(1)); zs.append(zs[0]); out = [(ts[0], zs[0])]
        for i in range(len(ts) - 1):
            st = [(ts[i + 1], zs[i + 1])]
            while st:
                (a, x), (b, y) = out[-1], st[-1]
                if abs(x - y) > step and (b - a) * two > 1e-6 * delta(a): m = ((a + b) / 2).mid(); st.append((m, value(m)))
                else: out.append(st.pop())
        for _ in range(refine - 1):
            new = []
            for (a, x), (b, y) in zip(out, out[1:]): m = ((a + b) / 2).mid(); new += [(a, x), (m, value(m))]
            out = new + [out[-1]]
        ts, P = [t for t, _ in out[:-1]], [ipt(z) for _, z in out[:-1]]
        if path: pickle.dump(dict(n=len(T), w0=pk(Z.w0.real), t=[pk(t) for t in ts], P=P, eta=eta), open(path, "wb"))
    return ts, P, eta
