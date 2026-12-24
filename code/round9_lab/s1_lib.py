"""s1_lib: squares with three vertices on a round packet and the fourth vertex on an exit curve.

PACKET.  Points z with |z|^2 = rho in [rho0, rho1] and D(z) := arg z - Phi(rho) in offsets + mod Z.  Fermat's spiral F_N (c = 1):
Phi(rho) = rho, offsets {0}, mod = pi, rho in [0, T], T = 2 pi N, one smooth curve s -> s e^{i s^2}, |s| <= sqrt T; ends +-R_0, R_0 = sqrt T.
EXIT.  A list of pieces u in [0,1] -> A*g(u), A = outer end of arm 0, g(0) = 1 for the first piece.
SEARCH (`hits`, floating point).  z4 = E(u), z1 = arm(s), z3 = z4 + i(z1 - z4), z2 = z1 + z3 - z4.  All squares with one vertex on E and
three on the packet have this form (the names of z1, z3 cover both orientations), and z2, z3 in the packet are two equations for (u, s).
They are solved on a triangulated grid on which D(z2), D(z3) move by less than `h` radians per step, for ALL sizes and positions at once.
CERTIFICATE.  Newton + Krawczyk with 160-bit balls (../round8_lab, ../round7_lab); parameters strictly inside their ranges."""
import json, math, os, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "..", "round8_lab"), os.path.join(HERE, "..", "round7_lab")]
import numpy as np
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
import exp23_controls as X
from exp23_controls import newton, krawczyk, controls, finish, system, box, PI
ctx.prec = 160
OUT = os.environ.get("S1_OUT", os.path.join(tempfile.gettempdir(), "s1_out"))
pi = math.pi


def fq(x): x = Fr(x); return arb(fmpq(x.numerator, x.denominator))


class Packet:
    """law: dict(Phi, dPhi, P, dP) on numpy arrays, and Parb: arb -> (P, P').  Arms: theta -> sqrt(P(theta)) e^{i(theta + offset)}"""
    def __init__(self, name, law, th0, th1, offsets, mod):
        self.name, self.law, self.th0, self.th1, self.off, self.mod = name, law, th0, th1, offsets, mod
        self.t0, self.t1 = float(th0), float(th1)
        self.rho0, self.rho1 = float(law["P"](self.t0)), float(law["P"](self.t1))
    def offf(self, k): return float(self.off[k])
    def D(self, z):
        r = z.real ** 2 + z.imag ** 2
        return np.arctan2(z.imag, z.real) - self.law["Phi"](r), r
    def narms(self): return len(self.off)
    def grid(self, h):
        """samples of every arm: (arm index, parameters, points); parameter step so that the phase moves by about h"""
        for k in range(len(self.off)):
            th = [self.t0]
            while th[-1] < self.t1:
                t = th[-1]; r = math.sqrt(max(self.law["P"](t), 1e-9)); sp = math.hypot(self.law["dP"](t) / 2 / r, r)
                g = 2 * math.sqrt(self.rho1) * abs(self.law["dPhi"](self.rho1)) + 1 / math.sqrt(self.rho1)
                g = max(g, 2 * r * abs(self.law["dPhi"](r * r)) + 1 / r)
                th.append(t + h / (1.5 * sp * g))
            th[-1] = self.t1; th = np.array(th); yield k, th, self.pt(k, th)
    def pt(self, k, th): return np.sqrt(np.maximum(self.law["P"](th), 0)) * np.exp(1j * (th + self.offf(k)))
    def par_of(self, k, z):
        """parameter on arm k of a point z close to it"""
        return self.law["Phi"](abs(z) ** 2)
    def arb_arm(self, k):
        o = self.off[k] if isinstance(self.off[k], arb) else fq(self.off[k]); Pa = self.law["Parb"]
        def f(t):
            p, dp = Pa(t); r = p.sqrt(); dr = dp / (2 * r); s, c = (t + o).sin_cos()
            return r * c, r * s, dr * c - r * s, dr * s + r * c
        return f
    def lims(self, k): return self.th0, self.th1
    def end(self): return complex(self.pt(0, self.t1))
    def end_arb(self): x = self.arb_arm(0)(arb(self.th1)); return x[0], x[1]


class Fermat(Packet):
    """one curve s e^{i s^2}, |s| <= sqrt T"""
    def __init__(self, N):
        self.N = Fr(N); self.name = "Fermat N=%s" % self.N; self.T = 2 * PI() * fq(self.N); self.S = self.T.sqrt(); self.t1 = float(self.S); self.t0 = -self.t1
        self.rho0, self.rho1, self.mod, self.off = 0., float(self.T), pi, [0]
        self.law = dict(Phi=lambda r: r, dPhi=lambda r: 1. + 0 * r, P=lambda t: t, dP=lambda t: 1. + 0 * t)
    def grid(self, h):
        s = np.linspace(self.t0, self.t1, 8001); g = 1.5 * (2 * self.t1 + 1 / self.t1) * np.sqrt(1 + 4 * s ** 4) / h        # speed of s e^{is^2}: sqrt(1 + 4 s^4)
        c = np.concatenate([[0], np.cumsum((g[1:] + g[:-1]) / 2 * np.diff(s))]); s = np.interp(np.linspace(0, c[-1], int(c[-1]) + 40), c, s); yield 0, s, self.pt(0, s)
    def pt(self, k, s): return s * np.exp(1j * s * s)
    def par_of(self, k, z): s = np.abs(z); return np.where(np.cos(np.angle(z) - s * s) >= 0, s, -s)
    def arb_arm(self, k):
        def f(s):
            si, c = (s * s).sin_cos(); q = 2 * s * s
            return s * c, s * si, c - q * si, si + q * c
        return f
    def lims(self, k): return -self.S, self.S
    def end(self): return complex(self.t1 * np.exp(1j * self.rho1))
    def end_arb(self): return self.arb_arm(0)(self.S)[:2]


# ------------------------------------------------------------------ exits
class Piece:
    """u in [0,1] -> A g(u);  gf: float g, ga: arb -> (Re g, Im g, Re g', Im g')"""
    def __init__(self, name, gf, ga): self.name, self.gf, self.ga = name, gf, ga
    def f(self, pk, u): return pk.end() * self.gf(u)
    def arb(self, pk):
        a, b = pk.end_arb()
        def f(u): x, y, dx, dy = self.ga(u); return a * x - b * y, a * y + b * x, a * dx - b * dy, a * dy + b * dx
        return f


def line(phi, L=1.0, start=1, name=None):
    """from g = start in the direction phi*pi (rational), length L"""
    phi, L = Fr(phi), Fr(L).limit_denominator(10 ** 9); e = np.exp(1j * pi * float(phi)); s, c = (PI() * fq(phi)).sin_cos()
    return Piece(name or "straight, %+.0f deg" % (180 * float(phi)), lambda u: float(start) + u * float(L) * e, lambda u: (fq(start) + u * fq(L) * c, u * fq(L) * s, fq(L) * c, fq(L) * s))


def ellipse_arc(b, side):
    """half ellipse from 1 to -1 with second half axis b, side = +1: in the winding direction"""
    b = Fr(b).limit_denominator(10 ** 6) * side
    def ga(u): s, c = (PI() * u).sin_cos(); return c, fq(b) * s, -PI() * s, fq(b) * PI() * c
    return Piece("half ellipse to the other end, b = %s R0" % float(b), lambda u: np.cos(pi * u) + 1j * float(b) * np.sin(pi * u), ga)


def circle_arc(r, side):
    r = Fr(r).limit_denominator(10 ** 6)
    def ga(u): s, c = (PI() * u).sin_cos(); r_ = fq(r); return r_ * c, side * r_ * s, -PI() * r_ * s, side * PI() * r_ * c
    return Piece("half circle r = %s R0, side %+d" % (float(r), side), lambda u: float(r) * np.exp(1j * pi * side * u), ga)


def slow_spiral(pk, kappa, x=Fr(9, 10)):
    """rho = rho1 (1 + x u), d(arg) = dPhi/kappa: pitch kappa times the pitch of the Fermat law; kappa = 1: Fermat's continuation"""
    k, x = Fr(kappa).limit_denominator(10 ** 6), Fr(x); T = pk.T; w = float(T) * float(x) / float(k)
    def ga(u):
        W = T * fq(x) / fq(k); r = (1 + fq(x) * u).sqrt(); dr = fq(x) / (2 * r); s, c = (W * u).sin_cos()
        return r * c, r * s, dr * c - r * W * s, dr * s + r * W * c
    return Piece("spiral, pitch %s x Fermat" % float(k), lambda u: np.sqrt(1 + float(x) * u) * np.exp(1j * w * u), ga)


# ------------------------------------------------------------------ search
def nearest(v, off, mod): return off + mod * np.round((v - off) / mod)


def exit_samples(pk, pc, h, umax=1.0):
    u = np.linspace(0, umax, 4001); z = pc.f(pk, u); L = np.abs(np.diff(z)); R = math.sqrt(pk.rho1)
    g = 1.5 * (2 * R * abs(pk.law["dPhi"](pk.rho1)) + 1 / R); c = np.concatenate([[0], np.cumsum(L * g / h + 1e-9)])
    n = max(int(c[-1]) + 2, 40); return np.interp(np.linspace(0, c[-1], n), c, u)


def hits(pk, pc, h=.3, umax=1.0, sidetol=1e-6, first=None):
    """all squares (floating point) with z4 on the piece and z1, z2, z3 on the packet: list of dicts sorted by u.
    first = m: stop after the block of the exit in which m squares are reached"""
    U = exit_samples(pk, pc, h, umax); out = []; G = list(pk.grid(h)); m = pk.mod; block = max(2, int(2e6 // max(len(x[1]) for x in G)))
    lo, hi = pk.rho0, pk.rho1; marg = .02 * hi + .5
    for b in range(0, len(U) - 1, block):
        uu = U[b:b + block + 1]; z4 = pc.f(pk, uu)[:, None]
        for k1, S, z1 in G:
            d = z1[None, :] - z4; z3 = z4 + 1j * d; z2 = z3 + d; D3, r3 = pk.D(z3); D2, r2 = pk.D(z2)
            good = (r3 < hi + marg) & (r2 < hi + marg) & (r3 > lo - marg) & (r2 > lo - marg); g = good[:-1, :-1]
            for k3 in range(len(pk.off)):
                q3 = D3 - pk.offf(k3); q3 = q3 - m * np.round(q3 / m); c3 = g & (np.abs(q3[:-1, :-1]) < 3.5 * h)
                for k2 in range(len(pk.off)):
                    q2 = D2 - pk.offf(k2); q2 = q2 - m * np.round(q2 / m); I, J = np.nonzero(c3 & (np.abs(q2[:-1, :-1]) < 3.5 * h))
                    if not len(I): continue
                    a = [np.stack([q[I + di, J + dj] for di, dj in ((0, 0), (1, 0), (0, 1), (1, 1))]) for q in (q3, q2)]
                    for x in a: x[1:] -= m * np.round((x[1:] - x[0]) / m)
                    for tri in ((0, 1, 2), (3, 2, 1)):
                        x0, x1, x2 = [a[0][t] for t in tri]; y0, y1, y2 = [a[1][t] for t in tri]
                        det = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
                        with np.errstate(all="ignore"): al, be = (-x0 * (y2 - y0) + (x2 - x0) * y0) / det, (-(x1 - x0) * y0 + x0 * (y1 - y0)) / det
                        ok = np.isfinite(al) & np.isfinite(be) & (al > -.15) & (be > -.15) & (al + be < 1.15)
                        i, j = I[ok], J[ok]; al, be = al[ok], be[ok]
                        if tri[0] == 0: fu, fs = al, be
                        else: fu, fs = 1 - al, 1 - be
                        ug = uu[i] + fu * (uu[i + 1] - uu[i]); sg = S[j] + fs * (S[j + 1] - S[j])
                        out += refine(pk, pc, k1, k2, k3, ug, sg, sidetol, umax)
        if first and len(dedupe(out)) >= first: break
    return dedupe(out)


def refine(pk, pc, k1, k2, k3, u, s, sidetol, umax=1.0, its=12):
    """Newton in (u, s), floating point, vectorised"""
    if not len(u): return []
    def F(u, s):
        z4 = pc.f(pk, u); d = pk.pt(k1, s) - z4; z3 = z4 + 1j * d; z2 = z3 + d; D3, r3 = pk.D(z3); D2, r2 = pk.D(z2)
        a, b = D3 - pk.offf(k3), D2 - pk.offf(k2); return a - pk.mod * np.round(a / pk.mod), b - pk.mod * np.round(b / pk.mod), z4, z2, z3, r2, r3, d
    e = 1e-7; u, s = u.copy(), s.copy(); mu, ms = np.full(len(u), .01), np.full(len(u), .1)
    with np.errstate(all="ignore"):
        for _ in range(its):
            a, b, *_r = F(u, s); a1, b1, *_r = F(u + e, s); a2, b2, *_r = F(u - e, s); a3, b3, *_r = F(u, s + e); a4, b4, *_r = F(u, s - e)
            A, B, C, E = (a1 - a2) / 2 / e, (a3 - a4) / 2 / e, (b1 - b2) / 2 / e, (b3 - b4) / 2 / e; dt = A * E - B * C
            u = u - np.nan_to_num(np.clip((a * E - B * b) / dt, -mu, mu)); s = s - np.nan_to_num(np.clip((A * b - a * C) / dt, -ms, ms))
    a, b, z4, z2, z3, r2, r3, d = F(u, s); t = 1e-9; ok = (abs(a) + abs(b) < 1e-8) & (abs(d) > sidetol) & (u > t) & (u < umax - t * (umax == 1)) & (s >= pk.t0) & (s <= pk.t1)
    ok &= (r2 >= pk.rho0) & (r2 <= pk.rho1) & (r3 >= pk.rho0) & (r3 <= pk.rho1)
    return [dict(u=float(u[i]), s1=float(s[i]), s2=float(pk.par_of(k2, z2[i])), s3=float(pk.par_of(k3, z3[i])), arms=(k1, k2, k3), side=float(abs(d[i])),
                 x=float(abs(z4[i]) ** 2 / pk.rho1 - 1)) for i in np.nonzero(ok)[0]]


def dedupe(L):
    """two hits are the same if u and the four corners agree to 1e-6"""
    L = sorted(L, key=lambda q: q["u"]); out = []
    for q in L:
        dup = False
        for p in reversed(out):
            if q["u"] - p["u"] > 1e-6: break
            if q["arms"] == p["arms"] and max(abs(q[k] - p[k]) for k in ("s1", "s2", "s3")) < 1e-5: dup = True; break
        if not dup: out.append(q)
    return out


def certify_hit(pk, pc, q, rads=(1e-5, 1e-6, 1e-8, 1e-10, 1e-13, 1e-17, 1e-22)):
    """Krawczyk in the parameters (u, s1, s2, s3), order z4, z1, z2, z3 (counterclockwise).  None or a dict with a certified lower bound of the side"""
    k1, k2, k3 = q["arms"]; P = [pc.arb(pk), pk.arb_arm(k1), pk.arb_arm(k2), pk.arb_arm(k3)]; st = [q["u"], q["s1"], q["s2"], q["s3"]]
    lim = [(arb(0), arb(1))] + [pk.lims(k) for k in (k1, k2, k3)]; r = newton(P, st, cap=.02)
    if r is None or abs(float(r[0]) - st[0]) > 1e-4: return None
    for rad in rads:
        if not all(bool(x - arb(rad) > a) and bool(x + arb(rad) < b) for x, (a, b) in zip(r, lim)): continue
        try: good = krawczyk(P, r, rad)
        except (ValueError, ZeroDivisionError): good = False
        if good:
            v = system(P, [box(x - arb(rad), x + arb(rad)) for x in r])[2]; s = ((v[1][0] - v[0][0]) ** 2 + (v[1][1] - v[0][1]) ** 2).sqrt()
            if bool(s > 0): return dict(u=float(r[0]), par=[float(x) for x in r[1:]], rad=rad, side_low=float(s.lower()), rho4=float(v[0][0] ** 2 + v[0][1] ** 2))
    return None


def refuse_control(pk, pc, q):
    """a box of the certified radius that does not contain the root (moved by 1000 radii in u) must be refused by Krawczyk's test"""
    c = certify_hit(pk, pc, q)
    if c is None: return False
    k1, k2, k3 = q["arms"]; P = [pc.arb(pk), pk.arb_arm(k1), pk.arb_arm(k2), pk.arb_arm(k3)]; r = newton(P, [q["u"], q["s1"], q["s2"], q["s3"]], cap=.02); rad = c["rad"]
    return krawczyk(P, r, rad) and not krawczyk(P, [r[0] + arb(1000 * rad)] + r[1:], rad)


def save(name, obj):
    os.makedirs(OUT, exist_ok=True); json.dump(obj, open(os.path.join(OUT, name + ".json"), "w"), indent=1, default=str)
