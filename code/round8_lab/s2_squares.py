"""s2_squares: certified squares on two interleaved constant-speed arms (offset s0 of a turn) and their thresholds.

python3 s2_squares.py thresholds   first windows of lam = wN/R with squares, N = 4 ... 32, for s0 = 1/2, 1/3, 1/4, 2/5, 9/20, 1/5;
                                   one certified square (Krawczyk, Arb 128 bits) in each window; windows are floating point.   ~40 s
python3 s2_squares.py special      (a) s0 = 1/4 and s0 = 1/2: the classes with S_e = 0 (heuristic: "special cases");
                                   (b) offsets near 1 - sqrt3/pi = 0.44867: certified squares for arbitrarily small lam;
                                   (c) offsets near 1/4 and 1/2: how close to them do squares appear at small lam?            ~30 s
CERTIFIED: existence of each square listed as "certified", with all four vertices strictly inside the arms.
FLOATING POINT: the ends of the windows, "none found".
CONTROLS: circle, ellipse, 42-gon; a wrong lam (outside the window) must give no square inside the arms."""
import sys
from s2_lib import *
import numpy as np
import exp23_controls as X


def position(kind, e, p, J, it=40):
    """float: turn coordinates and E/(2p) = -sum(-1)^k tau_k + (p/2) sum (-1)^k tau_k^2 for a level vector on (extended) arms"""
    small = kind == "small"; E = np.array([float(x) for x in e]); sg = np.array([1, -1, 1, -1.]); b = np.zeros(4)
    ph = np.array([(1j) ** (k if small else -k) for k in range(4)])
    for _ in range(it):
        t = J + E + b; F = (1 - p * t) ** 2; s = F @ sg; W = ((-2 * p * (t[0] - t[2]) + p * p * (t[0] ** 2 - t[2] ** 2)) + (-1j if small else 1j) * (-2 * p * (t[1] - t[3]) + p * p * (t[1] ** 2 - t[3] ** 2))) / 4
        S = F.mean(); w = W / ((S + np.sqrt(max(S * S - 4 * abs(W) ** 2, 0))) / 2); nb = np.angle(1 + w * ph) / (2 * np.pi)
        if abs(nb - b).max() < 1e-16: b = nb; break
        b = nb
    t = J + E + b
    return t, -(t @ sg) + p / 2 * ((t * t) @ sg)


def exact_window(kind, e, N, s0, l1, l2):
    """float: (lam_lo, lam_hi) with a square of this level vector inside the arms, or None.  For given J solve E = 0 for lam."""
    def at(J):
        a, b = l1 * .97, l2 * 1.03; f = lambda l: position(kind, e, l / N ** 2, J)[1]
        fa, fb = f(a), f(b)
        if fa * fb > 0: return None
        for _ in range(55):
            m = (a + b) / 2; fm = f(m)
            if fa * fm > 0: a = m
            else: b = m
        l = (a + b) / 2; return l, position(kind, e, l / N ** 2, J)[0]
    lo, hi = -float(min(e)) - .1, N - float(max(e)) + .1; J1 = J2 = None
    if at(lo) is None or at(hi) is None: return None
    a, b = lo, hi                                                  # min tau = 0
    for _ in range(45): m = (a + b) / 2; a, b = (m, b) if at(m)[1].min() < 0 else (a, m)
    J1 = b; a, b = lo, hi                                          # max tau = N
    for _ in range(45): m = (a + b) / 2; a, b = (m, b) if at(m)[1].max() < N else (a, m)
    J2 = a
    return tuple(sorted((at(J1)[0], at(J2)[0]))) if J1 < J2 else None


def certified_in(kind, e, N, s0, lam):
    return certify_level(kind, e, Q(lam) / N ** 2, N, s0)


def first(N, s0, count=1, lmax=2.2):
    """the first `count` windows (floating point), each with a certified square at its midpoint"""
    dist = heuristic(s0); out = []; cand = windows(N, s0, lmax)[:60]
    for l1, l2, kind, e, S in cand:
        if len(out) >= count and l1 * .98 > out[count - 1][0]: break
        w = exact_window(kind, e, N, s0, l1, l2)
        if w: out.append((*w, kind, e, S)); out.sort()
    r = []
    for a, b, kind, e, S in out[:count]:
        lam = "%.15f" % ((a + b) / 2); r.append((a, b, kind, e, S, lam, certified_in(kind, e, N, s0, lam)))
    return r


def heuristic(s0, zero=False):
    """smallest nonzero distance to Z among j s0 (j = 1, 2), 1/2 + j s0 (j = 0, 1, 2)"""
    s = Fr(s0); d = [(j * s + h) % 1 for j in (0, 1, 2) for h in (Fr(0), Fr(1, 2))]; d = [min(x, 1 - x) for x in d]
    return min(x for x in d if x > 0)


def fmt(e): return "(" + ", ".join(str(x) for x in e) + ")"


def mode_thresholds():
    ok = True
    print("lam* = first lam with a square.  Leading formula: lam = N^2 / ((a^2-b^2)/(4 S_e) + mean tau)")
    for s0 in ("1/2", "1/3", "1/4", "2/5", "9/20", "1/5"):
        h = 4 * heuristic(s0)
        for N in ((4, 8, 12, 16) if s0 == "1/2" else (4, 8, 12)):
            r = first(N, s0)
            if not r: print("s0 = %s N = %d: none found" % (s0, N)); ok = False; continue
            a, b, kind, e, S, lam, z = r[0]
            print("s0 = %-4s N = %2d  4 dist = %.4f  first window [%.9f, %.9f] %s, levels %s, S_e = %s; certified square at lam = %s: %s"
                  % (s0, N, float(h), a, b, kind, fmt(e), S, lam, None if z is None else "tau = %s, arms %s, side %.4f, box radius %g" % ([round(x, 6) for x in z[0]], z[1], z[3], z[2])), flush=True)
            ok &= z is not None
    # control: outside the window the same level vector gives nothing inside the arms
    a, b, kind, e, S, lam, z = first(8, "1/3")[0]
    q = certified_in(kind, e, 8, "1/3", "%.12f" % (a - 1e-3)); print("control: 0.001 below the window no square inside the arms:", q is None); ok &= q is None
    # exact identity (*) as a control
    p = float(lam) / 64; t = z[0]; S = t[0] - t[1] + t[2] - t[3]; rr = 1 - p * sum(t) / 4
    x = p / 4 / rr * ((t[2] - t[0]) ** 2 - (t[3] - t[1]) ** 2); print("control: identity (*) at a certified square: %.12f = %.12f" % (S, x)); ok &= abs(S - x) < 1e-10
    return ok


def two_level_offset(ptil, small, A0=np.sqrt(3) / np.pi):
    """float (mp): the critical A for a two-level square with J in the middle: solves E(A) = 0 at given p, J"""
    from mpmath import mp, mpf, findroot, atan2, sqrt, pi, arg, mpc
    mp.dps = 50
    def E(A, p, J):
        e = [0, 0, A, A] if small else [0, 0, A, A]; b = [mpf(0)] * 4
        for _ in range(80):
            t = [J + e[k] + b[k] for k in range(4)]; F = [(1 - p * x) ** 2 for x in t]
            W = mpc(F[0] - F[2], (F[3] - F[1]) if small else (F[1] - F[3])) / 4; S = sum(F) / 4
            w = W / ((S + sqrt(S * S - 4 * abs(W) ** 2)) / 2); nb = [arg(1 + w * mpc(0, 1) ** (k if small else -k)) / (2 * pi) for k in range(4)]
            if max(abs(x - y) for x, y in zip(b, nb)) < mpf(10) ** -45: b = nb; break
            b = nb
        t = [J + e[k] + b[k] for k in range(4)]
        return (F[0] - F[1] + F[2] - F[3]) / p ** 5, t
    p, J = mpf(ptil[0]), mpf(ptil[1])
    a, b = mpf("0.53"), mpf("0.57"); fa = E(a, p, J)[0]
    for _ in range(150):
        m = (a + b) / 2; fm = E(m, p, J)[0]
        if fa * fm > 0: a = m
        else: b = m
    return (a + b) / 2, E((a + b) / 2, p, J)[1]


def quarter_offset(p, J, A):
    """mp: delta such that arms with offset 1/4 + delta have a centred square with levels (delta, 0, A + delta, A)"""
    from mpmath import mp, mpf, sqrt, pi, arg, mpc
    mp.dps = 60; A = mpf(A.numerator) / A.denominator
    def E(d):
        e = [d, 0, A + d, A]; b = [mpf(0)] * 4
        for _ in range(150):
            t = [J + e[k] + b[k] for k in range(4)]; F = [(1 - p * x) ** 2 for x in t]; W = mpc(F[0] - F[2], F[1] - F[3]) / 4; S = sum(F) / 4
            w = W / ((S + sqrt(S * S - 4 * abs(W) ** 2)) / 2); nb = [arg(1 + w * mpc(0, -1) ** k) / (2 * pi) for k in range(4)]
            if max(abs(x - y) for x, y in zip(b, nb)) < mpf(10) ** -55: b = nb; break
            b = nb
        t = [J + e[k] + b[k] for k in range(4)]
        # translate the levels by 1/4 - ... : tau_k = J + e_k + b_k, angle(v_k) = J + k/4 + b_k (+ integers)
        return F[0] - F[1] + F[2] - F[3], t
    a, b = -mpf(1) / 1000, mpf(1) / 1000; fa = E(a)[0]; assert fa * E(b)[0] < 0
    for _ in range(170):
        m = (a + b) / 2; fm = E(m)[0]
        if fa * fm > 0: a = m
        else: b = m
    return (a + b) / 2, E((a + b) / 2)[1]


def mode_special():
    ok = True; T = s2_diag.tables()
    print("(a) S_e = 0 classes at s0 = 1/4 (centred, two levels A = 1/2, 3/2, ...) and s0 = 1/2 (small, A = 1/2, 1, ...; centred with |a| != |b|)")
    for s0, lams in (("1/4", ("0.001", "0.01", "0.1", "0.5", "0.9")), ("1/2", ("0.001", "0.01", "0.1", "0.5", "1.7"))):
        for l in lams:
            for N in (4, 8) if float(l) < .8 else (8,):
                f = Rings(Q(l) / N ** 2, Q(l) / N ** 2, N, s0); r = f.run(); ok &= r
                if N == 8: print("   s0 = %s lam = %s N <= 8: NO square of any size: %s (two-level classes %d)" % (s0, l, r, len(f.diag)), flush=True)
    print("(b) two arms, small squares on two levels at distance A = 1 - s0 near sqrt3/pi = 0.551329: squares for every small lam")
    from mpmath import mp, mpf
    for N, l in ((2, "0.5"), (4, "0.5"), (8, "0.5"), (8, "0.05"), (8, "0.005"), (8, "0.0005")):
        p = mpf(l) / N ** 2; A, t = two_level_offset((p, mpf(N) / 2 - mpf("0.3")), True); As = Fr(mp.nstr(A, 45)); s0 = 1 - As
        ctx.prec = 600; P = [ring_arm(Q(l) / N ** 2, s, s0) for s in (1, 1, 0, 0)]                # levels s0, s0 on arm 1; 1, 1 on arm 0
        z = None; q = X.newton(P, [arb(str(mp.nstr(x, 48))) for x in t], tol=1e-90)    # the root is badly conditioned
        for k in range(10, 90, 4):
            if q is not None and X.krawczyk(P, q, arb("1e-%d" % k)): z = q, "1e-%d" % k; break
        ctx.prec = 128
        good = z is not None and all(0 < float(x) < N for x in z[0])
        print("   N = %d lam = %s: s0 = %s...: certified square: %s" % (N, l, mp.nstr(1 - A, 20), good and "tau = %s, box radius %s" % ([round(float(x), 5) for x in z[0]], z[1])), flush=True)
        ok &= bool(good)
        f = Rings(Q(l) / N ** 2, Q(l) / N ** 2, N, Fr(str(round(float(s0), 12)))) if N <= 4 else None
        if f is not None: r = f.run(); print("      control: the exclusion refuses this offset:", not r, f.baddiag); ok &= not r
    print("(b') the same for centred squares and offsets s0 = 1/4 + delta (levels delta, 0, A + delta, A; A = 1/2, 3/2)")
    for A in (Fr(1, 2), Fr(3, 2)):
        for l in ("0.5", "0.1"):
            N = 4; p = mpf(l) / N ** 2; d, t = quarter_offset(p, 2 - mpf(A.numerator) / A.denominator / 2, A); s0 = Fr(1, 4) + Fr(mp.nstr(d, 45))
            ctx.prec = 600; P = [ring_arm(Q(l) / N ** 2, s, s0) for s in (1, 0, 1, 0)]; z = None
            q = X.newton(P, [arb(str(mp.nstr(x, 48))) for x in t], tol=1e-90)
            for k in range(10, 90, 4):
                if q is not None and X.krawczyk(P, q, arb("1e-%d" % k)): z = q, "1e-%d" % k; break
            ctx.prec = 128; good = z is not None and all(0 < float(x) < N for x in z[0]); ok &= bool(good)
            print("   N = 4 lam = %s A = %s: s0 - 1/4 = %s = %s p^4: certified square: %s" % (l, A, mp.nstr(d, 8), mp.nstr(d / p ** 4, 6), good and "tau = %s, box radius %s" % ([round(float(x), 5) for x in z[0]], z[1])), flush=True)
    print("(c) offsets close to 1/4 and 1/2 at lam = 0.1 and 0.5, N = 8: smallest |s0 - 1/4| or |s0 - 1/2| for which a class with S_e != 0 has a window that contains lam (floating point, leading formula), with a certified square")
    N = 8
    for base in (Fr(1, 4), Fr(1, 2)):
        for l in ("0.1", "0.5"):
            best = None
            # S_e = c * delta; candidate classes: those with S_e = 0 at the base offset
            for kind, e in level_vectors(N, base + Fr(1, 10 ** 6), Fr(0)):
                S = e[0] + e[2] - e[1] - e[3]; a, b = e[2] - e[0], e[3] - e[1]; D = a * a - b * b
                if S == 0 or abs(S) > Fr(1, 1000) or abs(D) < Fr(1, 1000) or S * D < 0: continue
                c = S * 10 ** 6; tm = float(sum(e) / 4) + (N - float(max(e))) / 2
                d = float(D / (4 * c)) / (N * N / float(l) - tm)
                if best is None or d < best[0]: best = (d, kind, e, tm)
            d, kind, e, tm = best; s0 = base + Fr(str(round(d, 12)))
            vec = [v for v in windows(N, s0, float(l) * 1.02, float(l) * .98) if abs(v[4]) < Fr(1, 50)]
            z = None
            for l1, l2, k2, e2, S2 in vec:
                z = certified_in(k2, e2, N, s0, l)
                if z: break
            below = Rings(Q(l) / 64, Q(l) / 64, N, base + Fr(str(round(d / 2, 12)))).run()
            print("   base %s lam = %s: smallest offset error %.8f = %.4f lam/N^2; certified square there: %s; at half of it NO square: %s"
                  % (base, l, d, d * N * N / float(l), z and [round(x, 4) for x in z[0]], below), flush=True)
            ok &= bool(z) and below
    return ok


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "thresholds"
    finish(controls() and dict(thresholds=mode_thresholds, special=mode_special)[m]())
