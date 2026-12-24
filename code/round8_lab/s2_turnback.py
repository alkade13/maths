"""s2_turnback: numerical test (floating point / multiprecision, NOT certified) of the construction in the proof of thm:turnback.

Arms P_j(t) = (-1)^j sqrt(F(t)) e^{it}, 0 <= t <= T (radians), F in [1, 1+W].  q starts at an end of an arm; v0 = q(s) = sqrt(F0) e^{i alpha};
v1, v3 on fixed branches: t_j = alpha + o_j + B_j (contraction), E = F0 - F1 + F(t2) - F3.  E = 0 <=> v2 is on an arm.
For random paths q (inside the annulus with net angle +-pi, +-3pi; diving; leaving outwards; outer ends) the script checks the claimed signs of E at
the ends, the bounds |B_j| <= 2.1 W, 0 <= t_j <= T, finds a zero of E by bisection and measures the four vertices.
Laws: constant speed, F'' = kappa p^2, Fermat, convex piecewise linear, small perturbations.  Control: on the coil Gamma_T with its hairpin
(multiprecision) the sign condition fails for every branch and E has no sign change.          python3 s2_turnback.py   ~110 s"""
import sys, cmath
import numpy as np
from s2_lib import controls, finish
from mpmath import mp, mpf, mpc

pi = np.pi


def family(F, al, F0, o):
    """o = (o1, o2, o3); returns times (t1, t2, t3), E, B, w"""
    b = np.zeros(4)
    for _ in range(60):
        t1, t3 = al + o[0] + b[1], al + o[2] + b[3]; F1, F3 = F(t1), F(t3); M = (F1 + F3) / 2; Z = (F0 - M) / 2 + 1j * (F1 - F3) / 4
        w = Z / ((M + np.sqrt(M * M - 4 * abs(Z) ** 2)) / 2); g = np.angle(1 + w * np.array([1, -1j, -1, 1j])); nb = g - g[0]
        if abs(nb - b).max() < 1e-16: b = nb; break
        b = nb
    t1, t2, t3 = al + o[0] + b[1], al + o[1] + b[2], al + o[2] + b[3]
    return (t1, t2, t3), F0 + F(t2) - F(t1) - F(t3), b, w


def branches(u, De):  return (-(De + u), -(De + 2 * u + pi), -(De + u + pi))          # inner ends, t3 = t1 - pi
def branches_out(u): return (u, 2 * u + pi, u)                                         # outer ends


def run(F, T, W, path, o, sign0, sign1):
    """path: list of (alpha, F0); returns True and data if the signs at the ends are as claimed and a square is found"""
    A = np.array([a for a, _ in path]); G = np.array([g for _, g in path]); s = np.linspace(0, len(path) - 1, 400)
    q = lambda x: (np.interp(x, range(len(path)), A), np.interp(x, range(len(path)), G)); vals = []
    for x in s:
        t, E, b, w = family(F, *q(x), o)
        if not (abs(b).max() <= 2.1 * W and min(t) >= 0 and max(t) <= T): return False, "range %s %s" % (t, abs(b).max() / W)
        vals.append(E)
    if not (sign0 * vals[0] >= -1e-15 and sign1 * vals[-1] >= -1e-15): return False, "signs %g %g" % (vals[0], vals[-1])
    i = next(i for i in range(399) if vals[i] * vals[i + 1] <= 0); a, c = s[i], s[i + 1]; ea = vals[i]
    for _ in range(80):
        m = (a + c) / 2; e = family(F, *q(m), o)[1]
        if ea * e > 0: a = m
        else: c = m
    al, F0 = q((a + c) / 2); t, E, b, w = family(F, al, F0, o); n = [round((al + k * pi / 2 + b[k] - t[k - 1]) / pi) for k in (1, 2, 3)]
    v = [np.sqrt(F0) * cmath.exp(1j * al)] + [(-1) ** n[k] * np.sqrt(F(t[k])) * cmath.exp(1j * t[k]) for k in range(3)]
    err = max(abs(v[(k + 2) % 4] - v[(k + 1) % 4] - 1j * (v[(k + 1) % 4] - v[k])) for k in range(4)); side = abs(v[1] - v[0])
    return err < 1e-12 and side > 1.3, (err, side)


def admissible_u(om_plus):
    u = pi / 2
    while u < om_plus + .11: u += pi
    return u


def random_path(rng, T, F, W, De, osc, kind, m=7, start=None):
    a0, f0 = start if start else (T, F(T)); mx = max(De, 0)
    al = [a0] + [a0 + rng.uniform(min(De, 0) - osc, mx + osc) for _ in range(m)]; g = [f0] + [rng.uniform(1 - W, 1 + 2 * W) for _ in range(m)]
    if kind == "back": al.append(a0 + De); g.append(f0)
    if kind == "dive": al.append(al[-1]); g.append(1 - W)
    if kind == "out": al.append(al[-1]); g.append(1 + 2 * W)
    return list(zip(al, g))


def laws(T):
    """F with F(T) = 1 = min F"""
    out = []
    for p in (.02 / T, .004 / T): out += [("constant speed p T = %.3f" % (p * T), lambda t, p=p: (1 + p * (T - t)) ** 2, p)]
    p = .02 / T
    for k in (1., .1): out.append(("F'' = %.1f p^2" % k, lambda t, k=k: 1 + 2 * p * (T - t) + k * p * p * (T - t) ** 2 / 2, p))
    out.append(("Fermat", lambda t: 1 + 2 * p * (T - t), p))
    out.append(("convex, piecewise linear", lambda t: 1 + 2 * p * (T - t) + .3 * p * max(0, T / 2 - t), p))
    return out


def test_positive():
    rng = np.random.default_rng(3); ok = True
    for T in (4 * pi, 10 * pi, 40 * pi):
        for name, F, p in laws(T):
            W = F(0) - F(T); res = {}
            for _ in range(60):
                for kind in ("back", "dive", "out", "outer end"):
                    De = pi * rng.choice([1, 3]) if T > 5 * pi else pi; osc = rng.uniform(0, min((T - (2 * De + 10)) / 3, 12)) if T > 2 * De + 10 else 0.05; r = res.setdefault(kind, [0, 0])
                    if kind == "outer end":
                        P = random_path(rng, T, F, W, 0, osc, "out", start=(0., F(0.))); u = admissible_u(-min(a for a, _ in P)); o = branches_out(u); sg = (-1, 1)
                    elif kind == "dive": P = random_path(rng, T, F, W, 0, osc, kind); u = admissible_u(max(a for a, _ in P) - T); o = branches(u, 0); sg = (1, -1)
                    elif kind == "back": P = random_path(rng, T, F, W, De, osc, kind); u = admissible_u(max(a for a, _ in P) - T - De); o = branches(u, De); sg = (-1, 1)
                    else: P = random_path(rng, T, F, W, 0, osc, kind); u = admissible_u(max(a for a, _ in P) - T - pi); o = branches(u, pi); sg = (-1, 1)
                    if kind == "outer end": need = max(a for a, _ in P) + 2 * u + pi + .11
                    else: need = T - min(a for a, _ in P) - o[1] + .11
                    if need > T: continue
                    # the sign condition of the theorem
                    if sg[0] < 0:
                        t0 = 0. if kind == "outer end" else T; l = max(abs(F(x + 1e-3) - F(x)) / 1e-3 for x in np.linspace(0, T - .01, 50))
                        if not F(t0) + F(t0 + o[1]) + 6.3 * l * W < F(t0 + o[0]) + F(t0 + o[2]): continue
                    r[1] += 1; g, info = run(F, T, W, P, o, *sg); r[0] += g
                    if not g: print("      FAILED", kind, info)
            print("   T = %.1f %-28s W = %.4f: squares found / paths with the hypotheses: %s" % (T, name, W, {k: "%d/%d" % tuple(v) for k, v in res.items()}), flush=True)
            ok &= all(a == b and b > 0 for a, b in res.values()) if T > 5 * pi else all(a == b for a, b in res.values())
    return ok


def test_perturbed():
    """F = constant speed + g, |g| <= p^2 u(u+pi)/3, with p u(u+pi) <= 1"""
    rng = np.random.default_rng(4); ok = True; T = 40 * pi; p = 2e-4; n = tot = 0
    for _ in range(150):
        u = pi / 2 + pi * rng.integers(0, 17); amp = p * p * u * (u + pi) / 3
        if p * u * (u + pi) > 1 or pi + 2 * u + pi + .2 > T: continue
        f = rng.uniform(.5, 3, 3); ph = rng.uniform(0, 7, 3); c = rng.dirichlet([1, 1, 1]); F = lambda t: 1 + amp + (1 + p * (T - t)) ** 2 - 1 + amp * sum(c[i] * np.sin(f[i] * t + ph[i]) for i in range(3))
        W = max(F(x) for x in np.linspace(0, T, 4000)) - 1 + 2 * amp
        P = random_path(rng, T, F, W * .9, pi, min(u - .2, 1.), "back"); tot += 1; g, info = run(F, T, W, P, branches(u, pi), -1, 1); n += g
        if not g: print("      FAILED", info, u)
    print("   perturbed constant speed: %d of %d" % (n, tot)); return n == tot and tot > 20


def gamma_control():
    """Gamma_T: T = 3 pi + 1/5; hairpin J from A(T) to B(T+pi), then back along B to B(T): net angle -pi; by symmetry use the reversed, rotated path"""
    ok = True
    for name, lawexp in (("Gamma_T: d = 0.01^(2^t)", mpf(1)), ("d = 0.01^(2^(3 t/2pi))", 3 / (2 * mp.pi))):
        T = 3 * mp.pi + mpf(1) / 5; mp.dps = 1800 if lawexp == 1 else 120
        T = 3 * mp.pi + mpf(1) / 5; lawexp = mpf(1) if lawexp == 1 else 3 / (2 * mp.pi)
        d = lambda t: mp.exp(mp.log(mpf(1) / 100) * mpf(2) ** (lawexp * t))
        for u, De in ((mp.pi / 2, mp.pi),):
            o = (-(De + u), -(De + 2 * u + mp.pi), -(De + u + mp.pi)); Es = []
            # path from A(T): along A to T + pi (alpha from T to T + pi, F = F(alpha)), then radially up to F(T): this is -q reversed
            for al, d0 in [(T + mp.pi * k / 12, d(T + mp.pi * k / 12)) for k in range(13)] + [(T + mp.pi, d(T + mp.pi) + (d(T) - d(T + mp.pi)) * k / 12) for k in range(1, 13)]:
                b = [mpf(0)] * 4
                for _ in range(1200 if lawexp == 1 else 200):
                    t1, t3 = al + o[0] + b[1], al + o[2] + b[3]; d1, d3 = d(t1), d(t3); M = 1 + (d1 + d3) / 2; Z = mpc((d0 - (d1 + d3) / 2) / 2, (d1 - d3) / 4)
                    w = Z / ((M + mp.sqrt(M * M - 4 * abs(Z) ** 2)) / 2); g = [mp.arg(1 + w * x) for x in (1, mpc(0, -1), -1, mpc(0, 1))]; nb = [x - g[0] for x in g]
                    ch = max(abs(x - y) for x, y in zip(nb, b)); b = nb
                    if ch < mpf(10) ** (-60): break
                Es.append(d0 + d(al + o[1] + b[2]) - d(t1) - d(t3))
            s0 = d(T) + d(T + o[1]) - d(T + o[0]) - d(T + o[2]); c = all(e > 0 for e in Es) and s0 > 0
            print("   control %s, T = 3 pi + 1/5: sign condition fails (value %s > 0), E > 0 on the whole hairpin: %s" % (name, mp.nstr(s0, 5), c), flush=True); ok &= c
    return ok


if __name__ == "__main__":
    ok = controls(); a, b, c = test_positive(), test_perturbed(), gamma_control(); finish(ok and a and b and c)
