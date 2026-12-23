"""Generate certificates checked by ../verify_certificate.py."""
import cmath, json, math, os
from fractions import Fraction as F
import numpy as np
import curves
from run_lab import finder, DATA

OUT = os.path.join(DATA, "certs")


def spiral_cert(alpha, theta=1.1, u0=2.0, turns=2, per_turn=48):
    """Largest transversal square with all four vertices on the two spiral arms."""
    z = curves.spiral_pair(alpha, theta, u0, turns, per_turn)
    p, f = curves.to_int(z)
    assert len(p) == len(z)
    r = finder(p, f"cert_spiral_{alpha}", "--top", 100000)
    m = turns * per_turn
    n0 = per_turn                         # index of z_-(u0)
    def locate(e, t):                     # edge -> (sign, u)
        h = 2 * math.pi / per_turn
        if n0 <= e < n0 + m:
            return -1, u0 + h * (e - n0 + t)
        if n0 + m + 1 <= e < n0 + 2 * m + 1:
            return 1, u0 + h * (n0 + 2 * m + 1 - e - t)
        return None
    g = lambda s, u: u ** -alpha * cmath.exp(1j * (u + s * theta / 2))
    dg = lambda s, u: (1j - alpha / u) * g(s, u)
    for sq in r["squares"]:
        loc = [locate(e, float(F(t))) for e, t in zip(sq["edges"], sq["t"])]
        if None in loc:
            continue
        S, u = [l[0] for l in loc], np.array([l[1] for l in loc])
        for _ in range(30):               # Newton on the true curve
            v = [g(s, x) for s, x in zip(S, u)]
            d = [dg(s, x) for s, x in zip(S, u)]
            E = [v[0] + v[2] - v[1] - v[3], v[0] - v[2] + 1j * (v[1] - v[3])]
            J = [[d[0], -d[1], d[2], -d[3]], [d[0], 1j * d[1], -d[2], -1j * d[3]]]
            A = np.array([[w.real for w in J[0]], [w.imag for w in J[0]], [w.real for w in J[1]], [w.imag for w in J[1]]])
            u = u - np.linalg.solve(A, [E[0].real, E[0].imag, E[1].real, E[1].imag])
        if min(u) <= u0 + 0.01 or abs(E[0]) + abs(E[1]) > 1e-12:
            continue
        h = 1e-3
        side = abs(g(S[0], u[0]) - g(S[1], u[1]))
        arcs = [{"sign": s, "u0": str(F(round((x - h) * 10**9), 10**9)), "u1": str(F(round((x + h) * 10**9), 10**9))} for s, x in zip(S, u)]
        c = {"kind": "spiral", "alpha": str(F(alpha)), "theta": str(F(theta).limit_denominator(1000)), "arcs": arcs,
             "side_lower": str(F(math.floor((side - 0.01) * 1000), 1000)),
             "note": f"double spiral z_pm(u)=u^-alpha exp(i(u pm theta/2)), u>={u0}; approximate side {side:.9f}"}
        json.dump(c, open(os.path.join(OUT, f"spiral_alpha_{alpha}.json"), "w"), indent=1)
        print("spiral", alpha, "side", side, "u", u, S)
        return
    print("spiral", alpha, "no square on arms")


def gap_cert(h, depth, s0_over_diam, name):
    z = curves.snowflake(depth, h=h)
    p, f = curves.to_int(z)
    ell = max(abs(b - a) for a, b in zip(z, z[1:] + z[:1]))
    delta = math.ceil(1.5 * h * ell * f) + 2
    diam = max(abs(complex(*a) - complex(*b)) for a in p for b in p)
    json.dump({"kind": "gap", "polygon": p, "delta": delta, "s0": math.floor(s0_over_diam * diam),
               "note": f"snowflake with bump height {h}, depth {depth}; delta/diam={delta/diam:.6f}, s0/diam={s0_over_diam}; scale factor {f}"},
              open(os.path.join(OUT, name), "w"))


def turning_cert(h, depth, name):
    """Snowflake limit curve: natural parameter (each edge -> 4 equal parameter intervals).
    |P_{k+1}-P_k| <= max(h, 1/12) * edge_k, edges shrink by >= 3, so |limit-P_k| <= 1.5*max(h,1/12)*edge_k."""
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    import verify_certificate as V
    z = curves.snowflake(depth, h=h)
    p, f = curves.to_int(z)
    n = len(p)
    delta = math.ceil(1.5 * max(h, 1 / 12) * max(abs(b - a) for a, b in zip(z, z[1:] + z[:1])) * f) + 2
    diam = max(abs(complex(*a) - complex(*b)) for a in p for b in p)
    best = None
    for K in range(n // 12, n // 2, max(1, n // 96)):
        try:
            low = V.check_turning(p, delta, K)
        except AssertionError:
            continue
        if low > 0 and (best is None or low > best[0]):
            best = (low, K)
    if not best:
        print("turning", h, depth, "not certified")
        return
    json.dump({"kind": "turning", "polygon": p, "delta": delta, "shift": best[1], "side_lower": str(math.floor(best[0])),
               "note": f"snowflake h={h} depth {depth}; delta/diam={delta/diam:.6f} side_lower/diam={float(best[0])/diam:.6f}"},
              open(os.path.join(OUT, name), "w"))
    print("turning", h, depth, "K/n", best[1] / n, "side/diam >=", float(best[0]) / diam)


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for a in (0.5, 0.25):
        spiral_cert(a)
    turning_cert(math.sqrt(3) / 6, 4, "turning_koch.json")
    turning_cert(0.2, 3, "turning_snowflake_h0.2.json")
    gap_cert(0.05, 2, 0.388, "gap_snowflake_h0.05.json")
    gap_cert(0.1, 3, 0.415, "gap_snowflake_h0.1.json")
