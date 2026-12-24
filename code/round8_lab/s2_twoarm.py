"""s2_twoarm: check (60 digits, NOT certified) of the identities and of the expansion used in the paper proof of thm:twoarm.

1. random squares: S = S_e + delta, S = p(a^2-b^2)/4r, X = p a r_a/2D, Y = p b r_b/2D for constant speed arms fitted through them.
2. two-level case a_e = A, b_e = s A: solve X, Y, a, b (M = 1), put G = a^2 - b^2 - 4 r delta/q; claim
   | G - G0 | <= 0.6 A eps^4,  G0 = -(s A eps^3/2pi)(1/(pi^2A^2) - 1/3),  eps = q A.       Control: with 1/3 replaced by 1/4 the claim fails.   ~5 s"""
import random
from s2_lib import controls, finish
from mpmath import mp, mpf, mpc, atanh, sqrt, pi, im, re, arg

mp.dps = 60


def identities(rng):
    """squares z = w or u; x_k = D|1+i^-k z|^2; rho = R - p tau defines tau_k; compare the exact formulas"""
    worst = mpf(0)
    for _ in range(300):
        z = mpc(rng.uniform(-.3, .3), rng.uniform(-.3, .3)); D = mpf(rng.uniform(.5, 2)); p = mpf(rng.uniform(.01, 1)); R = mpf(3)
        rho = [sqrt(D) * abs(1 + z * mpc(0, -1) ** k) for k in range(4)]; t = [(R - x) / p for x in rho]; a, b = t[2] - t[0], t[3] - t[1]
        ra, rb = (rho[0] + rho[2]) / 2, (rho[1] + rho[3]) / 2; S = t[0] - t[1] + t[2] - t[3]; g = [arg(1 + z * mpc(0, -1) ** k) for k in range(4)]
        worst = max(worst, abs(S - p * (a * a - b * b) / (2 * (ra + rb))), abs(re(z) - p * a * ra / (2 * D)), abs(im(z) - p * b * rb / (2 * D)),
                    abs(g[0] - g[1] + g[2] - g[3] + 2 * im(atanh(z * z))), abs(g[2] - g[0] + 2 * im(atanh(z))), abs(g[3] - g[1] - 2 * im(atanh(mpc(0, 1) * z))))
    return worst < mpf(10) ** -50


def G(A, s, q):
    a, b, z = mpf(A), mpf(s * A), mpc(0)
    for _ in range(200):
        D = 1 / (1 + abs(z) ** 2); ra, rb = sqrt(1 - q * q * a * a / 4), sqrt(1 - q * q * b * b / 4); z = mpc(q * a * ra, q * b * rb) / (2 * D)
        n = (A - im(atanh(z)) / pi, s * A + im(atanh(mpc(0, 1) * z)) / pi); d = abs(n[0] - a) + abs(n[1] - b); a, b = n
        if d < mpf(10) ** -57: break
    return a * a - b * b + 2 * (ra + rb) * im(atanh(z * z)) / (pi * q)


def expansion(c):
    w = mpf(0)
    for A2 in list(range(1, 12)) + [50, 401]:
        for s in (1, -1):
            for e in (mpf(".0102"), mpf(".003"), mpf(".0003")):
                A = mpf(A2) / 2; g = G(A, s, e / A); g0 = -s * A * e ** 3 / (2 * pi) * (1 / (pi * A) ** 2 - c); w = max(w, abs(g - g0) / (A * e ** 4))
    return w


if __name__ == "__main__":
    ok = controls(); i = identities(random.Random(1)); w = expansion(mpf(1) / 3); bad = expansion(mpf(1) / 4)
    print("   identities:", i, "| two-level: max |G-G0|/(A eps^4) =", mp.nstr(w, 5), "(proof: 0.6) | control with 1/4:", mp.nstr(bad, 5)); finish(ok and i and w < .6 and bad > .6)
