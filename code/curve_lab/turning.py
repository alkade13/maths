"""One-scale turning number tau = min over eps of max over t of diam(arc[t,t+eps]) / |chord|
(arc-length parameter; floating point, exploratory).  Theorem A applies as soon as tau <= sqrt2.
Also reports the number for the exact 'three equal sides' criterion via diam only."""
import csv, os
import numpy as np
import curves


def tau(z, N=720):
    z = np.array(z)
    w = np.append(z, z[0])
    s = np.insert(np.cumsum(np.abs(np.diff(w))), 0, 0)
    u = np.linspace(0, s[-1], N, endpoint=False)
    p = np.interp(u, s, w.real) + 1j * np.interp(u, s, w.imag)
    D = np.abs(p[:, None] - p[None, :])
    best = (np.inf, 0)
    idx = np.arange(N)
    diam = np.zeros(N)
    for k in range(1, N // 2):
        # diam of samples t..t+k : extend by the new endpoint
        new = np.max(D[(idx[:, None] + np.arange(k)) % N, ((idx + k) % N)[:, None]], axis=1)
        diam = np.maximum(diam, new)
        r = np.max(diam / D[idx, (idx + k) % N])
        if k >= 8 and r < best[0]:
            best = (r, k / N)
    return best


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    fam = {"circle": curves.circle(), "ellipse": curves.ellipse(), "ellipse 1:4": curves.ellipse(b=.25),
           "scalene triangle": curves.triangle(), "Lipschitz pair L=1": curves.lipschitz_pair(1.0, 48),
           "Lipschitz pair L=2.4": curves.lipschitz_pair(2.4, 48), "double spiral a=1/2": curves.spiral_pair(.5, turns=4)}
    for h in (.03, .05, .1, .2, .289):
        fam[f"snowflake h={h}"] = curves.snowflake(4, h=h)
    with open(os.path.join(here, "data", "turning.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["curve", "tau", "eps", "criterion_tau_le_sqrt2"])
        for n, z in fam.items():
            t, e = tau(z)
            w.writerow([n, f"{t:.4f}", f"{e:.4f}", t <= 2 ** .5])
            print(f"{n:24s} tau={t:8.4f} eps={e:.3f} {'OK' if t <= 2**.5 else ''}")
