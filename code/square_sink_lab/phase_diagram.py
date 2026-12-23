"""Local index W of the two-armed logarithmic spiral germs r = exp(-a theta), arms at angular distance psi.

Floating-point map (data/phase_diagram.npz) on a grid; a value is kept only if the winding number is well resolved.  The germs
with |W| odd are candidates for square sinks.  Exact polygonal germs in the odd regions are certified by sinks.py.
"""
import os, sys
import numpy as np
from concurrent.futures import ProcessPoolExecutor

HERE, TP = os.path.dirname(os.path.abspath(__file__)), 2 * np.pi


def W(a, psi, n=9000):
    """(W, largest step of the angle, distance of g from 0).  Arms exp(u + i(p - u/a)), p = 0 (incoming) and p = psi."""
    P = lambda p, u: np.exp(u + 1j * (p - u / a))
    ph = lambda v: np.mod(np.angle(v) + np.log(np.abs(v) + 1e-300) / a, TP)
    left0 = ph(np.array([1 - 1e-6j * (a - 1j)]))[0] < psi

    def f(v, scale):                                             # < 0 on the left, about distance/scale
        x = ph(v); y = np.where(x < psi, np.minimum(x, psi - x), -np.minimum(x - psi, TP - x))
        y = y * np.abs(v) * a / np.sqrt(1 + a * a) / scale
        return -y if left0 else y
    U, U2 = -np.logspace(-6, np.log10(8), n), np.linspace(-8, 8, 3 * n)
    ang, mar = [], []
    for A, B in ((np.ones(n, complex), P(0, U)), (P(0, np.minimum(0, -U2)), P(psi, np.minimum(0, U2))), (P(psi, U[::-1]), np.full(n, P(psi, 0.0)))):
        w = 1j * (B - A); s = np.abs(w); g1, g2 = f(A + w, s), f(B + w, s)
        ang.append(np.arctan2(g2, g1)); mar.append(np.maximum(abs(g1), abs(g2)))
    d = np.diff(np.concatenate(ang)); d = (d + np.pi) % TP - np.pi
    return d.sum() / TP, np.abs(d).max(), np.concatenate(mar).min()


PSI, A = np.linspace(0.05, TP - 0.05, 121), np.exp(np.linspace(np.log(0.12), np.log(0.6), 60))
def row(a): return [W(a, p) for p in PSI]

if __name__ == "__main__":
    with ProcessPoolExecutor(4) as ex: R = np.array(list(ex.map(row, A)))
    ok = (R[..., 1] < 1.2) & (abs(R[..., 0] - np.rint(R[..., 0])) < 1e-6)
    Wi = np.where(ok, np.rint(R[..., 0]), 99).astype(int)
    np.savez(os.path.join(HERE, "data", "phase_diagram.npz"), a=A, psi=PSI, W=Wi, margin=R[..., 2])
    good = Wi != 99
    anti = [(Wi[i, j], Wi[i, -1 - j]) for i in range(len(A)) for j in range(len(PSI)) if good[i, j] and good[i, -1 - j]]
    print("resolved %.1f%%; values" % (100 * good.mean()), {int(k): int((Wi == k).sum()) for k in np.unique(Wi)})
    print("antisymmetric under psi -> 2 pi - psi:", all(x == -y for x, y in anti), "; W = 0 on psi = pi:", bool((Wi[:, 60][good[:, 60]] == 0).all()))
    print("W = 0 for all resolved a >= %.3f" % A[max(i for i in range(len(A)) if (Wi[i][good[i]] != 0).any()) + 1])
