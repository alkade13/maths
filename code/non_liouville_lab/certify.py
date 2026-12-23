"""Certificates for the LIMIT curves gamma = lim P_k, not only for the stages.

An edge of P_K that was already an edge of P_(K-1) is never modified again (see families.py: only the innermost
turn of a spiral, the straight segments that still contain gaps of later levels, and the Osgood arc are refined).
A transversal square carried by four such edges is therefore inscribed in gamma.  The integer model differs from the
curve by less than 2 units (rounding); the robust-square certificate with delta = 2 absorbs that.

    python3 certify.py && python3 ../verify_certificate.py data/certs/*.json
"""
import json, os, subprocess, sys
import families as fam
from run import BIN, HERE, WORK, DATA
sys.path.insert(0, os.path.join(HERE, ".."))
from verify_certificate import robust_square

OUT = os.path.join(DATA, "certs")
STAGE = {"t1_spiral": 3, "t1_coils": 2, "t1_adversarial": 2, "t2_cantor": 1, "t3_osgood_spiral": 3}


def edges(z):
    r = lambda w: (round(w.real, 9), round(w.imag, 9))
    return {(r(a), r(b)) for a, b in zip(z, z[1:] + z[:1])}


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(WORK, exist_ok=True)
    for name, K in STAGE.items():
        f = fam.FAMILIES[name][0]
        z = [complex(w) for w in f(K)[0]]
        P, _ = fam.curves.to_int(z)
        assert len(P) == len(z)
        old = edges([complex(w) for w in f(K - 1)[0]])
        r9 = lambda w: (round(w.real, 9), round(w.imag, 9))
        keep = {i for i in range(len(z)) if (r9(z[i]), r9(z[(i + 1) % len(z)])) in old}
        path = os.path.join(WORK, f"cert_{name}.txt")
        with open(path, "w") as fh:
            fh.writelines(f"{x} {y}\n" for x, y in P)
        r = json.loads(subprocess.run([BIN, path, "--json", "--top", "100000000"], capture_output=True, text=True, check=True).stdout)
        n, D = len(P), r["diam"]
        good = [s for s in r["squares"] if all(e in keep for e in s["edges"]) and s["robust_radius"] > 1000]
        s = max(good, key=lambda s: s["side"])
        segs = [[*P[e], *P[(e + 1) % n]] for e in s["edges"]]
        low = robust_square(segs, 2)
        c = {"kind": "robust_square", "segments": segs, "delta": "2", "side_lower": str(int(low)), "family": name,
             "note": "edges unchanged in all later stages; the limit curve inscribes this square up to rounding"}
        with open(os.path.join(OUT, name + ".json"), "w") as fh:
            json.dump(c, fh, indent=1)
        print(f"{name}: {len(keep)}/{n} permanent edges, limit curve inscribes a square of side >= {float(low) / D:.6f} diam")
