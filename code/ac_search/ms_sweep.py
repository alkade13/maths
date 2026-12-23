#!/usr/bin/env python3
"""Sweep the Miller-Schupp series MS(n, w), n <= 7, |w| <= 7, sigma_x(w) = 0 (the 7 x 170
dataset of Shehper et al.), classifying each presentation with the Rust engine as
  T   AC-trivialised (greedy, canonical under Sigma x signed permutations), or
  AK  AC-equivalent to AK(n) (one-directional sublevel search, Sigma only), or
  ?   unresolved within budget.
Every T / AK claim is converted to an elementary certificate and re-checked by
code/verifier.py before being recorded.

  ms_sweep.py enumerate            -- print the 170 words and check the count
  ms_sweep.py run N1 N2 OUT.jsonl  -- classify n = N1..N2
"""
import itertools
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
from emit_cert import bridge, finish, match_exact, okey  # noqa: E402
from pysearch import canon_cyc, cyc_reduce, inv, reduce  # noqa: E402
from verifier import verify  # noqa: E402

BIN = os.path.join(HERE, "target", "release", "ac_search")


def ms_words(maxlen=7):
    seen, out = set(), []
    for L in range(1, maxlen + 1):
        for t in itertools.product("xXyY", repeat=L):
            w = "".join(t)
            if reduce(w) != w or w.count("x") != w.count("X"):
                continue
            r = cyc_reduce(reduce("X" + w))[1]
            if not r:
                continue
            key = min(r[a:] + r[:a] for a in range(len(r)))
            if key in seen:
                continue
            seen.add(key)
            out.append(w)
    return out


def ms(n, w):
    return [reduce("X" + "y" * n + "x" + "Y" * (n + 1)), reduce("X" + w)]


def ak(n):
    return ["xyxYXY", "x" * n + "Y" * (n + 1)]


def run_engine(args, timeout):
    with tempfile.NamedTemporaryFile("r", suffix=".path", delete=False) as f:
        path = f.name
    try:
        p = subprocess.run([BIN] + args + ["--out", path], capture_output=True, text=True, timeout=timeout)
        if p.returncode != 0:
            return None
        states = [ln.split() for ln in open(path) if ln.strip() and not ln.startswith("#")]
        return states
    except subprocess.TimeoutExpired:
        return None
    finally:
        os.unlink(path)


def certify(initial, states, aut, target):
    cur, moves = bridge(states, initial, aut)
    if target is None:
        moves += finish(cur, "xy")
        tgt = ["x", "y"]
    else:
        moves += match_exact(list(cur), target)
        tgt = target
    cert = {"kind": "moves", "generators": "xy", "initial": initial, "target": tgt,
            "target_match": "exact", "claimed_class": "AC", "moves": moves}
    verify(cert)  # raises on failure
    return cert


def classify(n, w, certdir=None):
    P = ms(n, w)
    L0 = sum(map(len, P))
    rec = {"n": n, "w": w, "relators": P, "length": L0}
    st = run_engine(["greedy", "--src", ",".join(P), "--trivial", "--aut",
                     "--cap", str(min(48, L0 + 14)), "--budget", "400000"], 60)
    if st:
        cert = certify(P, st, True, None)
        rec.update(status="T", moves=len(cert["moves"]), canonical_steps=len(st) - 1)
    else:
        st = run_engine(["sublevel", "--src", ",".join(P), "--tgt", ",".join(ak(n)), "--uni",
                         "--cap", str(min(48, L0 + 6)), "--budget", "3000000"], 90)
        if st:
            cert = certify(P, st, False, ak(n))
            rec.update(status="AK", moves=len(cert["moves"]), canonical_steps=len(st) - 1)
        else:
            rec.update(status="?")
            cert = None
    if cert and certdir:
        cert["name"] = "MS(%d,%s) %s" % (n, w, "trivialisation" if rec["status"] == "T" else "~AC AK(%d)" % n)
        fn = os.path.join(certdir, "MS%d_%s_%s.json" % (n, w, rec["status"]))
        json.dump(cert, open(fn, "w"))
    return rec


if __name__ == "__main__":
    if sys.argv[1] == "enumerate":
        ws = ms_words()
        print(len(ws))
        print(" ".join(ws))
    elif sys.argv[1] == "run":
        n1, n2, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
        certdir = sys.argv[5] if len(sys.argv) > 5 else None
        if certdir:
            os.makedirs(certdir, exist_ok=True)
        ws = ms_words()
        with open(out, "a") as f:
            for n in range(n1, n2 + 1):
                cnt = {"T": 0, "AK": 0, "?": 0}
                for w in ws:
                    rec = classify(n, w, certdir)
                    cnt[rec["status"]] += 1
                    f.write(json.dumps(rec) + "\n")
                    f.flush()
                print("n=%d" % n, cnt, flush=True)
