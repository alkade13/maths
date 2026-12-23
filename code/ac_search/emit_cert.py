#!/usr/bin/env python3
"""Expand a canonical-state path (output of the Rust `ac_search`) into an elementary
AC1/AC2/AC3 move certificate for code/verifier.py.

  emit_cert.py PATHFILE --initial r1,r2 (--trivial | --target q1,q2) [--aut] [--name N]

The bridge is independent of the Rust canonicaliser: it recomputes orbit keys itself,
and at every step searches the concrete rotation-product neighbours of the current
concrete presentation for one in the orbit of the next canonical state.
"""
import argparse
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysearch import canon_cyc, cyc_reduce, finish, inv, neighbours, reduce  # noqa: E402

SIGNED_PERMS = []
for swap in (False, True):
    for sx in (False, True):
        for sy in (False, True):
            m = {"x": "y" if swap else "x", "y": "x" if swap else "y"}
            if sx:
                m["x"] = m["x"].upper()
            if sy:
                m["y"] = m["y"].upper()
            m["X"], m["Y"] = m["x"].swapcase(), m["y"].swapcase()
            SIGNED_PERMS.append(m)


def okey(rels, aut):
    """Orbit key under Sigma (rotation, inversion, swap) [x signed permutations]."""
    def k(rs):
        return tuple(sorted((len(c), c) for c in (canon_cyc(cyc_reduce(r)[1]) for r in rs)))
    if not aut:
        return k(rels)
    return min(k(["".join(m[c] for c in r) for r in rels]) for m in SIGNED_PERMS)


def swap_moves(a, b):
    """(a, b) -> (b, a), 8 elementary moves, valid for arbitrary words."""
    return [["AC2", 0, 1, "R"], ["AC1", 1], ["AC2", 1, 0, "R"], ["AC3", 1, b],
            ["AC1", 1], ["AC2", 0, 1, "R"], ["AC3", 0, inv(a)], ["AC1", 1]]


def apply(rels, moves):
    rels = list(rels)
    for m in moves:
        if m[0] == "AC1":
            rels[m[1]] = inv(rels[m[1]])
        elif m[0] == "AC2":
            i, j = m[1], m[2]
            rels[i] = reduce(rels[i] + rels[j] if m[3] == "R" else rels[j] + rels[i])
        elif m[0] == "AC3":
            rels[m[1]] = reduce(m[2] + rels[m[1]] + inv(m[2]))
    return rels


def match_exact(rels, target):
    """Moves taking rels to target exactly, given they agree as unordered cyclic classes
    up to inversion."""
    moves = []
    def same(p, q):
        return canon_cyc(cyc_reduce(p)[1]) == canon_cyc(cyc_reduce(q)[1])
    if not (same(rels[0], target[0]) and same(rels[1], target[1])):
        moves += swap_moves(rels[0], rels[1])
        rels = apply(rels, moves[-8:])
    assert same(rels[0], target[0]) and same(rels[1], target[1])
    for i in range(2):
        u, q = cyc_reduce(target[i])
        p = rels[i]
        pc = cyc_reduce(p)
        if pc[0]:
            moves.append(["AC3", i, inv(pc[0])])
            p = pc[1]
        rots = [a for a in range(len(q)) if q[a:] + q[:a] == p]
        if not rots:
            moves.append(["AC1", i])
            p = inv(p)
            rots = [a for a in range(len(q)) if q[a:] + q[:a] == p]
        a = rots[0]
        g = reduce(u + q[:a])
        if g:
            moves.append(["AC3", i, g])
        rels[i] = reduce(g + p + inv(g))
    assert rels == list(target), (rels, target)
    return moves


def bridge(path_states, initial, aut):
    cur = tuple(reduce(w) for w in initial)
    moves = []
    assert okey(cur, aut) == okey(path_states[0], aut), "path does not start at initial"
    for nxt in path_states[1:]:
        want = okey(nxt, aut)
        for t, mv in neighbours(cur):
            if okey(t, aut) == want:
                moves += mv
                cur = t
                break
        else:
            raise SystemExit("bridge failed at state %r -> %r" % (cur, nxt))
    return cur, moves


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("path")
    ap.add_argument("--initial", required=True)
    ap.add_argument("--target")
    ap.add_argument("--trivial", action="store_true")
    ap.add_argument("--aut", action="store_true")
    ap.add_argument("--name", default="")
    ap.add_argument("--out")
    a = ap.parse_args()
    states = [ln.split() for ln in open(a.path) if ln.strip() and not ln.startswith("#")]
    initial = a.initial.split(",")
    if a.aut and not a.trivial:
        raise SystemExit("--aut only allowed with --trivial")
    cur, moves = bridge(states, initial, a.aut)
    if a.trivial:
        # cur consists of single letters forming a signed permutation of (x, y)
        assert sorted(cyc_reduce(r)[1].lower() for r in cur) == ["x", "y"], cur
        moves += finish(cur, "xy")
        target = ["x", "y"]
    else:
        target = [reduce(w) for w in a.target.split(",")]
        moves += match_exact(list(cur), target)
    # cross-check and compute statistics
    rels, lengths = [reduce(w) for w in initial], []
    for m in moves:
        rels = apply(rels, [m])
        lengths.append(sum(map(len, rels)))
    assert rels == target, (rels, target)
    cert = {"kind": "moves", "name": a.name, "generators": "xy", "initial": [reduce(w) for w in initial],
            "target": target, "target_match": "exact", "claimed_class": "AC",
            "moves": moves,
            "stats": {"elementary_moves": len(moves), "canonical_steps": len(states) - 1,
                      "peak_total_length": max([sum(map(len, initial))] + lengths),
                      "length_trajectory": lengths,
                      "move_types": {t: sum(1 for m in moves if m[0] == t) for t in ("AC1", "AC2", "AC3")}}}
    out = open(a.out, "w") if a.out else sys.stdout
    json.dump(cert, out)
    print("emitted %d elementary moves, peak %d" % (len(moves), cert["stats"]["peak_total_length"]),
          file=sys.stderr)


if __name__ == "__main__":
    main()
