# Summary — Andrews–Curtis research mission

**Bottom line.** Neither the Andrews–Curtis conjecture (AC, unstabilised) nor its stable
version (sAC) was resolved, and no claim here bears on either one directly. What was
produced:

* verified certificates, and formal proofs, for infinite families of Miller–Schupp
  presentations that are AC-equivalent to AK(n);
* one such family that is, as far as I can tell, new;
* computer-assisted lower bounds at the length-14 frontier;
* a classification sweep of the Miller–Schupp series;
* a documented set of invariants that collapse.

All move claims are checked by an independent 195-line verifier. The main theorems are
checked by the Lean 4 kernel (no `sorry`, no `native_decide`, axioms `propext` and
`Quot.sound` only).

The three relations are kept apart throughout:

* AC: moves AC1–AC3 only;
* Q\*\*: adds Nielsen automorphisms;
* sAC: adds AC4 stabilisation.

Every result below is plain AC.

## Results, by epistemic status

| # | statement | status | where |
|---|---|---|---|
| 1 | MS(n, y⁻¹x²y⁻¹) ~AC AK(n), all n ≥ 2, uniform 4n+14 moves | **Lean proof ∀n**, verifier n=2..60; *known* (case k=0 of Shehper et al. Thm 6) | `Family.lean`, `family_ms_ak.py` |
| 2 | MS(n, yxyx⁻¹y⁻²) ~AC AK(n), all n ≥ 3, uniform 12n+28 moves | **Lean proof ∀n**, verifier n=3..80; *known* (k=2) | `Family2.lean`, `family_msB.py` |
| 3 | **MS(n, x⁻¹yxy⁻ⁿ) ~AC AK(n), all n ≥ 3**, uniform 28n+6 moves | **Lean proof ∀n≥4** + kernel-checked n=3, verifier n=3..80; new to my knowledge, but the only new link is MS(n,x⁻¹yxy⁻ⁿ) ~ MS(n,w_{n−1}) | `Family3.lean`, `family_F3.py` |
| 4 | MS(n,w) ~AC AK(n) for further words (e.g. n-dependent F1, F2, F4, F5 at n=3,4,5; F2 also at n=6; fixed G1=y²x⁻¹y⁻¹xy⁻¹ at n=3,4,5 and G2=y⁻¹xy⁻¹x⁻¹y⁻² at n=3..6) | verified certificates only; no general-n claim | `certificates/new/`, sweep certs |
| 5 | Rotation-product sublevel component of P1 at total length ≤ 30 (42.45M states) contains neither AK(3) nor P2; that of P2 at ≤ 28 (15.04M) contains neither AK(3) nor P1 | computer-assisted, engine-relative (strengthens the published GS bound ≥ 27 to ≥ 31 / ≥ 29 in a larger graph); **not** an AC-inequivalence | `runs/P1_uni_cap30.log`, `runs/P2_uni_cap28.log` |
| 6 | Unstabilised AK(3): its component, modulo signed generator permutations, contains no trivial presentation up to total length 28 (8,650,489 states); AK(4): none up to 29 (7,497,167 states), and AK(4)'s component at ≤ 28 (16.5M states) does not contain AK(3) | computer-assisted, engine-relative; says nothing about AC-triviality via longer relators | `runs/ak_ladder.log` |
| 7 | Miller–Schupp sweep n ≤ 7, \|w\| ≤ 7 (171 words per n): 591 AC-trivialised, 58 ~AC AK(n) (40 of them not covered by published theorems), 558 unresolved within budget (19 of which are known ~AK(n)) | verified certificates for every T/AK entry | `runs/sweep/`, `sweep_report.py` |
| 8 | Track A: \|det\| of the exponent matrix; AC-orbit signatures in 9 finite quotients — invariant, and both **collapse** on every trivial-group benchmark; the free nilpotent class-2 quotient collapses by an argument | proved invariance (det: Lean); 10,000-walk stress test, zero drift | `invariant_lab/`, `certificates/invariants/` |

## Corrections made during the work (failure log)

* Results 1 and 2 were first logged as new families. Comparing relators up to rotation and
  inversion showed that they are the cases k = 0 and k = 2 of Shehper et al.'s
  MS(n, w_k) ~ AK(n). The claims were downgraded everywhere. `sweep_report.py` now runs this
  check mechanically.
* Result 3's prefix was later recognised to be an elementary realisation of the same
  w_k-chain. The claim was narrowed to the 6-step link.
* A first draft of the k=2 template had one wrong conjugator. The verifier rejected all
  78 generated certificates until it was fixed.
* The first sweep crashed on a non-cyclically-reduced relator (in MS(1, xyXY)); the
  verifier rejected the certificate. This was fixed and the sweep re-run.
* A bidirectional frontier search would have exhausted RAM. It was replaced by
  one-directional component exhaustion.

## Reproduce

```bash
python3 code/test_verifier.py                      # verifier + AK(2) regression
bash code/verify_all.sh                            # all JSON certificates
(cd code/ac_search && cargo build --release && ./bench.sh)
(cd formal && lake build)                          # Lean 4.15, no Mathlib
python3 code/ac_search/sweep_report.py             # sweep table + literature coverage
```
