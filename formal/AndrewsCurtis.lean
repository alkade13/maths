import AndrewsCurtis.Group
import AndrewsCurtis.Moves
import AndrewsCurtis.Family
import AndrewsCurtis.FreeGroup
import AndrewsCurtis.Checker
import AndrewsCurtis.Family2
import AndrewsCurtis.Family3
import AndrewsCurtis.Certificates
import AndrewsCurtis.Stable
import AndrewsCurtis.Invariants
/-!
# Andrews–Curtis: self-contained Lean 4 formalisation (no Mathlib, no `sorry`)

Main contents (all checked by `lake build`; axioms used: `propext`, `Quot.sound` only):

* `AC.Grp`, `AC.FG` — groups and the free group on ℕ (words modulo cancellation).
* `AC.ACStep`, `AC.ACPath`, `AC.ACEquiv` — AC1–AC3 moves on relator tuples in any group;
  `ACPath.symm` (moves are reversible), `ACPath.map` (homomorphisms transport paths),
  `ACEquiv.toRank` (arbitrary conjugators can be replaced by conjugators in `F_n`).
* `AC.SACPath` (AC4 stabilisation, separate), `AC.QPath` (Nielsen / Q**, separate).
* `AC.check_sound` — soundness of the certificate checker used for all move certificates.
* `AC.ms_equiv_ak_grp`, `AC.ms_equiv_ak` — for every n ≥ 2, MS(n, y⁻¹x²y⁻¹) is
  AC-equivalent to AK(n), by a uniform 4n+14-move template.
* `AC.msB_equiv_ak_grp`, `AC.msB_equiv_ak` — for every n ≥ 3, MS(n, yxyx⁻¹y⁻²) is
  AC-equivalent to AK(n), by the uniform 12n+28-move template.
  Both statements are known (Shehper et al. 2024, Thm. 6 with Myasnikov–Myasnikov–Shpilrain:
  the relators are cyclic permutations/inverses of x⁻¹w₀ and x⁻¹w₂, w_k = y⁻ᵏx⁻¹yxy);
  what is new here is the explicit uniform certificate and its formal verification.
* `AC.msF3_equiv_ak_grp`, `AC.msF3_equiv_ak` — for every n ≥ 4, MS(n, x⁻¹yxy⁻ⁿ) is
  AC-equivalent to AK(n) (found by the Miller–Schupp sweep; n = 3 is the kernel-checked
  certificate `AC.Certificates.MS3_XyxYYY_equiv_AK3`).  Not an instance of the w_k family.
* `AC.ms2_YxxY_trivial` — corollary: MS(2, y⁻¹x²y⁻¹) is AC-trivial.
* `AC.Certificates.*` — kernel-checked certificates (AK(2) trivialisation, MS(3)–AK(3)
  equivalences reproducing Carreras 2026, family instances).
* `AC.detAbs_path` — |det| of the exponent matrix is an AC-invariant, and
  `AC.detAbs_trivial`, `AC.detAbs_AK3` — it collapses (value 1 on both).
-/

namespace AC
open FG

/-- `AK(2)` written via the family's word form coincides with the string form. -/
theorem akW_zero : (akW 0).map mk = pres ["xyxYXY", "xxYYY"] := rfl

/-- **Corollary.** `MS(2, y⁻¹x²y⁻¹) = ⟨x, y | x⁻¹y²xy⁻³, x⁻¹y⁻¹x²y⁻¹⟩` is AC-trivial
(conjugators in `F₂`): combine the family theorem at `n = 2` with the AK(2) certificate. -/
theorem ms2_YxxY_trivial : ACPath (InRank 2) ((msW 0).map mk) (pres ["x", "y"]) :=
  (ms_equiv_ak 0).trans (akW_zero ▸ Certificates.AK2_trivial)

/-- Sanity link between the uniform k = 2 theorem and the kernel-checked JSON certificate:
at `n = 3` both have the same endpoints. -/
example : (msF3W 0).map mk = pres ["XyyyyxYYYYY", "XXyxYYYY"] := rfl

example : (msBW 0).map mk = pres ["XyyyxYYYY", "XyxyXYY"] ∧
    (akW3 0).map mk = pres ["xyxYXY", "xxxYYYY"] := ⟨rfl, rfl⟩

end AC
