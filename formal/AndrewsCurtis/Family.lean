import AndrewsCurtis.Moves
/-!
# A parametric family: `MS(n, y⁻¹x²y⁻¹)` is AC-equivalent to `AK(n)` for every `n ≥ 2`

We prove, in an *arbitrary* group `G` and for arbitrary `x y : G`, that the pair

  MS(n) = ( x⁻¹ yⁿ x y⁻⁽ⁿ⁺¹⁾ ,  x⁻¹ y⁻¹ x x y⁻¹ )

is connected by AC1–AC3 moves (conjugators unrestricted elements of `G`) to

  AK(n) = ( x y x y⁻¹ x⁻¹ y⁻¹ ,  xⁿ y⁻⁽ⁿ⁺¹⁾ ).

Every conjugator used is a word in `x, y`, so specialising to the free group gives the
statement for presentations (see `AndrewsCurtis/FreeGroup.lean`).  The move sequence is the
template found by `code/ac_search` and checked for n = 2..60 by `code/verifier.py`
(`code/ac_search/family_ms_ak.py`); it has 4n + 14 elementary moves.
-/

namespace AC
open Pair

variable {G : Type u} [Grp G]

section
variable (y p : G) (hc : y * p = p * y)
include hc

/-- Commutation rewrites pushing `p` (a power of `y`) to the left of `y^{±1}`. -/
theorem comm_lemmas :
    (y * p = p * y) ∧ (∀ z, y * (p * z) = p * (y * z)) ∧
    (y⁻¹ * p = p * y⁻¹) ∧ (∀ z, y⁻¹ * (p * z) = p * (y⁻¹ * z)) ∧
    (y * p⁻¹ = p⁻¹ * y) ∧ (∀ z, y * (p⁻¹ * z) = p⁻¹ * (y * z)) ∧
    (y⁻¹ * p⁻¹ = p⁻¹ * y⁻¹) ∧ (∀ z, y⁻¹ * (p⁻¹ * z) = p⁻¹ * (y⁻¹ * z)) := by
  have h3 : y⁻¹ * p = p * y⁻¹ := by
    have := congrArg (fun t => y⁻¹ * t * y⁻¹) hc
    simpa using this.symm
  have h5 : y * p⁻¹ = p⁻¹ * y := by
    have := congrArg (fun t => p⁻¹ * t * p⁻¹) hc
    simpa using this.symm
  have h7 : y⁻¹ * p⁻¹ = p⁻¹ * y⁻¹ := by
    have := congrArg (fun t => t⁻¹) hc
    simpa using this.symm
  refine ⟨hc, fun z => ?_, h3, fun z => ?_, h5, fun z => ?_, h7, fun z => ?_⟩
  · rw [← Grp.mul_assoc', hc, Grp.mul_assoc']
  · rw [← Grp.mul_assoc', h3, Grp.mul_assoc']
  · rw [← Grp.mul_assoc', h5, Grp.mul_assoc']
  · rw [← Grp.mul_assoc', h7, Grp.mul_assoc']
end

/-- The braid relator in the orientation used during the walk. -/
def B0 (x y : G) : G := y * x * y * x⁻¹ * y⁻¹ * x⁻¹

/-- The walk: each step moves one `y` out of the prefix power and one `x` into the
middle power, using the braid relator. -/
theorem walk (x y Z : G) (t : List G) :
    ∀ (a b : Nat), ACEquiv [B0 x y, x * Z * npow x (a + b) * y⁻¹ * x⁻¹] t →
      ACEquiv [B0 x y, npow y a * x * Z * npow x b * y⁻¹ * x⁻¹] t
  | 0, b, h => by simpa using h
  | a + 1, b, h => by
    refine inv0 rfl ?_
    refine mul10 rfl ?_
    refine inv0 (a' := B0 x y) (by simp) ?_
    refine conj1 y⁻¹ trivial (b' := npow y a * x * Z * npow x (b + 1) * y⁻¹ * x⁻¹) ?_ ?_
    · rw [npow_succ' y a, npow_succ x b]; simp [B0]
    · exact walk x y Z t a (b + 1) (by rw [show a + (b + 1) = a + 1 + b by omega]; exact h)

/-- **Theorem (parametric family).** For every `m`, with `n = m + 2`:
`MS(n, y⁻¹x²y⁻¹)` is AC-equivalent to `AK(n)`, in any group. -/
theorem ms_equiv_ak_grp (x y : G) (m : Nat) :
    ACEquiv [x⁻¹ * npow y (m + 2) * x * (npow y (m + 3))⁻¹, x⁻¹ * y⁻¹ * x * x * y⁻¹]
            [x * y * x * y⁻¹ * x⁻¹ * y⁻¹, npow x (m + 2) * (npow y (m + 3))⁻¹] := by
  -- abbreviations: p = y^m, so y^n = p y y,  y^(n+1) = p y y y,  y^(n-1) = p y
  have hc : y * npow y m = npow y m * y := npow_comm y m
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := comm_lemmas y (npow y m) hc
  generalize hp : npow y m = p at c1 c2 c3 c4 c5 c6 c7 c8
  have e2 : npow y (m + 2) = p * y * y := by rw [← hp]; rfl
  have e3 : npow y (m + 3) = p * y * y * y := by rw [← hp]; rfl
  rw [e2, e3]
  -- M1
  refine conj0 (x⁻¹ * (p * y * y)⁻¹ * x) trivial
    (a' := (p * y * y * y)⁻¹ * x⁻¹ * (p * y * y) * x) (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine mul10 rfl ?_
  refine conj1 (y * x) trivial
    (b' := x * x * (p * y * y * y * y)⁻¹ * x⁻¹ * (p * y)) (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- M2
  refine conj1 x⁻¹ trivial
    (b' := x * (p * y * y * y * y)⁻¹ * x⁻¹ * (p * y) * x) (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine conj0 ((p * y * y)⁻¹ * x * (p * y * y * y)) trivial
    (a' := x * (p * y * y * y)⁻¹ * x⁻¹ * (p * y * y)) (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine inv0 rfl ?_
  refine mul10 rfl ?_
  refine inv0 (a' := x * (p * y * y * y)⁻¹ * x⁻¹ * (p * y * y)) (by simp) ?_
  refine conj1 ((p * y * y * y) * x⁻¹) trivial
    (b' := y⁻¹ * x⁻¹ * (p * y) * x * (p * y * y)⁻¹ * x) (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- M3
  refine conj1 ((p * y)⁻¹ * x * y) trivial
    (b' := x * (p * y * y)⁻¹ * x * y⁻¹ * x⁻¹ * (p * y)) (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine inv1 rfl ?_
  refine mul01 rfl ?_
  refine inv1 (b' := x * (p * y * y)⁻¹ * x * y⁻¹ * x⁻¹ * (p * y)) (by simp) ?_
  refine conj0 ((p * y * y) * x⁻¹) trivial
    (a' := y⁻¹ * x⁻¹ * y * x * y * x⁻¹) (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- M4
  refine conj1 (x⁻¹ * (p * y * y) * x⁻¹) trivial
    (b' := y⁻¹ * x⁻¹ * (p * y) * x * (p * y * y)⁻¹ * x) (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine inv0 rfl ?_
  refine mul10 rfl ?_
  refine inv0 (a' := y⁻¹ * x⁻¹ * y * x * y * x⁻¹) (by simp) ?_
  refine conj1 (y⁻¹ * x * y) trivial
    (b' := p * x * (p * y * y)⁻¹ * npow x 2 * y⁻¹ * x⁻¹)
    (by simp [npow, c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- rotate r₀ to the braid relator B0
  refine conj0 (x * y) trivial (a' := B0 x y) (by simp [B0]) ?_
  -- walk m times
  rw [← hp]
  refine walk x y (npow y m * y * y)⁻¹ _ m 2 ?_
  -- finish
  refine conj1 (npow y m * y * y * x⁻¹) trivial
    (b' := npow x (m + 2) * (npow y m * y * y * y)⁻¹) ?_ ?_
  · rw [show m + 2 = m + 2 from rfl]; simp
  refine inv0 (a' := x * y * x * y⁻¹ * x⁻¹ * y⁻¹) (by simp [B0]) ?_
  exact done rfl rfl

end AC
