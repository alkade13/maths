import AndrewsCurtis.Checker
/-!
# Uniform certificate for `MS(n, y x y x⁻¹ y⁻²) ~_AC AK(n)`, `n ≥ 3`

The second relator `x⁻¹·yxyx⁻¹y⁻²` is a cyclic permutation of `x⁻¹·w₂`, `w₂ = y⁻²x⁻¹yxy`, so the
statement is the case `k = 2` of Shehper et al. (arXiv:2408.15332, Thm. 6 with [MMS02]).  What is
formalised here is the explicit `12n + 28`-move template of `code/ac_search/family_msB.py`
(found by the search engine), in an arbitrary group.  Consecutive conjugations are merged into
one, so the Lean path has fewer steps than the JSON certificate; the states visited are the same.
-/

namespace AC
open Pair

variable {G : Type u} [Grp G]

theorem eq0 {S : G → Prop} {a a' b : G} {t : List G} (e : a = a') (h : ACPath S [a', b] t) :
    ACPath S [a, b] t := e ▸ h

/-- Loop B: `r₀ = y⁻¹x⁻¹ Q x⁻ᵇ y x y⁻ᵃ` absorbs `r₁ = x⁻¹Qx⁻¹Q⁻¹xy`, moving one letter. -/
theorem loopB (x y Q : G) (t : List G) :
    ∀ a b : Nat,
      ACEquiv [y⁻¹ * x⁻¹ * Q * (npow x (a + b))⁻¹ * y * x, x⁻¹ * Q * x⁻¹ * Q⁻¹ * x * y] t →
      ACEquiv [y⁻¹ * x⁻¹ * Q * (npow x b)⁻¹ * y * x * (npow y a)⁻¹,
               x⁻¹ * Q * x⁻¹ * Q⁻¹ * x * y] t
  | 0, b, h => by simpa using h
  | a + 1, b, h => by
    refine mul01 rfl ?_
    refine conj0 (npow y a * x⁻¹ * y⁻¹ * npow x b * Q⁻¹ * x * y) trivial
      (a' := y⁻¹ * x⁻¹ * Q * (npow x (b + 1))⁻¹ * y * x * (npow y a)⁻¹) ?_ ?_
    · rw [npow_succ' y a, npow_succ x b]; simp
    · exact loopB x y Q t a (b + 1) (by rw [show a + (b + 1) = a + 1 + b by omega]; exact h)

/-- Loop D: the braid walk `r₀ ← y⁻¹ (r₀ B⁻¹) y` with `B = yxyx⁻¹y⁻¹x⁻¹` in position 1. -/
theorem loopD (x y W : G) (t : List G) :
    ∀ a b : Nat,
      ACEquiv [W * npow x (a + b) * y⁻¹ * x⁻¹, y * x * y * x⁻¹ * y⁻¹ * x⁻¹] t →
      ACEquiv [npow y a * W * npow x b * y⁻¹ * x⁻¹, y * x * y * x⁻¹ * y⁻¹ * x⁻¹] t
  | 0, b, h => by simpa using h
  | a + 1, b, h => by
    refine inv1 rfl ?_
    refine mul01 rfl ?_
    refine inv1 (b' := y * x * y * x⁻¹ * y⁻¹ * x⁻¹) (by simp) ?_
    refine conj0 y⁻¹ trivial (a' := npow y a * W * npow x (b + 1) * y⁻¹ * x⁻¹) ?_ ?_
    · rw [npow_succ' y a, npow_succ x b]; simp
    · exact loopD x y W t a (b + 1) (by rw [show a + (b + 1) = a + 1 + b by omega]; exact h)

/-- Loop E: `r₀ ← g (r₀ C⁻¹) g⁻¹` with `C = x⁻¹yxyx⁻¹y⁻¹`. -/
theorem loopE (x y P : G) (t : List G) :
    ∀ a b : Nat,
      ACEquiv [x⁻¹ * y * x * (npow y (a + b))⁻¹ * P * y⁻¹, x⁻¹ * y * x * y * x⁻¹ * y⁻¹] t →
      ACEquiv [x⁻¹ * y * x * (npow y b)⁻¹ * P * y⁻¹ * (npow x a)⁻¹,
               x⁻¹ * y * x * y * x⁻¹ * y⁻¹] t
  | 0, b, h => by simpa using h
  | a + 1, b, h => by
    refine inv1 rfl ?_
    refine mul01 rfl ?_
    refine inv1 (b' := x⁻¹ * y * x * y * x⁻¹ * y⁻¹) (by simp) ?_
    refine conj0 (npow x a * y * P⁻¹ * npow y b * x⁻¹ * y⁻¹ * x) trivial
      (a' := x⁻¹ * y * x * (npow y (b + 1))⁻¹ * P * y⁻¹ * (npow x a)⁻¹) ?_ ?_
    · rw [npow_succ' x a, npow_succ y b]; simp
    · exact loopE x y P t a (b + 1) (by rw [show a + (b + 1) = a + 1 + b by omega]; exact h)

/-- **Theorem (uniform certificate, k = 2).** For `n = m + 3`,
`MS(n, yxyx⁻¹y⁻²) = ⟨x,y | x⁻¹yⁿxy⁻⁽ⁿ⁺¹⁾, x⁻¹yxyx⁻¹y⁻²⟩` is AC-equivalent to `AK(n)`,
in any group. -/
theorem msB_equiv_ak_grp (x y : G) (m : Nat) :
    ACEquiv [x⁻¹ * npow y (m + 3) * x * (npow y (m + 4))⁻¹, x⁻¹ * y * x * y * x⁻¹ * y⁻¹ * y⁻¹]
            [x * y * x * y⁻¹ * x⁻¹ * y⁻¹, npow x (m + 3) * (npow y (m + 4))⁻¹] := by
  rw [show npow y (m + 3) = npow y (m + 2) * y from rfl,
      show npow y (m + 4) = npow y (m + 2) * y * y from rfl,
      show npow x (m + 3) = npow x (m + 2) * x from rfl]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := comm_lemmas y (npow y (m + 2)) (npow_comm y _)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := comm_lemmas x (npow x (m + 2)) (npow_comm x _)
  generalize hQ : npow y (m + 2) = Q at *
  generalize hR : npow x (m + 2) = R at *
  -- Phase A
  refine inv0 (a' := Q * y * y * x⁻¹ * (Q * y)⁻¹ * x) (by simp) ?_
  refine mul10 rfl ?_
  refine inv0 (a' := x⁻¹ * (Q * y) * x * (Q * y * y)⁻¹) (by simp) ?_
  refine conj1 (y⁻¹ * x) trivial (b' := x * y * x⁻¹ * Q * x⁻¹ * Q⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine conj1 x⁻¹ trivial (b' := y * x⁻¹ * Q * x⁻¹ * Q⁻¹ * x) (by simp) ?_
  refine mul01 rfl ?_
  refine conj0 (Q⁻¹ * x) trivial (a' := y * x * (Q * y)⁻¹ * x⁻¹ * Q * x⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine conj0 (Q * x⁻¹ * y⁻¹) trivial (a' := y⁻¹ * x⁻¹ * Q * x⁻¹ * y * x * Q⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine conj1 y⁻¹ trivial (b' := x⁻¹ * Q * x⁻¹ * Q⁻¹ * x * y) (by simp) ?_
  -- Phase B (loop, n - 1 times)
  refine eq0 (a' := y⁻¹ * x⁻¹ * Q * (npow x 1)⁻¹ * y * x * (npow y (m + 2))⁻¹)
    (by rw [hQ]; simp [npow]) ?_
  refine loopB x y Q _ (m + 2) 1 ?_
  refine eq0 (a' := y⁻¹ * x⁻¹ * Q * (R * x)⁻¹ * y * x) (by rw [← hR]; rfl) ?_
  -- Phase C
  refine mul10 rfl ?_
  refine conj1 x trivial (b' := Q * (R * x * x)⁻¹ * y) (by simp) ?_
  refine conj0 (x * y) trivial (a' := Q * (R * x)⁻¹ * y * x * y⁻¹ * x⁻¹) (by simp) ?_
  refine inv0 (a' := x * y * x⁻¹ * y⁻¹ * (R * x) * Q⁻¹) (by simp) ?_
  refine mul10 rfl ?_
  refine inv0 (a' := Q * (R * x)⁻¹ * y * x * y⁻¹ * x⁻¹) (by simp) ?_
  refine conj1 (R * x * Q⁻¹) trivial (b' := x⁻¹ * y * x * y * x⁻¹ * y⁻¹)
    (by simp [d1, d2, d3, d4, d5, d6, d7, d8]) ?_
  refine conj1 x trivial (b' := y * x * y * x⁻¹ * y⁻¹ * x⁻¹) (by simp) ?_
  -- Phase D (braid walk, n - 1 times)
  refine eq0 (a' := npow y (m + 2) * ((R * x)⁻¹ * y) * npow x 1 * y⁻¹ * x⁻¹)
    (by rw [hQ]; simp [npow]) ?_
  refine loopD x y ((R * x)⁻¹ * y) _ (m + 2) 1 ?_
  refine eq0 (a' := (R * x)⁻¹ * y * (R * x) * y⁻¹ * x⁻¹) (by rw [← hR, show npow x (m + 2 + 1) = npow x (m + 2) * x from rfl]) ?_
  refine conj0 R trivial (a' := x⁻¹ * y * (R * x) * y⁻¹ * (R * x)⁻¹)
    (by simp [d1, d2, d3, d4, d5, d6, d7, d8]) ?_
  refine conj1 (y * x * y⁻¹ * x⁻¹ * y⁻¹) trivial (b' := x⁻¹ * y * x * y * x⁻¹ * y⁻¹) (by simp) ?_
  -- Phase E (loop, n times)
  refine eq0 (a' := x⁻¹ * y * x * (npow y 0)⁻¹ * R * y⁻¹ * (npow x (m + 3))⁻¹)
    (by rw [show npow x (m + 3) = npow x (m + 2) * x from rfl, hR]
        simp [d1, d2, d3, d4, d5, d6, d7, d8]) ?_
  refine loopE x y R _ (m + 3) 0 ?_
  refine eq0 (a' := x⁻¹ * y * x * (Q * y)⁻¹ * R * y⁻¹)
    (by rw [show m + 3 + 0 = m + 2 + 1 from rfl, npow_succ, hQ]) ?_
  refine conj0 y⁻¹ trivial (a' := y⁻¹ * x⁻¹ * y * x * (Q * y)⁻¹ * R) (by simp) ?_
  -- Phase F
  refine conj1 (x * y⁻¹ * x⁻¹ * y⁻¹ * x) trivial (b' := y⁻¹ * x⁻¹ * y * x * y * x⁻¹) (by simp) ?_
  refine inv1 (b' := x * y⁻¹ * x⁻¹ * y⁻¹ * x * y) (by simp) ?_
  refine mul01 rfl ?_
  refine inv1 (b' := y⁻¹ * x⁻¹ * y * x * y * x⁻¹) (by simp) ?_
  refine conj0 (x⁻¹ * y⁻¹ * x * y) trivial (a' := (Q * y)⁻¹ * (R * x) * y⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8, d1, d2, d3, d4, d5, d6, d7, d8]) ?_
  refine mul01 rfl ?_
  refine inv1 (b' := x * y⁻¹ * x⁻¹ * y⁻¹ * x * y) (by simp) ?_
  refine mul10 rfl ?_
  refine conj1 (y⁻¹ * x⁻¹ * y * x * y * x⁻¹) trivial (b' := (Q * y)⁻¹ * (R * x) * y⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8, d1, d2, d3, d4, d5, d6, d7, d8]) ?_
  refine inv1 (b' := y * (R * x)⁻¹ * (Q * y)) (by simp) ?_
  refine mul01 rfl ?_
  refine conj0 (y * (R * x)⁻¹ * (Q * y)) trivial (a' := y⁻¹ * x⁻¹ * y * x * y * x⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8, d1, d2, d3, d4, d5, d6, d7, d8]) ?_
  refine inv1 (b' := (Q * y)⁻¹ * (R * x) * y⁻¹) (by simp) ?_
  refine inv0 (a' := x * y⁻¹ * x⁻¹ * y⁻¹ * x * y) (by simp) ?_
  refine conj0 (x * y) trivial (a' := x * y * x * y⁻¹ * x⁻¹ * y⁻¹) (by simp) ?_
  refine conj1 (R * x * y⁻¹) trivial (b' := R * x * (Q * y * y)⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8, d1, d2, d3, d4, d5, d6, d7, d8]) ?_
  exact done rfl rfl

section FreeForm
open FG

def msBW (m : Nat) : List Word :=
  [[(0, true)] ++ List.replicate (m + 3) (1, false) ++ [(0, false)] ++ List.replicate (m + 4) (1, true),
   wd "XyxyXYY"]

def akW3 (m : Nat) : List Word :=
  [wd "xyxYXY", List.replicate (m + 3) (0, false) ++ List.replicate (m + 4) (1, true)]

theorem rank2_msB (m : Nat) : ∀ r ∈ msBW m, ∀ a ∈ r, a.1 < 2 := by
  intro r hr a ha
  simp only [msBW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
    rcases ha with ((h | h) | h) | h
    · subst h; decide
    · rw [h.2]; decide
    · subst h; decide
    · rw [h.2]; decide
  · revert a; decide

theorem rank2_ak3 (m : Nat) : ∀ r ∈ akW3 m, ∀ a ∈ r, a.1 < 2 := by
  intro r hr a ha
  simp only [akW3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · revert a; decide
  · simp only [List.mem_append, List.mem_replicate] at ha
    rcases ha with h | h
    · rw [h.2]; decide
    · rw [h.2]; decide

/-- **Theorem (free-group form, k = 2).** For every `n = m + 3 ≥ 3`,
`MS(n, yxyx⁻¹y⁻²) = ⟨x, y | x⁻¹ yⁿ x y⁻⁽ⁿ⁺¹⁾, x⁻¹yxyx⁻¹y⁻²⟩` is AC-equivalent to `AK(n)`
by AC1–AC3 moves with all conjugators in `F₂`. -/
theorem msB_equiv_ak (m : Nat) : ACPath (InRank 2) ((msBW m).map mk) ((akW3 m).map mk) := by
  apply ACEquiv.toRank 2 (rank2_msB m) (rank2_ak3 m)
  have h := msB_equiv_ak_grp (gen 0) (gen 1) m
  have eX : mk [(0, true)] = (gen 0)⁻¹ := rfl
  have eY : mk [(1, true)] = (gen 1)⁻¹ := rfl
  have e1 : (msBW m).map mk = [(gen 0)⁻¹ * npow (gen 1) (m + 3) * gen 0 * (npow (gen 1) (m + 4))⁻¹,
      (gen 0)⁻¹ * gen 1 * gen 0 * gen 1 * (gen 0)⁻¹ * (gen 1)⁻¹ * (gen 1)⁻¹] := by
    simp only [msBW, List.map, mk_append, mk_pow, eX, eY, npow_inv]
    rfl
  have e2 : (akW3 m).map mk = [gen 0 * gen 1 * gen 0 * (gen 1)⁻¹ * (gen 0)⁻¹ * (gen 1)⁻¹,
      npow (gen 0) (m + 3) * (npow (gen 1) (m + 4))⁻¹] := by
    simp only [akW3, List.map, mk_append, mk_pow, eY, npow_inv]
    rfl
  rw [e1, e2]
  exact h

end FreeForm

end AC
