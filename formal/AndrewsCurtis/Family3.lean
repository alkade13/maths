import AndrewsCurtis.Family2
/-!
# A family found by the Miller–Schupp sweep: `MS(n, x⁻¹yxy⁻ⁿ) ~_AC AK(n)`, `n ≥ 4`

`MS(n, x⁻¹yxy⁻ⁿ) = ⟨x, y | x⁻¹yⁿxy⁻⁽ⁿ⁺¹⁾, x⁻²yxy⁻ⁿ⟩`.  The engine paths for n = 3, 4, 5 pass
through `MS(n, w₂)` (the k = 2 member of Shehper et al.'s family) after `3n − 3` canonical
steps.  This file formalises the uniform prefix template of `code/ac_search/family_F3.py`
(`16n − 22` elementary moves, a loop of `n − 3` identical blocks plus head and tail) and composes
it with `msB_equiv_ak_grp`.  (n = 3 is covered by a kernel-checked certificate.)
-/

namespace AC
open Pair

variable {G : Type u} [Grp G]

theorem eq1 {S : G → Prop} {a b b' : G} {t : List G} (e : b = b') (h : ACPath S [a, b'] t) :
    ACPath S [a, b] t := e ▸ h

/-- `r₀` at the loop boundary: `y⁻¹ x y^{n+1} x⁻¹ y^{-(n-1)}` with `n = M + 3`. -/
def A0N (x y : G) (M : Nat) : G := y⁻¹ * x * npow y (M + 4) * x⁻¹ * (npow y (M + 2))⁻¹
/-- `r₁` at the start of block `j`: `x y⁻¹ x⁻¹ y^{n-1} x y^{-j}`. -/
def SN (x y : G) (M j : Nat) : G := x * y⁻¹ * x⁻¹ * npow y (M + 2) * x * (npow y j)⁻¹

theorem npow_comm_pow (y : G) (a b : Nat) : npow y a * npow y b = npow y b * npow y a := by
  rw [← npow_add, ← npow_add, Nat.add_comm]

/-- One block of the prefix loop (block `j = i + 1`, with `n − j = d + 3`). -/
theorem iterF (x y : G) (d i : Nat) (t : List G)
    (h : ACEquiv [A0N x y (d + i + 1), SN x y (d + i + 1) (i + 2)] t) :
    ACEquiv [A0N x y (d + i + 1), SN x y (d + i + 1) (i + 1)] t := by
  unfold A0N SN at *
  have e2 : npow y (d + i + 1 + 2) = npow y d * y * y * y * npow y i := by
    rw [show d + i + 1 + 2 = (d + 3) + i by omega, npow_add]; rfl
  have e4 : npow y (d + i + 1 + 4) = npow y d * y * y * y * y * y * npow y i := by
    rw [show d + i + 1 + 4 = (d + 5) + i by omega, npow_add]; rfl
  rw [e2, e4] at h
  rw [e2, e4]
  rw [show npow y (i + 1) = npow y i * y from rfl]
  rw [show npow y (i + 2) = npow y i * y * y from rfl] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := comm_lemmas y (npow y d) (npow_comm y d)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := comm_lemmas y (npow y i) (npow_comm y i)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
    comm_lemmas (npow y i) (npow y d) (npow_comm_pow y i d)
  generalize npow y d = p at *
  generalize npow y i = u at *
  -- a: conj r₁ by x⁻¹
  refine conj1 x⁻¹ trivial (b' := y⁻¹ * x⁻¹ * (p * y * y * y * u) * x * (u * y)⁻¹ * x)
    (by simp) ?_
  -- b: conj r₀ by y⁻¹x⁻¹y
  refine conj0 (y⁻¹ * x⁻¹ * y) trivial
    (a' := (p * y * y * y * y * u) * x⁻¹ * (p * y * y * y * y * u)⁻¹ * x * y)
    (by simp [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8,
              c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- c, d
  refine mul10 rfl ?_
  refine conj1 (x⁻¹ * (p * y * y * y * u)⁻¹ * x * y) trivial
    (b' := (u * y)⁻¹ * x * (p * y * y * y * y * u) * x⁻¹ * y⁻¹ * x)
    (by simp [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8,
              c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- e
  refine conj0 ((p * y * y * y) * x * (p * y * y * y * y * u)⁻¹) trivial
    (a' := (u * y)⁻¹ * x * (p * y * y * y * y * y * u) * x⁻¹ * (p * y * y * y)⁻¹)
    (by simp [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8,
              c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- f: r₁ ← r₁ r₀⁻¹
  refine inv0 rfl ?_
  refine mul10 rfl ?_
  refine inv0 (a' := (u * y)⁻¹ * x * (p * y * y * y * y * y * u) * x⁻¹ * (p * y * y * y)⁻¹)
    (by simp) ?_
  -- g, h
  refine conj1 ((p * y * y * y * y * u)⁻¹ * x⁻¹ * (u * y)) trivial
    (b' := x⁻¹ * y⁻¹ * x * (p * y * y * y) * x * y⁻¹)
    (by simp [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8,
              c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine conj1 x trivial (b' := y⁻¹ * x * (p * y * y * y) * x * y⁻¹ * x⁻¹) (by simp) ?_
  -- i: back to A0
  refine conj0 u trivial
    (a' := y⁻¹ * x * (p * y * y * y * y * y * u) * x⁻¹ * (p * y * y * y * u)⁻¹)
    (by simp [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8,
              c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- j: r₁ ← r₁ r₀⁻¹
  refine inv0 rfl ?_
  refine mul10 rfl ?_
  refine inv0 (a' := y⁻¹ * x * (p * y * y * y * y * y * u) * x⁻¹ * (p * y * y * y * u)⁻¹)
    (by simp) ?_
  -- k
  refine conj1 ((p * y * y * y)⁻¹ * x⁻¹ * y) trivial
    (b' := x * y⁻¹ * x⁻¹ * (p * y * y * y * u) * x * (u * y * y)⁻¹)
    (by simp [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8,
              c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  exact h

/-- `d + 1` blocks: from block `i + 1` to block `d + i + 2 = n − 2`. -/
theorem loopF (x y : G) (t : List G) : ∀ d i : Nat,
    ACEquiv [A0N x y (d + i + 1), SN x y (d + i + 1) (d + i + 2)] t →
    ACEquiv [A0N x y (d + i + 1), SN x y (d + i + 1) (i + 1)] t
  | 0, i, h => iterF x y 0 i t (by simpa using h)
  | d + 1, i, h => by
    refine iterF x y (d + 1) i t ?_
    have := loopF x y t d (i + 1)
      (by rw [show d + (i + 1) + 1 = d + 1 + i + 1 by omega,
              show d + (i + 1) + 2 = d + 1 + i + 2 by omega]; exact h)
    rw [show d + (i + 1) + 1 = d + 1 + i + 1 by omega] at this
    exact this

/-- **Theorem (found by the sweep).** For `n = d + 4`,
`MS(n, x⁻¹yxy⁻ⁿ) = ⟨x,y | x⁻¹yⁿxy⁻⁽ⁿ⁺¹⁾, x⁻²yxy⁻ⁿ⟩` is AC-equivalent to `AK(n)`, in any group. -/
theorem msF3_equiv_ak_grp (x y : G) (d : Nat) :
    ACEquiv [x⁻¹ * npow y (d + 4) * x * (npow y (d + 5))⁻¹, x⁻¹ * x⁻¹ * y * x * (npow y (d + 4))⁻¹]
            [x * y * x * y⁻¹ * x⁻¹ * y⁻¹, npow x (d + 4) * (npow y (d + 5))⁻¹] := by
  -- head (13 moves) to (A0, S₁); Q = y^{n-1}
  refine eq0 (a' := x⁻¹ * (npow y (d + 3) * y) * x * (npow y (d + 3) * y * y)⁻¹) rfl ?_
  refine eq1 (b' := x⁻¹ * x⁻¹ * y * x * (npow y (d + 3) * y)⁻¹) rfl ?_
  have hc := npow_comm y (d + 3)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := comm_lemmas y (npow y (d + 3)) hc
  refine inv1 (b' := npow y (d + 3) * y * x⁻¹ * y⁻¹ * x * x) (by simp) ?_
  refine mul01 rfl ?_
  refine inv1 (b' := x⁻¹ * x⁻¹ * y * x * (npow y (d + 3) * y)⁻¹) (by simp) ?_
  refine conj0 x trivial (a' := npow y (d + 3) * y * x * y⁻¹ * x⁻¹ * y⁻¹ * x)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine mul10 rfl ?_
  refine conj1 x trivial (b' := x⁻¹ * y * x * x * y⁻¹ * x⁻¹ * y⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine mul10 rfl ?_
  refine conj1 (x⁻¹ * y⁻¹ * x) trivial (b' := x * y⁻¹ * x⁻¹ * npow y (d + 3) * x * y⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine conj0 (npow y (d + 3) * y)⁻¹ trivial
    (a' := x * y⁻¹ * x⁻¹ * y⁻¹ * x * (npow y (d + 3) * y))
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  refine inv1 rfl ?_
  refine mul01 rfl ?_
  refine inv1 (b' := x * y⁻¹ * x⁻¹ * npow y (d + 3) * x * y⁻¹) (by simp) ?_
  refine conj0 (x * y * x⁻¹) trivial
    (a' := y⁻¹ * x * (npow y (d + 3) * y * y) * x⁻¹ * (npow y (d + 3))⁻¹)
    (by simp [c1, c2, c3, c4, c5, c6, c7, c8]) ?_
  -- loop: n − 3 = d + 1 blocks
  refine eq0 (a' := A0N x y (d + 0 + 1)) rfl ?_
  refine eq1 (b' := SN x y (d + 0 + 1) (0 + 1)) (by simp [SN, npow]) ?_
  refine loopF x y _ d 0 ?_
  -- partial block j = n − 2 and tail, with q = y^{n-2}
  refine eq0 (a' := y⁻¹ * x * (npow y (d + 2) * y * y * y) * x⁻¹ * (npow y (d + 2) * y)⁻¹) rfl ?_
  refine eq1 (b' := x * y⁻¹ * x⁻¹ * (npow y (d + 2) * y) * x * (npow y (d + 2))⁻¹) rfl ?_
  rw [show npow y (d + 5) = npow y (d + 2) * y * y * y from rfl]
  have hB := msB_equiv_ak_grp x y (d + 1)
  rw [show npow y (d + 1 + 3) = npow y (d + 2) * y * y from rfl,
      show npow y (d + 1 + 4) = npow y (d + 2) * y * y * y from rfl,
      show npow x (d + 1 + 3) = npow x (d + 4) from rfl] at hB
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := comm_lemmas y (npow y (d + 2)) (npow_comm y _)
  generalize npow y (d + 2) = q at *
  refine conj1 x⁻¹ trivial (b' := y⁻¹ * x⁻¹ * (q * y) * x * q⁻¹ * x) (by simp) ?_
  refine conj0 (y⁻¹ * x⁻¹ * y) trivial (a' := (q * y * y) * x⁻¹ * (q * y * y)⁻¹ * x * y)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8]) ?_
  refine mul10 rfl ?_
  refine conj1 (x⁻¹ * (q * y)⁻¹ * x * y) trivial (b' := q⁻¹ * x * (q * y * y) * x⁻¹ * y⁻¹ * x)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8]) ?_
  refine conj0 (y * y * x * (q * y * y)⁻¹) trivial
    (a' := q⁻¹ * x * (q * y * y * y) * x⁻¹ * (y * y)⁻¹)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8]) ?_
  refine inv0 rfl ?_
  refine mul10 rfl ?_
  refine inv0 (a' := q⁻¹ * x * (q * y * y * y) * x⁻¹ * (y * y)⁻¹) (by simp) ?_
  refine conj1 ((q * y * y)⁻¹ * x⁻¹ * q) trivial (b' := x⁻¹ * y⁻¹ * x * y * y * x * y⁻¹)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8]) ?_
  refine inv0 (a' := y * y * x * (q * y * y * y)⁻¹ * x⁻¹ * q) (by simp) ?_
  refine conj0 (x⁻¹ * q) trivial (a' := x⁻¹ * (q * y * y) * x * (q * y * y * y)⁻¹)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8]) ?_
  refine inv1 (b' := y * x⁻¹ * y⁻¹ * y⁻¹ * x⁻¹ * y * x) (by simp) ?_
  refine conj1 (x⁻¹ * y * x) trivial (b' := x⁻¹ * y * x * y * x⁻¹ * y⁻¹ * y⁻¹) (by simp) ?_
  -- now exactly MS(n, w₂) with n = (d + 1) + 3
  exact hB

section FreeForm
open FG

def msF3W (d : Nat) : List Word :=
  [[(0, true)] ++ List.replicate (d + 4) (1, false) ++ [(0, false)] ++ List.replicate (d + 5) (1, true),
   wd "XXyx" ++ List.replicate (d + 4) (1, true)]

def akW4 (d : Nat) : List Word :=
  [wd "xyxYXY", List.replicate (d + 4) (0, false) ++ List.replicate (d + 5) (1, true)]

theorem rank2_msF3 (d : Nat) : ∀ r ∈ msF3W d, ∀ a ∈ r, a.1 < 2 := by
  intro r hr a ha
  simp only [msF3W, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
    rcases ha with ((h | h) | h) | h
    · subst h; decide
    · rw [h.2]; decide
    · subst h; decide
    · rw [h.2]; decide
  · simp only [List.mem_append, List.mem_replicate] at ha
    rcases ha with h | h
    · revert a h; decide
    · rw [h.2]; decide

theorem rank2_ak4 (d : Nat) : ∀ r ∈ akW4 d, ∀ a ∈ r, a.1 < 2 := by
  intro r hr a ha
  simp only [akW4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · revert a; decide
  · simp only [List.mem_append, List.mem_replicate] at ha
    rcases ha with h | h
    · rw [h.2]; decide
    · rw [h.2]; decide

/-- **Theorem (free-group form).** For every `n = d + 4 ≥ 4`,
`MS(n, x⁻¹yxy⁻ⁿ) = ⟨x, y | x⁻¹yⁿxy⁻⁽ⁿ⁺¹⁾, x⁻²yxy⁻ⁿ⟩` is AC-equivalent to `AK(n)` by AC1–AC3
moves with all conjugators in `F₂`. -/
theorem msF3_equiv_ak (d : Nat) : ACPath (InRank 2) ((msF3W d).map mk) ((akW4 d).map mk) := by
  apply ACEquiv.toRank 2 (rank2_msF3 d) (rank2_ak4 d)
  have h := msF3_equiv_ak_grp (gen 0) (gen 1) d
  have eX : mk [(0, true)] = (gen 0)⁻¹ := rfl
  have eY : mk [(1, true)] = (gen 1)⁻¹ := rfl
  have e1 : (msF3W d).map mk = [(gen 0)⁻¹ * npow (gen 1) (d + 4) * gen 0 * (npow (gen 1) (d + 5))⁻¹,
      (gen 0)⁻¹ * (gen 0)⁻¹ * gen 1 * gen 0 * (npow (gen 1) (d + 4))⁻¹] := by
    simp only [msF3W, List.map, mk_append, mk_pow, eX, eY, npow_inv]
    rfl
  have e2 : (akW4 d).map mk = [gen 0 * gen 1 * gen 0 * (gen 1)⁻¹ * (gen 0)⁻¹ * (gen 1)⁻¹,
      npow (gen 0) (d + 4) * (npow (gen 1) (d + 5))⁻¹] := by
    simp only [akW4, List.map, mk_append, mk_pow, eY, npow_inv]
    rfl
  rw [e1, e2]
  exact h

end FreeForm

end AC
