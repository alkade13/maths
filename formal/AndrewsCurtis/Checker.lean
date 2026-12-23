import AndrewsCurtis.FreeGroup
import AndrewsCurtis.Family
/-!
# A verified certificate checker, and the free-group form of the family theorem

`check n init moves target` replays elementary AC1/AC2/AC3 moves on words (freely
reducing after each move, conjugators restricted to the first `n` generators) and compares
with `target`.  `check_sound` proves that a successful check yields a genuine AC path in
the free group with conjugators in `F_n`.  Certificates are then checked by the Lean
kernel with `by decide` (no `native_decide`, no extra axioms).
-/

namespace AC
open FG

inductive Move
  | ac1 (i : Nat)
  /-- `right = true`: `r_i ← r_i r_j`; `false`: `r_i ← r_j r_i` -/
  | ac2 (i j : Nat) (right : Bool)
  | ac3 (i : Nat) (g : String)

def rankOK (n : Nat) (w : Word) : Bool := w.all (fun a => decide (a.1 < n))

def stepW (n : Nat) (rs : List Word) : Move → Option (List Word)
  | .ac1 i => if h : i < rs.length then some (rs.set i (reduce (winv rs[i]))) else none
  | .ac2 i j right =>
    if h : i < rs.length ∧ j < rs.length ∧ i ≠ j then
      some (rs.set i (reduce (if right then rs[i] ++ rs[j] else rs[j] ++ rs[i])))
    else none
  | .ac3 i g =>
    if h : i < rs.length ∧ rankOK n (wd g) = true then
      some (rs.set i (reduce (wd g ++ rs[i] ++ winv (wd g))))
    else none

def runW (n : Nat) : List Word → List Move → Option (List Word)
  | rs, [] => some rs
  | rs, m :: ms => match stepW n rs m with
    | some rs' => runW n rs' ms
    | none => none

def check (n : Nat) (init : List String) (moves : List Move) (target : List String) : Bool :=
  runW n (init.map (fun s => reduce (wd s))) moves == some (target.map (fun s => reduce (wd s)))

theorem rankOK_inRank {n : Nat} {w : Word} (h : rankOK n w = true) : InRank n (mk w) :=
  ⟨w, fun a ha => by simpa using List.all_eq_true.mp h a ha, rfl⟩

theorem stepW_sound (n : Nat) (rs rs' : List Word) (m : Move) (h : stepW n rs m = some rs') :
    ACStep (InRank n) (rs.map mk) (rs'.map mk) := by
  cases m with
  | ac1 i =>
    simp only [stepW] at h
    split at h
    · rename_i hi
      cases h
      have := ACStep.inv (S := InRank n) (rs.map mk) i (by simpa using hi)
      simpa [List.map_set, mk_reduce, mk_winv] using this
    · cases h
  | ac2 i j right =>
    simp only [stepW] at h
    split at h
    · rename_i hc
      cases h
      cases right
      · have := ACStep.mulL (S := InRank n) (rs.map mk) i j (by simpa using hc.1)
          (by simpa using hc.2.1) hc.2.2
        simpa [List.map_set, mk_reduce, mk_append] using this
      · have := ACStep.mulR (S := InRank n) (rs.map mk) i j (by simpa using hc.1)
          (by simpa using hc.2.1) hc.2.2
        simpa [List.map_set, mk_reduce, mk_append] using this
    · cases h
  | ac3 i g =>
    simp only [stepW] at h
    split at h
    · rename_i hc
      cases h
      have := ACStep.conj (rs.map mk) i (by simpa using hc.1) (mk (wd g)) (rankOK_inRank hc.2)
      simpa [List.map_set, mk_reduce, mk_append, mk_winv] using this
    · cases h

theorem runW_sound (n : Nat) : ∀ (rs : List Word) (ms : List Move) (rs' : List Word),
    runW n rs ms = some rs' → ACPath (InRank n) (rs.map mk) (rs'.map mk)
  | rs, [], rs', h => by cases h; exact .refl _
  | rs, m :: ms, rs', h => by
    simp only [runW] at h
    split at h
    · rename_i r hr
      exact .cons (stepW_sound n rs r m hr) (runW_sound n r ms rs' h)
    · cases h

/-- **Soundness of the certificate checker.** -/
theorem check_sound (n : Nat) (init : List String) (moves : List Move) (target : List String)
    (h : check n init moves target = true) :
    ACPath (InRank n) (pres init) (pres target) := by
  simp only [check, beq_iff_eq] at h
  have := runW_sound n _ moves _ h
  simpa [pres, List.map_map, Function.comp_def, mk_reduce] using this

/-! ## The family theorem in the free group of rank 2 -/

/-- `y^k` as a word -/
theorem mk_pow (a : Letter) : ∀ k : Nat, mk (List.replicate k a) = npow (mk [a]) k
  | 0 => rfl
  | k + 1 => by
    show mk [a] * mk (List.replicate k a) = _
    rw [mk_pow a k, npow_succ']

def msW (m : Nat) : List Word :=
  [[(0, true)] ++ List.replicate (m + 2) (1, false) ++ [(0, false)] ++ List.replicate (m + 3) (1, true),
   wd "XYxxY"]

def akW (m : Nat) : List Word :=
  [wd "xyxYXY", List.replicate (m + 2) (0, false) ++ List.replicate (m + 3) (1, true)]

theorem rank2_ms (m : Nat) : ∀ r ∈ msW m, ∀ a ∈ r, a.1 < 2 := by
  intro r hr a ha
  simp only [msW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
    rcases ha with ((h | h) | h) | h
    · subst h; decide
    · rw [h.2]; decide
    · subst h; decide
    · rw [h.2]; decide
  · revert a; decide

theorem rank2_ak (m : Nat) : ∀ r ∈ akW m, ∀ a ∈ r, a.1 < 2 := by
  intro r hr a ha
  simp only [akW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · revert a; decide
  · simp only [List.mem_append, List.mem_replicate] at ha
    rcases ha with h | h
    · rw [h.2]; decide
    · rw [h.2]; decide

/-- **Theorem (free-group form).** For every `n = m + 2 ≥ 2` the Miller–Schupp presentation
`MS(n, y⁻¹x²y⁻¹) = ⟨x, y | x⁻¹ yⁿ x y⁻⁽ⁿ⁺¹⁾, x⁻¹ y⁻¹ x² y⁻¹⟩` is AC-equivalent to the
Akbulut–Kirby presentation `AK(n) = ⟨x, y | xyxy⁻¹x⁻¹y⁻¹, xⁿ y⁻⁽ⁿ⁺¹⁾⟩`, by AC1–AC3 moves
with all conjugators in `F₂ = ⟨x, y⟩`. -/
theorem ms_equiv_ak (m : Nat) : ACPath (InRank 2) ((msW m).map mk) ((akW m).map mk) := by
  apply ACEquiv.toRank 2 (rank2_ms m) (rank2_ak m)
  have h := ms_equiv_ak_grp (gen 0) (gen 1) m
  have eX : mk [(0, true)] = (gen 0)⁻¹ := rfl
  have eY : mk [(1, true)] = (gen 1)⁻¹ := rfl
  have e1 : (msW m).map mk = [(gen 0)⁻¹ * npow (gen 1) (m + 2) * gen 0 * (npow (gen 1) (m + 3))⁻¹,
      (gen 0)⁻¹ * (gen 1)⁻¹ * gen 0 * gen 0 * (gen 1)⁻¹] := by
    simp only [msW, List.map, mk_append, mk_pow, eX, eY, npow_inv]
    rfl
  have e2 : (akW m).map mk = [gen 0 * gen 1 * gen 0 * (gen 1)⁻¹ * (gen 0)⁻¹ * (gen 1)⁻¹,
      npow (gen 0) (m + 2) * (npow (gen 1) (m + 3))⁻¹] := by
    simp only [akW, List.map, mk_append, mk_pow, eY, npow_inv]
    rfl
  rw [e1, e2]
  exact h

end AC
