import AndrewsCurtis.Group
/-!
# Andrews–Curtis moves in an arbitrary group

A *relator tuple* is a `List G`.  The elementary moves are

* AC1  `r_i ↦ r_i⁻¹`
* AC2  `r_i ↦ r_i * r_j` or `r_i ↦ r_j * r_i`   (`i ≠ j`)
* AC3  `r_i ↦ g * r_i * g⁻¹`                    (`g` satisfying a predicate `S`)

The predicate `S` restricts the conjugators (for a presentation on `n` generators inside
the free group on ℕ one takes `S = InRank n`; with `S = fun _ => True` we get the usual
unrestricted relation `ACEquiv`).  Stabilisation (AC4) and Nielsen moves are defined
*separately* in `AndrewsCurtis/Stable.lean`; nothing in this file uses them.
-/

namespace AC

variable {G : Type u} [Grp G]

/-- One elementary Andrews–Curtis move (AC1–AC3). -/
inductive ACStep (S : G → Prop) : List G → List G → Prop
  | inv (rs : List G) (i : Nat) (h : i < rs.length) : ACStep S rs (rs.set i (rs[i])⁻¹)
  | mulR (rs : List G) (i j : Nat) (hi : i < rs.length) (hj : j < rs.length) (hij : i ≠ j) :
      ACStep S rs (rs.set i (rs[i] * rs[j]))
  | mulL (rs : List G) (i j : Nat) (hi : i < rs.length) (hj : j < rs.length) (hij : i ≠ j) :
      ACStep S rs (rs.set i (rs[j] * rs[i]))
  | conj (rs : List G) (i : Nat) (h : i < rs.length) (g : G) (hg : S g) :
      ACStep S rs (rs.set i (g * rs[i] * g⁻¹))

/-- Finite sequences of elementary AC moves. -/
inductive ACPath (S : G → Prop) : List G → List G → Prop
  | refl (rs : List G) : ACPath S rs rs
  | cons {a b c : List G} : ACStep S a b → ACPath S b c → ACPath S a c

/-- Unrestricted AC-equivalence (AC1–AC3 only, conjugators arbitrary). -/
abbrev ACEquiv : List G → List G → Prop := ACPath (fun _ => True)

namespace ACPath
variable {S : G → Prop}

theorem trans {a b c : List G} (p : ACPath S a b) (q : ACPath S b c) : ACPath S a c := by
  induction p with
  | refl => exact q
  | cons s _ ih => exact cons s (ih q)

theorem single {a b : List G} (s : ACStep S a b) : ACPath S a b := cons s (refl b)

theorem length_eq {a b : List G} (p : ACPath S a b) : a.length = b.length := by
  induction p with
  | refl => rfl
  | cons s _ ih =>
    rw [← ih]
    cases s <;> simp [List.length_set]

theorem mono {S' : G → Prop} (hS : ∀ g, S g → S' g) {a b : List G} (p : ACPath S a b) :
    ACPath S' a b := by
  induction p with
  | refl => exact refl _
  | cons s _ ih =>
    refine cons ?_ ih
    cases s with
    | inv i h => exact .inv _ i h
    | mulR i j hi hj hij => exact .mulR _ i j hi hj hij
    | mulL i j hi hj hij => exact .mulL _ i j hi hj hij
    | conj i h g hg => exact .conj _ i h g (hS g hg)

end ACPath

theorem List.set_getElem_self' {α : Type _} :
    ∀ (l : List α) (i : Nat) (h : i < l.length), l.set i l[i] = l
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
    show a :: l.set i (l[i]'(Nat.lt_of_succ_lt_succ h)) = a :: l
    rw [List.set_getElem_self' l i (Nat.lt_of_succ_lt_succ h)]

theorem set_restore {α : Type _} (rs : List α) (i j : Nat) (hi : i < rs.length)
    (hj : j < rs.length) (X Y : α) : (((rs.set i X).set j Y).set i rs[i]).set j rs[j] = rs := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_set]
    by_cases hk' : j = k
    · subst hk'; simp
    · by_cases hk : i = k
      · subst hk; simp [hk']
      · simp [hk, hk']

/-- Every elementary move can be undone by a short AC path (so `ACEquiv` is an
equivalence relation), provided the conjugator predicate is closed under inverses. -/
theorem ACStep.reverse {S : G → Prop} (hS : ∀ g, S g → S g⁻¹) {rs b : List G}
    (s : ACStep S rs b) : ACPath S b rs := by
  cases s with
  | inv i h =>
    have h' : i < (rs.set i (rs[i])⁻¹).length := by simpa using h
    have := ACStep.inv (S := S) (rs.set i (rs[i])⁻¹) i h'
    simp only [List.getElem_set_self, Grp.inv_inv, List.set_set, List.set_getElem_self'] at this
    exact ACPath.single this
  | mulR i j hi hj hij =>
    -- invert r_j, multiply, invert r_j back
    let r1 := rs.set i (rs[i] * rs[j])
    have l1 : j < r1.length := by simpa [r1] using hj
    let r2 := r1.set j (r1[j])⁻¹
    have l2i : i < r2.length := by simpa [r2, r1] using hi
    have l2j : j < r2.length := by simpa [r2, r1] using hj
    let r3 := r2.set i (r2[i] * r2[j])
    have l3 : j < r3.length := by simpa [r3, r2, r1] using hj
    have s1 : ACStep S r1 r2 := .inv r1 j l1
    have s2 : ACStep S r2 r3 := .mulR r2 i j l2i l2j hij
    have s3 : ACStep S r3 (r3.set j (r3[j])⁻¹) := .inv r3 j l3
    have e : r3.set j (r3[j])⁻¹ = rs := by
      simp only [r3, r2, r1, List.getElem_set_ne (Ne.symm hij), List.getElem_set_ne hij,
        List.getElem_set_self, Grp.inv_inv, Grp.mul_assoc', Grp.mul_inv_cancel, Grp.mul_one']
      exact set_restore rs i j hi hj _ _
    exact .cons s1 (.cons s2 (e ▸ .single s3))
  | mulL i j hi hj hij =>
    let r1 := rs.set i (rs[j] * rs[i])
    have l1 : j < r1.length := by simpa [r1] using hj
    let r2 := r1.set j (r1[j])⁻¹
    have l2i : i < r2.length := by simpa [r2, r1] using hi
    have l2j : j < r2.length := by simpa [r2, r1] using hj
    let r3 := r2.set i (r2[j] * r2[i])
    have l3 : j < r3.length := by simpa [r3, r2, r1] using hj
    have s1 : ACStep S r1 r2 := .inv r1 j l1
    have s2 : ACStep S r2 r3 := .mulL r2 i j l2i l2j hij
    have s3 : ACStep S r3 (r3.set j (r3[j])⁻¹) := .inv r3 j l3
    have e : r3.set j (r3[j])⁻¹ = rs := by
      simp only [r3, r2, r1, List.getElem_set_ne (Ne.symm hij), List.getElem_set_ne hij,
        List.getElem_set_self, Grp.inv_inv, Grp.inv_mul_cancel_left]
      exact set_restore rs i j hi hj _ _
    exact .cons s1 (.cons s2 (e ▸ .single s3))
  | conj i h g hg =>
    have h' : i < (rs.set i (g * rs[i] * g⁻¹)).length := by simpa using h
    have := ACStep.conj (rs.set i (g * rs[i] * g⁻¹)) i h' g⁻¹ (hS g hg)
    simp only [List.getElem_set_self, Grp.inv_inv, List.set_set, Grp.mul_assoc',
      Grp.inv_mul_cancel_left, Grp.mul_inv_cancel, Grp.inv_mul_cancel', Grp.mul_one', List.set_getElem_self'] at this ⊢
    exact ACPath.single this

theorem ACPath.symm {S : G → Prop} (hS : ∀ g, S g → S g⁻¹) {a b : List G}
    (p : ACPath S a b) : ACPath S b a := by
  induction p with
  | refl => exact .refl _
  | cons s _ ih => exact ih.trans (s.reverse hS)

theorem ACEquiv.symm {a b : List G} (p : ACEquiv a b) : ACEquiv b a :=
  ACPath.symm (fun _ _ => trivial) p

theorem ACStep.map {H : Type _} [Grp H] (f : Hom G H) {S : G → Prop} {S' : H → Prop}
    (hS : ∀ g, S g → S' (f.toFun g)) {a b : List G} (s : ACStep S a b) :
    ACStep S' (a.map f.toFun) (b.map f.toFun) := by
  cases s with
  | inv i h =>
    have := ACStep.inv (S := S') (a.map f.toFun) i (by simpa using h)
    simpa [List.map_set, Hom.map_inv] using this
  | mulR i j hi hj hij =>
    have := ACStep.mulR (S := S') (a.map f.toFun) i j (by simpa using hi) (by simpa using hj) hij
    simpa [List.map_set, f.map_mul] using this
  | mulL i j hi hj hij =>
    have := ACStep.mulL (S := S') (a.map f.toFun) i j (by simpa using hi) (by simpa using hj) hij
    simpa [List.map_set, f.map_mul] using this
  | conj i h g hg =>
    have := ACStep.conj (a.map f.toFun) i (by simpa using h) (f.toFun g) (hS g hg)
    simpa [List.map_set, f.map_mul, Hom.map_inv] using this

/-- Group homomorphisms transport AC paths (used for retractions F_ℕ → F_n). -/
theorem ACPath.map {H : Type _} [Grp H] (f : Hom G H) {S : G → Prop} {S' : H → Prop}
    (hS : ∀ g, S g → S' (f.toFun g)) {a b : List G} (p : ACPath S a b) :
    ACPath S' (a.map f.toFun) (b.map f.toFun) := by
  induction p with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (s.map f hS) ih

/-! ## Convenience lemmas for pairs (rank 2), stated "backwards" for proof scripts. -/
namespace Pair
variable {S : G → Prop} {a b a' b' : G} {t : List G}

theorem inv0 (e : a⁻¹ = a') (h : ACPath S [a', b] t) : ACPath S [a, b] t :=
  .cons (e ▸ ACStep.inv [a, b] 0 (by simp)) h
theorem inv1 (e : b⁻¹ = b') (h : ACPath S [a, b'] t) : ACPath S [a, b] t :=
  .cons (e ▸ ACStep.inv [a, b] 1 (by simp)) h
/-- AC2: `r₀ ← r₀ r₁` -/
theorem mul01 (e : a * b = a') (h : ACPath S [a', b] t) : ACPath S [a, b] t :=
  .cons (e ▸ ACStep.mulR [a, b] 0 1 (by simp) (by simp) (by simp)) h
/-- AC2: `r₁ ← r₁ r₀` -/
theorem mul10 (e : b * a = b') (h : ACPath S [a, b'] t) : ACPath S [a, b] t :=
  .cons (e ▸ ACStep.mulR [a, b] 1 0 (by simp) (by simp) (by simp)) h
/-- AC3 on `r₀` -/
theorem conj0 (g : G) (hg : S g) (e : g * a * g⁻¹ = a') (h : ACPath S [a', b] t) :
    ACPath S [a, b] t :=
  .cons (e ▸ ACStep.conj [a, b] 0 (by simp) g hg) h
/-- AC3 on `r₁` -/
theorem conj1 (g : G) (hg : S g) (e : g * b * g⁻¹ = b') (h : ACPath S [a, b'] t) :
    ACPath S [a, b] t :=
  .cons (e ▸ ACStep.conj [a, b] 1 (by simp) g hg) h
theorem done (e0 : a = a') (e1 : b = b') : ACPath S [a, b] [a', b'] := e0 ▸ e1 ▸ .refl _

end Pair

end AC
