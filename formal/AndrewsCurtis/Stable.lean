import AndrewsCurtis.FreeGroup
/-!
# Stabilisation (AC4) and Nielsen moves — kept strictly separate from AC1–AC3

* `SACPath`: AC1–AC3 (conjugators in `F_n`) **plus** AC4 stabilisation/destabilisation
  `(n, R) ↔ (n+1, R ++ [x_n])`.  This is the *stable* Andrews–Curtis relation.
* `QPath`: AC1–AC3 (conjugators in `F_n`) **plus** elementary Nielsen automorphisms of
  `F_n` applied to all relators simultaneously (`Q**`-equivalence).

Only the inclusions `AC ⊆ sAC` and `AC ⊆ Q**` are proved here; no statement in this
development uses either relation to conclude anything about plain AC-equivalence.
-/

namespace AC
open FG

/-! ## AC4 -/

inductive SACStep : Nat × List FG → Nat × List FG → Prop
  | ac {n : Nat} {rs rs' : List FG} : ACStep (InRank n) rs rs' → SACStep (n, rs) (n, rs')
  | stab {n : Nat} {rs : List FG} : (∀ r ∈ rs, InRank n r) → SACStep (n, rs) (n + 1, rs ++ [gen n])
  | destab {n : Nat} {rs : List FG} :
      (∀ r ∈ rs, InRank n r) → SACStep (n + 1, rs ++ [gen n]) (n, rs)

inductive SACPath : Nat × List FG → Nat × List FG → Prop
  | refl (p : Nat × List FG) : SACPath p p
  | cons {a b c : Nat × List FG} : SACStep a b → SACPath b c → SACPath a c

theorem ACPath.toSAC {n : Nat} {rs rs' : List FG} (h : ACPath (InRank n) rs rs') :
    SACPath (n, rs) (n, rs') := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (.ac s) ih

/-! ## Nielsen moves (Q**) -/

/-- Substitution endomorphism determined by images of generators (as words). -/
def substW (σ : Nat → Word) : Word → Word
  | [] => []
  | a :: w => (if a.2 then winv (σ a.1) else σ a.1) ++ substW σ w

theorem substW_append (σ : Nat → Word) (u v : Word) :
    substW σ (u ++ v) = substW σ u ++ substW σ v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [substW, ih, List.append_assoc]

theorem mk_mul_winv (u : Word) : mk (u ++ winv u) = 𝟙 := by
  have := inv_mul_cancel_word (winv u)
  simp only [winv, List.map_reverse, List.map_map] at this
  have e : (List.map (Letter.inv ∘ Letter.inv) u) = u := by
    have : (Letter.inv ∘ Letter.inv) = id := funext (fun a => Letter.inv_inv a)
    rw [this, List.map_id]
  rw [e, List.reverse_reverse] at this
  exact this

theorem subst_red (σ : Nat → Word) {u v : Word} (h : Red u v) : mk (substW σ u) = mk (substW σ v) := by
  cases h with
  | cancel p q a =>
    simp only [substW_append, substW, Letter.inv_fst, List.append_assoc, mk_append]
    cases ha : a.2 <;> simp [Letter.inv, ha, mk_append, mk_winv]

def subst (σ : Nat → Word) : Hom FG FG where
  toFun := Quot.lift (fun w => mk (substW σ w)) (fun _ _ h => subst_red σ h)
  map_mul a b := by
    induction a using Quot.ind; induction b using Quot.ind
    show mk (substW σ (_ ++ _)) = mk (substW σ _ ++ substW σ _)
    rw [substW_append]

/-- Elementary Nielsen automorphisms of `F_n`: invert `x_i`, or `x_i ↦ x_i x_j^{±1}`,
or `x_i ↦ x_j^{±1} x_i`, with `i ≠ j < n`. -/
inductive ElemNielsen (n : Nat) : (Nat → Word) → Prop
  | invert (i : Nat) (hi : i < n) :
      ElemNielsen n (fun k => if k = i then [(i, true)] else [(k, false)])
  | right (i j : Nat) (e : Bool) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
      ElemNielsen n (fun k => if k = i then [(i, false), (j, e)] else [(k, false)])
  | left (i j : Nat) (e : Bool) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
      ElemNielsen n (fun k => if k = i then [(j, e), (i, false)] else [(k, false)])

inductive QStep (n : Nat) : List FG → List FG → Prop
  | ac {rs rs' : List FG} : ACStep (InRank n) rs rs' → QStep n rs rs'
  | nielsen {rs : List FG} (σ : Nat → Word) : ElemNielsen n σ → QStep n rs (rs.map (subst σ).toFun)

inductive QPath (n : Nat) : List FG → List FG → Prop
  | refl (rs : List FG) : QPath n rs rs
  | cons {a b c : List FG} : QStep n a b → QPath n b c → QPath n a c

theorem ACPath.toQ {n : Nat} {rs rs' : List FG} (h : ACPath (InRank n) rs rs') : QPath n rs rs' := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (.ac s) ih

end AC
