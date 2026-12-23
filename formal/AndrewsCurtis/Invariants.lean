import AndrewsCurtis.Checker
/-!
# A genuine AC-invariant and its collapse (Track A, invariant I1)

For a rank-2 relator pair `(r₀, r₁)` let `E` be its exponent-sum matrix.  We prove that
`|det E|` is invariant under every AC1–AC3 move (`detAbs_step`, `detAbs_path`).  It is also
invariant under Tietze moves (it is `|H₁|` when finite), and it equals `1` on every
presentation of a perfect group — in particular it takes the same value on `AK(n)` and on
the trivial presentation (`detAbs_AK3`, `detAbs_trivial`).  It therefore cannot separate
anything relevant to the AC conjecture: this file records a *verified negative result*.
-/

namespace AC
open FG

/-- contribution of one letter to the exponent sum of generator `k` -/
def lv (k : Nat) (a : Letter) : Int := if a.1 = k then (if a.2 then -1 else 1) else 0

theorem lv_inv (k : Nat) (a : Letter) : lv k a.inv = - lv k a := by
  obtain ⟨g, b⟩ := a
  cases b <;> simp only [lv, Letter.inv, Bool.not_false, Bool.not_true] <;> split <;> simp

/-- exponent sum of generator `k` in a word -/
def esumW (k : Nat) : Word → Int
  | [] => 0
  | a :: w => lv k a + esumW k w

theorem esumW_append (k : Nat) (u v : Word) : esumW k (u ++ v) = esumW k u + esumW k v := by
  induction u with
  | nil => simp [esumW]
  | cons a u ih =>
    show lv k a + esumW k (u ++ v) = (lv k a + esumW k u) + esumW k v
    rw [ih]; omega

theorem esumW_red (k : Nat) {u v : Word} (h : Red u v) : esumW k u = esumW k v := by
  cases h with
  | cancel p q a =>
    rw [esumW_append, esumW_append]
    show esumW k p + (lv k a + (lv k a.inv + esumW k q)) = _
    rw [lv_inv]; omega

def esum (k : Nat) (g : FG) : Int := Quot.lift (esumW k) (fun _ _ h => esumW_red k h) g

theorem esum_mul (k : Nat) (a b : FG) : esum k (a * b) = esum k a + esum k b := by
  induction a using Quot.ind; induction b using Quot.ind; exact esumW_append k _ _

theorem esumW_winv (k : Nat) (u : Word) : esumW k (winv u) = - esumW k u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [winv_cons, esumW_append, ih]
    show -esumW k u + (lv k a.inv + 0) = -(lv k a + esumW k u)
    rw [lv_inv]; omega

theorem esum_inv (k : Nat) (a : FG) : esum k a⁻¹ = - esum k a := by
  induction a using Quot.ind; exact esumW_winv k _

theorem esum_conj (k : Nat) (g a : FG) : esum k (g * a * g⁻¹) = esum k a := by
  rw [esum_mul, esum_mul, esum_inv]; omega

/-- `|det|` of the exponent-sum matrix of a pair (0 for lists of other lengths). -/
def detAbs : List FG → Nat
  | [a, b] => (esum 0 a * esum 1 b - esum 1 a * esum 0 b).natAbs
  | _ => 0

theorem detAbs_ne (l : List FG) (h : l.length ≠ 2) : detAbs l = 0 := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], h => exact absurd rfl h
  | _ :: _ :: _ :: _, _ => rfl

theorem lt2 {i : Nat} (h : i < 2) : i = 0 ∨ i = 1 := by omega

theorem detAbs_step {S : FG → Prop} {rs rs' : List FG} (s : ACStep S rs rs') :
    detAbs rs' = detAbs rs := by
  have hlen : rs'.length = rs.length := by cases s <;> simp
  by_cases hl : rs.length = 2
  · obtain ⟨a, b, rfl⟩ : ∃ a b, rs = [a, b] := by
      match rs, hl with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    cases s with
    | inv i h =>
      rcases lt2 h with rfl | rfl
      · show (esum 0 a⁻¹ * esum 1 b - esum 1 a⁻¹ * esum 0 b).natAbs = _
        rw [esum_inv, esum_inv, Int.neg_mul, Int.neg_mul,
          show -(esum 0 a * esum 1 b) - -(esum 1 a * esum 0 b)
            = -(esum 0 a * esum 1 b - esum 1 a * esum 0 b) by omega, Int.natAbs_neg]; rfl
      · show (esum 0 a * esum 1 b⁻¹ - esum 1 a * esum 0 b⁻¹).natAbs = _
        rw [esum_inv, esum_inv, Int.mul_neg, Int.mul_neg,
          show -(esum 0 a * esum 1 b) - -(esum 1 a * esum 0 b)
            = -(esum 0 a * esum 1 b - esum 1 a * esum 0 b) by omega, Int.natAbs_neg]; rfl
    | mulR i j hi hj hij =>
      rcases lt2 hi with rfl | rfl <;> rcases lt2 hj with rfl | rfl
      · exact absurd rfl hij
      · show (esum 0 (a * b) * esum 1 b - esum 1 (a * b) * esum 0 b).natAbs = _
        rw [esum_mul, esum_mul, Int.add_mul, Int.add_mul, Int.mul_comm (esum 0 b) (esum 1 b),
          show esum 0 a * esum 1 b + esum 1 b * esum 0 b - (esum 1 a * esum 0 b + esum 1 b * esum 0 b)
            = esum 0 a * esum 1 b - esum 1 a * esum 0 b by omega]; rfl
      · show (esum 0 a * esum 1 (b * a) - esum 1 a * esum 0 (b * a)).natAbs = _
        rw [esum_mul, esum_mul, Int.mul_add, Int.mul_add, Int.mul_comm (esum 1 a) (esum 0 a),
          show esum 0 a * esum 1 b + esum 0 a * esum 1 a - (esum 1 a * esum 0 b + esum 0 a * esum 1 a)
            = esum 0 a * esum 1 b - esum 1 a * esum 0 b by omega]; rfl
      · exact absurd rfl hij
    | mulL i j hi hj hij =>
      rcases lt2 hi with rfl | rfl <;> rcases lt2 hj with rfl | rfl
      · exact absurd rfl hij
      · show (esum 0 (b * a) * esum 1 b - esum 1 (b * a) * esum 0 b).natAbs = _
        rw [esum_mul, esum_mul, Int.add_mul, Int.add_mul, Int.mul_comm (esum 0 b) (esum 1 b),
          show esum 1 b * esum 0 b + esum 0 a * esum 1 b - (esum 1 b * esum 0 b + esum 1 a * esum 0 b)
            = esum 0 a * esum 1 b - esum 1 a * esum 0 b by omega]; rfl
      · show (esum 0 a * esum 1 (a * b) - esum 1 a * esum 0 (a * b)).natAbs = _
        rw [esum_mul, esum_mul, Int.mul_add, Int.mul_add, Int.mul_comm (esum 1 a) (esum 0 a),
          show esum 0 a * esum 1 a + esum 0 a * esum 1 b - (esum 0 a * esum 1 a + esum 1 a * esum 0 b)
            = esum 0 a * esum 1 b - esum 1 a * esum 0 b by omega]; rfl
      · exact absurd rfl hij
    | conj i h g _ =>
      rcases lt2 h with rfl | rfl
      · show (esum 0 (g * a * g⁻¹) * esum 1 b - esum 1 (g * a * g⁻¹) * esum 0 b).natAbs = _
        rw [esum_conj, esum_conj]; rfl
      · show (esum 0 a * esum 1 (g * b * g⁻¹) - esum 1 a * esum 0 (g * b * g⁻¹)).natAbs = _
        rw [esum_conj, esum_conj]; rfl
  · rw [detAbs_ne _ hl, detAbs_ne _ (hlen ▸ hl)]

/-- **I1 is an AC-invariant.** -/
theorem detAbs_path {S : FG → Prop} {rs rs' : List FG} (p : ACPath S rs rs') :
    detAbs rs' = detAbs rs := by
  induction p with
  | refl => rfl
  | cons s _ ih => rw [ih, detAbs_step s]

/-- **…and it collapses:** the same value on AK(3) and on the trivial presentation. -/
theorem detAbs_trivial : detAbs (pres ["x", "y"]) = 1 := by decide
theorem detAbs_AK3 : detAbs (pres ["xyxYXY", "xxxYYYY"]) = 1 := by decide

end AC
