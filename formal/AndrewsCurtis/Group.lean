/-!
# Minimal self-contained group theory

No Mathlib: we define a group class and the complete (Knuth–Bendix) rewriting system
for groups as `simp` lemmas, so that `simp only [grp]`-style normalisation decides word
identities between products of atoms.
-/

namespace AC

class Grp (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one

variable {G : Type u} [Grp G]

instance : Mul G := ⟨Grp.mul⟩

/-- group identity (notation `𝟙`) -/
def one : G := Grp.one
notation "𝟙" => one

/-- group inverse (notation `a⁻¹`) -/
def inv (a : G) : G := Grp.inv a
postfix:max "⁻¹" => inv

namespace Grp

@[simp] theorem mul_assoc' (a b c : G) : a * b * c = a * (b * c) := Grp.mul_assoc a b c
@[simp] theorem one_mul' (a : G) : 𝟙 * a = a := Grp.one_mul a
@[simp] theorem mul_one' (a : G) : a * 𝟙 = a := Grp.mul_one a
@[simp] theorem inv_mul_cancel' (a : G) : a⁻¹ * a = 𝟙 := Grp.inv_mul_cancel a

@[simp] theorem inv_mul_cancel_left (a b : G) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc', inv_mul_cancel', one_mul']

theorem mul_left_cancel {a b c : G} (h : a * b = a * c) : b = c := by
  rw [← inv_mul_cancel_left a b, h, inv_mul_cancel_left]

@[simp] theorem mul_inv_cancel (a : G) : a * a⁻¹ = 𝟙 := by
  apply mul_left_cancel (a := a⁻¹)
  rw [← mul_assoc', inv_mul_cancel', one_mul', mul_one']

@[simp] theorem mul_inv_cancel_left (a b : G) : a * (a⁻¹ * b) = b := by
  rw [← mul_assoc', mul_inv_cancel, one_mul']

theorem inv_eq_of_mul {a b : G} (h : a * b = 𝟙) : a⁻¹ = b := by
  have := congrArg (a⁻¹ * ·) h
  simp only [inv_mul_cancel_left, mul_one'] at this
  exact this.symm

@[simp] theorem inv_inv (a : G) : a⁻¹⁻¹ = a := inv_eq_of_mul (inv_mul_cancel' a)

@[simp] theorem inv_one : (𝟙 : G)⁻¹ = 𝟙 := inv_eq_of_mul (one_mul' _)

@[simp] theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  inv_eq_of_mul (by simp)

theorem mul_right_cancel {a b c : G} (h : a * c = b * c) : a = b := by
  have := congrArg (· * c⁻¹) h
  simpa using this

theorem eq_inv_mul_of_mul_eq {a b c : G} (h : a * b = c) : b = a⁻¹ * c := by
  rw [← h]; simp

end Grp

/-- natural powers -/
def npow (a : G) : Nat → G
  | 0 => 𝟙
  | n + 1 => npow a n * a

@[simp] theorem npow_zero (a : G) : npow a 0 = 𝟙 := rfl
theorem npow_succ (a : G) (n : Nat) : npow a (n + 1) = npow a n * a := rfl

theorem npow_succ' (a : G) (n : Nat) : npow a (n + 1) = a * npow a n := by
  induction n with
  | zero => simp [npow]
  | succ k ih =>
    calc npow a (k + 1 + 1) = npow a (k + 1) * a := rfl
      _ = a * npow a k * a := by rw [ih]
      _ = a * npow a (k + 1) := by rw [Grp.mul_assoc', npow_succ]

theorem npow_comm (a : G) (n : Nat) : a * npow a n = npow a n * a := by
  rw [← npow_succ', npow_succ]

theorem npow_add (a : G) (m n : Nat) : npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, npow_succ, ih, npow_succ, Grp.mul_assoc']

theorem npow_inv (a : G) : ∀ n : Nat, npow a⁻¹ n = (npow a n)⁻¹
  | 0 => by simp
  | n + 1 => by rw [npow_succ, npow_inv a n, npow_succ', Grp.mul_inv_rev]

/-- Group homomorphisms. -/
structure Hom (G H : Type _) [Grp G] [Grp H] where
  toFun : G → H
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

namespace Hom
variable {H : Type _} [Grp H]

theorem map_one (f : Hom G H) : f.toFun 𝟙 = 𝟙 := by
  have h := f.map_mul 𝟙 𝟙
  rw [Grp.one_mul'] at h
  have := congrArg ((f.toFun 𝟙)⁻¹ * ·) h
  simpa using this.symm

theorem map_inv (f : Hom G H) (a : G) : f.toFun a⁻¹ = (f.toFun a)⁻¹ := by
  calc f.toFun a⁻¹ = f.toFun a⁻¹ * (f.toFun a * (f.toFun a)⁻¹) := by simp
    _ = f.toFun (a⁻¹ * a) * (f.toFun a)⁻¹ := by rw [f.map_mul, Grp.mul_assoc']
    _ = (f.toFun a)⁻¹ := by rw [Grp.inv_mul_cancel', map_one, Grp.one_mul']

end Hom

end AC
