import AndrewsCurtis.Moves
/-!
# The free group on ℕ, rank-`n` subgroups, and retractions

`FG` is the free group on generators `0, 1, 2, …`, built as the quotient of words by the
one-step cancellation relation `Red`.  Multiplication is concatenation of representatives,
so associativity is literally `List.append_assoc`.

`InRank n g` says that `g` is represented by a word in the first `n` generators.  A balanced
presentation on `n` generators is a list of `n` such elements; AC moves for it use
conjugators satisfying `InRank n`.  The retraction `retract n : FG → FG` (killing all
generators `≥ n`) shows that allowing arbitrary conjugators changes nothing
(`ACEquiv.toRank`).
-/

namespace AC

/-- A letter: generator index and inversion flag (`true` = inverse). -/
abbrev Letter := Nat × Bool

def Letter.inv (a : Letter) : Letter := (a.1, !a.2)

@[simp] theorem Letter.inv_inv (a : Letter) : a.inv.inv = a := by
  cases a; simp [Letter.inv]

@[simp] theorem Letter.inv_fst (a : Letter) : a.inv.1 = a.1 := rfl

abbrev Word := List Letter

/-- formal inverse of a word -/
def winv (w : Word) : Word := (w.map Letter.inv).reverse

theorem winv_cons (a : Letter) (w : Word) : winv (a :: w) = winv w ++ [a.inv] := by
  simp [winv]

theorem winv_append (u v : Word) : winv (u ++ v) = winv v ++ winv u := by
  simp [winv]

/-- one-step free cancellation -/
inductive Red : Word → Word → Prop
  | cancel (u v : Word) (a : Letter) : Red (u ++ a :: a.inv :: v) (u ++ v)

/-- The free group on ℕ. -/
def FG : Type := Quot Red

namespace FG

def mk (w : Word) : FG := Quot.mk Red w

theorem sound {u v : Word} (h : Red u v) : mk u = mk v := Quot.sound h

theorem red_append_left (p : Word) {v v' : Word} (h : Red v v') : Red (p ++ v) (p ++ v') := by
  cases h with
  | cancel u w a =>
    have := Red.cancel (p ++ u) w a
    simpa [List.append_assoc] using this

theorem red_append_right (q : Word) {u u' : Word} (h : Red u u') : Red (u ++ q) (u' ++ q) := by
  cases h with
  | cancel u w a =>
    have := Red.cancel u (w ++ q) a
    simpa [List.append_assoc] using this

def mul (a b : FG) : FG :=
  Quot.lift (fun u => Quot.lift (fun v => mk (u ++ v))
      (fun _ _ h => sound (red_append_left u h)) b)
    (fun u u' h => by
      induction b using Quot.ind
      exact sound (red_append_right _ h)) a

theorem red_winv {u u' : Word} (h : Red u u') : Red (winv u) (winv u') := by
  cases h with
  | cancel p q a =>
    have := Red.cancel (winv q) (winv p) a.inv.inv
    simp only [Letter.inv_inv] at this
    simpa [winv_append, winv_cons, List.append_assoc] using this

def inv (a : FG) : FG := Quot.lift (fun u => mk (winv u)) (fun _ _ h => sound (red_winv h)) a

theorem inv_mul_cancel_word : ∀ u : Word, mk (winv u ++ u) = mk []
  | [] => rfl
  | a :: u => by
    rw [winv_cons]
    have h := Red.cancel (winv u) u a.inv
    rw [Letter.inv_inv] at h
    rw [List.append_assoc]
    exact (sound h).trans (inv_mul_cancel_word u)

instance : Grp FG where
  mul := mul
  one := mk []
  inv := inv
  mul_assoc a b c := by
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg mk (List.append_assoc _ _ _)
  one_mul a := by induction a using Quot.ind; rfl
  mul_one a := by induction a using Quot.ind; exact congrArg mk (List.append_nil _)
  inv_mul_cancel a := by induction a using Quot.ind; exact inv_mul_cancel_word _

theorem mk_append (u v : Word) : mk (u ++ v) = mk u * mk v := rfl
theorem mk_winv (u : Word) : mk (winv u) = (mk u)⁻¹ := rfl
theorem mk_nil : mk [] = 𝟙 := rfl

/-- the `i`-th generator -/
def gen (i : Nat) : FG := mk [(i, false)]

end FG

open FG

/-- `g` is represented by a word in the first `n` generators. -/
def InRank (n : Nat) (g : FG) : Prop := ∃ w : Word, (∀ a ∈ w, a.1 < n) ∧ mk w = g

theorem InRank.inv {n : Nat} {g : FG} (h : InRank n g) : InRank n g⁻¹ := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨winv w, fun a ha => ?_, rfl⟩
  simp only [winv, List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact hw b hb

/-! ## Retraction onto the first `n` generators -/

def retractW (n : Nat) (w : Word) : Word := w.filter (fun a => decide (a.1 < n))

theorem retract_red (n : Nat) {u v : Word} (h : Red u v) : mk (retractW n u) = mk (retractW n v) := by
  cases h with
  | cancel p q a =>
    by_cases ha : a.1 < n
    · apply sound
      have := Red.cancel (retractW n p) (retractW n q) a
      simpa [retractW, List.filter_append, List.filter_cons, ha] using this
    · simp [retractW, List.filter_append, List.filter_cons, ha]

def retract (n : Nat) : Hom FG FG where
  toFun := Quot.lift (fun w => mk (retractW n w)) (fun _ _ h => retract_red n h)
  map_mul a b := by
    induction a using Quot.ind; induction b using Quot.ind
    show mk (retractW n (_ ++ _)) = mk (retractW n _ ++ retractW n _)
    simp [retractW, List.filter_append]

theorem retract_inRank (n : Nat) (g : FG) : InRank n ((retract n).toFun g) := by
  induction g using Quot.ind with
  | mk w => exact ⟨retractW n w, by simp [retractW], rfl⟩

theorem retract_fix (n : Nat) (w : Word) (hw : ∀ a ∈ w, a.1 < n) :
    (retract n).toFun (mk w) = mk w := by
  show mk (retractW n w) = mk w
  congr 1
  simp only [retractW]
  exact List.filter_eq_self.mpr (fun a ha => by simpa using hw a ha)

/-- Unrestricted AC-equivalence between presentations on `n` generators implies
AC-equivalence with all conjugators in `F_n`. -/
theorem ACEquiv.toRank (n : Nat) {P Q : List Word}
    (hP : ∀ r ∈ P, ∀ a ∈ r, a.1 < n) (hQ : ∀ r ∈ Q, ∀ a ∈ r, a.1 < n)
    (h : ACEquiv (P.map mk) (Q.map mk)) : ACPath (InRank n) (P.map mk) (Q.map mk) := by
  have := ACPath.map (retract n) (S' := InRank n) (fun g _ => retract_inRank n g) h
  have eP : (P.map mk).map (retract n).toFun = P.map mk := by
    rw [List.map_map]; apply List.map_congr_left
    intro r hr; exact retract_fix n r (hP r hr)
  have eQ : (Q.map mk).map (retract n).toFun = Q.map mk := by
    rw [List.map_map]; apply List.map_congr_left
    intro r hr; exact retract_fix n r (hQ r hr)
  rwa [eP, eQ] at this

/-! ## Words from strings: `x y z w` are generators 0 1 2 3, capitals are inverses. -/

def ltr (c : Char) : Letter :=
  if c = 'x' then (0, false) else if c = 'X' then (0, true)
  else if c = 'y' then (1, false) else if c = 'Y' then (1, true)
  else if c = 'z' then (2, false) else if c = 'Z' then (2, true)
  else if c = 'w' then (3, false) else if c = 'W' then (3, true)
  else (99, false)

def wd (s : String) : Word := s.toList.map ltr

/-- presentation from strings -/
def pres (l : List String) : List FG := l.map (fun s => mk (wd s))

/-! ## Computable free reduction -/

def push (a : Letter) : Word → Word
  | [] => [a]
  | b :: t => if b = a.inv then t else a :: b :: t

def reduce : Word → Word
  | [] => []
  | a :: w => push a (reduce w)

theorem mk_push (a : Letter) (w : Word) : mk (push a w) = mk (a :: w) := by
  cases w with
  | nil => rfl
  | cons b t =>
    simp only [push]
    split
    · rename_i h; subst h
      exact (sound (Red.cancel [] t a)).symm
    · rfl

theorem mk_reduce : ∀ w : Word, mk (reduce w) = mk w
  | [] => rfl
  | a :: w => by
    rw [reduce, mk_push]
    show mk [a] * mk (reduce w) = mk [a] * mk w
    rw [mk_reduce w]

end AC
