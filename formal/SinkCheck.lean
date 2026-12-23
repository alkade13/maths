module

public import LocalIndex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A verified checker for squares on polygons

All data are integers.  A *piece* is a segment `u + t e`, `0 ≤ t ≤ 1`, with an error box of half width `r`.
`run` examines the squares `A, B, C, D` (counter-clockwise) with `A` on a piece `a` and `B` on a piece `b`.
The parameters of `A` and `B` are in a cell, which is divided until all pieces that could carry `C` or `D`
are separated from them, or until the closing rule applies.  `run_sound` is the correctness statement.
The programme is executed by the kernel (`decide +kernel`), so no axiom beyond the standard ones is used.
-/

@[expose] public section

namespace InscribedSquare.Sink

/-- Segment `u + t e` with error `r`.  `arm`, `k`, `disc` are labels without geometric meaning. -/
structure Pc where
  ux : ℤ
  uy : ℤ
  ex : ℤ
  ey : ℤ
  r : ℤ
  arm : ℕ
  k : ℕ
  disc : Bool

/-- The point `(x, y)` lies on the piece. -/
def Pc.Has (p : Pc) (x y : ℝ) : Prop :=
  ∃ t f g : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |f| ≤ p.r ∧ |g| ≤ p.r ∧ x = p.ux + t * p.ex + f ∧ y = p.uy + t * p.ey + g

/-- `z = c + X p + Y q + error`, where `X, Y` are the parameters of `A`, `B`. -/
structure Frm where
  c1 : ℤ
  c2 : ℤ
  p1 : ℤ
  p2 : ℤ
  q1 : ℤ
  q2 : ℤ
  r : ℤ

/-- Parameters in units of `2⁻²⁰`. -/
structure Cell where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ

def leB (a b : ℤ) : Bool := match b - a with
  | .ofNat _ => true
  | .negSucc _ => false

theorem leB_iff {a b : ℤ} : leB a b = true ↔ a ≤ b := by
  unfold leB
  constructor
  · intro h
    have : 0 ≤ b - a := by
      cases hc : b - a with
      | ofNat n => exact Int.natCast_nonneg n
      | negSucc n => rw [hc] at h; exact absurd h (by simp)
    omega
  · intro h
    cases hc : b - a with
    | ofNat n => rfl
    | negSucc n => have := Int.negSucc_lt_zero n; omega

def mn (a b : ℤ) : ℤ := bif leB a b then a else b
def mx (a b : ℤ) : ℤ := bif leB a b then b else a

theorem mn_le (a b : ℤ) : mn a b ≤ a ∧ mn a b ≤ b := by
  unfold mn
  cases h : leB a b with
  | true => have := leB_iff.1 h; exact ⟨le_rfl, this⟩
  | false =>
    have : ¬ a ≤ b := fun h' => by rw [leB_iff.2 h'] at h; exact absurd h (by simp)
    exact ⟨(not_le.1 this).le, le_rfl⟩

theorem le_mx (a b : ℤ) : a ≤ mx a b ∧ b ≤ mx a b := by
  unfold mx
  cases h : leB a b with
  | true => have := leB_iff.1 h; exact ⟨this, le_rfl⟩
  | false =>
    have : ¬ a ≤ b := fun h' => by rw [leB_iff.2 h'] at h; exact absurd h (by simp)
    exact ⟨le_rfl, (not_le.1 this).le⟩

def Q : ℤ := 1048576

/-- `⟨n, z - p⟩ ≠ 0` for all `z` of the form `f` with parameters in the cell and all `p` on the piece. -/
def sepDir (n1 n2 w : ℤ) (f : Frm) (c : Cell) (p : Pc) : Bool :=
  let g := Q * (n1 * (f.c1 - p.ux) + n2 * (f.c2 - p.uy))
  let P := n1 * f.p1 + n2 * f.p2
  let R := n1 * f.q1 + n2 * f.q2
  let e := Q * (n1 * p.ex + n2 * p.ey)
  let m := Q * ((f.r + p.r) * w)
  leB 1 (g + mn (c.x0 * P) (c.x1 * P) + mn (c.y0 * R) (c.y1 * R) + mn 0 (-e) - m) ||
    leB (g + mx (c.x0 * P) (c.x1 * P) + mx (c.y0 * R) (c.y1 * R) + mx 0 (-e) + m) (-1)

theorem mn_mul {a b c : ℤ} {X : ℝ} (h0 : (a:ℝ) ≤ X) (h1 : X ≤ b) : ((mn (a * c) (b * c) : ℤ) : ℝ) ≤ X * c := by
  obtain ⟨h2, h3⟩ := mn_le (a * c) (b * c)
  have h2' : ((mn (a * c) (b * c) : ℤ) : ℝ) ≤ a * c := by exact_mod_cast h2
  have h3' : ((mn (a * c) (b * c) : ℤ) : ℝ) ≤ b * c := by exact_mod_cast h3
  rcases le_total 0 (c:ℝ) with h | h
  · exact h2'.trans (mul_le_mul_of_nonneg_right h0 h)
  · exact h3'.trans (mul_le_mul_of_nonpos_right h1 h)

theorem mul_mx {a b c : ℤ} {X : ℝ} (h0 : (a:ℝ) ≤ X) (h1 : X ≤ b) : X * c ≤ ((mx (a * c) (b * c) : ℤ) : ℝ) := by
  obtain ⟨h2, h3⟩ := le_mx (a * c) (b * c)
  have h2' : (a:ℝ) * c ≤ ((mx (a * c) (b * c) : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : (b:ℝ) * c ≤ ((mx (a * c) (b * c) : ℤ) : ℝ) := by exact_mod_cast h3
  rcases le_total 0 (c:ℝ) with h | h
  · exact (mul_le_mul_of_nonneg_right h1 h).trans h3'
  · exact (mul_le_mul_of_nonpos_right h0 h).trans h2'

theorem sepDir_sound {n1 n2 w : ℤ} {f : Frm} {c : Cell} {p : Pc} (h : sepDir n1 n2 w f c p = true)
    (hw : |(n1:ℝ)| + |(n2:ℝ)| ≤ w) {X Y e1 e2 x y : ℝ} (hX0 : (c.x0:ℝ) ≤ X) (hX1 : X ≤ c.x1)
    (hY0 : (c.y0:ℝ) ≤ Y) (hY1 : Y ≤ c.y1) (h1 : |e1| ≤ f.r) (h2 : |e2| ≤ f.r)
    (hx : (Q:ℝ) * x = Q * (f.c1 + e1) + X * f.p1 + Y * f.q1)
    (hy : (Q:ℝ) * y = Q * (f.c2 + e2) + X * f.p2 + Y * f.q2) : ¬ p.Has x y := by
  rintro ⟨t, u, v, t0, t1, hu, hv, rfl, rfl⟩
  have Q0 : (0:ℝ) < (Q:ℤ) := by unfold Q; norm_num
  have err : ∀ {a b r : ℝ}, |a| ≤ r → |b| ≤ r → |n1 * a + n2 * b| ≤ r * w := by
    intro a b r ha hb
    have hr : 0 ≤ r := (abs_nonneg _).trans ha
    calc |n1 * a + n2 * b| ≤ |n1 * a| + |n2 * b| := abs_add_le _ _
      _ = |(n1:ℝ)| * |a| + |(n2:ℝ)| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ |(n1:ℝ)| * r + |(n2:ℝ)| * r := by gcongr
      _ = r * (|(n1:ℝ)| + |(n2:ℝ)|) := by ring
      _ ≤ r * w := by gcongr
  have E1 := abs_le.1 (err h1 h2)
  have E2 := abs_le.1 (err hu hv)
  have A1 := mn_mul (c := n1 * f.p1 + n2 * f.p2) hX0 hX1
  have A2 := mul_mx (c := n1 * f.p1 + n2 * f.p2) hX0 hX1
  have B1 := mn_mul (c := n1 * f.q1 + n2 * f.q2) hY0 hY1
  have B2 := mul_mx (c := n1 * f.q1 + n2 * f.q2) hY0 hY1
  have T0 : ((0:ℤ):ℝ) ≤ t := by simpa using t0
  have T1 : t ≤ ((1:ℤ):ℝ) := by simpa using t1
  have C1 := mn_mul (c := -(Q * (n1 * p.ex + n2 * p.ey))) T0 T1
  have C2 := mul_mx (c := -(Q * (n1 * p.ex + n2 * p.ey))) T0 T1
  rw [zero_mul, one_mul] at C1 C2
  have key : (Q:ℝ) * (n1 * (f.c1 - p.ux) + n2 * (f.c2 - p.uy)) + X * (n1 * f.p1 + n2 * f.p2)
      + Y * (n1 * f.q1 + n2 * f.q2) + t * (-(Q * (n1 * p.ex + n2 * p.ey)))
      + Q * (n1 * e1 + n2 * e2) - Q * (n1 * u + n2 * v) = 0 := by
    linear_combination (-(n1:ℝ)) * hx - n2 * hy
  have F1 := mul_le_mul_of_nonneg_left E1.1 Q0.le
  have F2 := mul_le_mul_of_nonneg_left E1.2 Q0.le
  have G1 := mul_le_mul_of_nonneg_left E2.1 Q0.le
  have G2 := mul_le_mul_of_nonneg_left E2.2 Q0.le
  unfold sepDir at h
  simp only [Bool.or_eq_true, leB_iff] at h
  push_cast at A1 A2 B1 B2 C1 C2
  rcases h with h | h
  · have h : ((1:ℤ):ℝ) ≤ _ := Int.cast_le.2 h
    push_cast at h
    nlinarith
  · have h : _ ≤ ((-1:ℤ):ℝ) := Int.cast_le.2 h
    push_cast at h
    nlinarith

def ab (n : ℤ) : ℤ := match n with
  | .ofNat m => .ofNat m
  | .negSucc m => .ofNat (m + 1)

theorem ab_eq (n : ℤ) : ((ab n : ℤ) : ℝ) = |(n:ℝ)| := by
  have : ab n = |n| := by
    cases n with
    | ofNat m => simp [ab]
    | negSucc m => simp only [ab]; rw [abs_of_neg (Int.negSucc_lt_zero m)]; rfl
  rw [this]; push_cast; rfl

/-- The piece `p` is separated from all points of the form `f`, by a coordinate direction or its normal. -/
def miss (f : Frm) (c : Cell) (p : Pc) : Bool :=
  sepDir 1 0 1 f c p || sepDir 0 1 1 f c p || sepDir (-p.ey) p.ex (ab p.ey + ab p.ex) f c p

theorem miss_sound {f : Frm} {c : Cell} {p : Pc} (h : miss f c p = true) {X Y e1 e2 x y : ℝ}
    (hX0 : (c.x0:ℝ) ≤ X) (hX1 : X ≤ c.x1)
    (hY0 : (c.y0:ℝ) ≤ Y) (hY1 : Y ≤ c.y1) (h1 : |e1| ≤ f.r) (h2 : |e2| ≤ f.r)
    (hx : (Q:ℝ) * x = Q * (f.c1 + e1) + X * f.p1 + Y * f.q1)
    (hy : (Q:ℝ) * y = Q * (f.c2 + e2) + X * f.p2 + Y * f.q2) : ¬ p.Has x y := by
  unfold miss at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact sepDir_sound h (by norm_num) hX0 hX1 hY0 hY1 h1 h2 hx hy
  · exact sepDir_sound h (by norm_num) hX0 hX1 hY0 hY1 h1 h2 hx hy
  · refine sepDir_sound h ?_ hX0 hX1 hY0 hY1 h1 h2 hx hy
    push_cast
    rw [ab_eq, ab_eq, abs_neg]

/-- The vertex `D = A + i(B - A)`. -/
def frmD (a b : Pc) : Frm :=
  ⟨a.ux - (b.uy - a.uy), a.uy + (b.ux - a.ux), a.ex + a.ey, a.ey - a.ex, -b.ey, b.ex, 2 * a.r + b.r⟩

/-- The vertex `C = B + i(B - A)`. -/
def frmC (a b : Pc) : Frm :=
  ⟨b.ux - (b.uy - a.uy), b.uy + (b.ux - a.ux), a.ey, -a.ex, b.ex - b.ey, b.ey + b.ex, a.r + 2 * b.r⟩

def halve (a b : Pc) (c : Cell) : Cell × Cell :=
  bif leB ((c.y1 - c.y0) * mx (ab b.ex) (ab b.ey)) ((c.x1 - c.x0) * mx (ab a.ex) (ab a.ey)) then
    (⟨c.x0, (c.x0 + c.x1) / 2, c.y0, c.y1⟩, ⟨(c.x0 + c.x1) / 2, c.x1, c.y0, c.y1⟩)
  else (⟨c.x0, c.x1, c.y0, (c.y0 + c.y1) / 2⟩, ⟨c.x0, c.x1, (c.y0 + c.y1) / 2, c.y1⟩)

/-- Closing rules receive `a`, `b` and the pieces that remain for `D` and for `C`. -/
abbrev Rule := Pc → Pc → List Pc → List Pc → Bool

def run (close : Rule) (a b : Pc) : ℕ → Cell → List Pc → List Pc → Bool
  | 0, _, _, _ => false
  | n + 1, c, dl, cl =>
    let dl' := dl.filter fun p => !miss (frmD a b) c p
    let cl' := cl.filter fun p => !miss (frmC a b) c p
    dl'.isEmpty || cl'.isEmpty || close a b dl' cl' ||
      (run close a b n (halve a b c).1 dl' cl' && run close a b n (halve a b c).2 dl' cl')

theorem run_sound {close : Rule} {a b : Pc} {n : ℕ} {c : Cell} {dl cl : List Pc}
    (h : run close a b n c dl cl = true) {X Y fa ga fb gb : ℝ}
    (hX0 : (c.x0:ℝ) ≤ X) (hX1 : X ≤ c.x1) (hY0 : (c.y0:ℝ) ≤ Y) (hY1 : Y ≤ c.y1)
    (hfa : |fa| ≤ a.r) (hga : |ga| ≤ a.r) (hfb : |fb| ≤ b.r) (hgb : |gb| ≤ b.r) {A1 A2 B1 B2 : ℝ}
    (eA1 : A1 = a.ux + X / Q * a.ex + fa) (eA2 : A2 = a.uy + X / Q * a.ey + ga)
    (eB1 : B1 = b.ux + Y / Q * b.ex + fb) (eB2 : B2 = b.uy + Y / Q * b.ey + gb) {p q : Pc}
    (hq : q ∈ dl) (hqD : q.Has (A1 - (B2 - A2)) (A2 + (B1 - A1)))
    (hp : p ∈ cl) (hpC : p.Has (B1 - (B2 - A2)) (B2 + (B1 - A1))) :
    ∃ dl' cl', close a b dl' cl' = true ∧ q ∈ dl' ∧ p ∈ cl' := by
  induction n generalizing c dl cl with
  | zero => exact absurd h (by simp [run])
  | succ n ih =>
    have Q0 : ((Q:ℤ):ℝ) ≠ 0 := by unfold Q; norm_num
    have hq' : q ∈ dl.filter fun p => !miss (frmD a b) c p := by
      refine List.mem_filter.2 ⟨hq, ?_⟩
      cases hm : miss (frmD a b) c q with
      | false => rfl
      | true =>
        refine absurd hqD (miss_sound hm (e1 := fa - (gb - ga)) (e2 := ga + (fb - fa)) hX0 hX1 hY0 hY1 ?_ ?_ ?_ ?_)
        · rw [abs_le] at hfa hga hfb hgb ⊢; simp only [frmD]; push_cast; constructor <;> linarith
        · rw [abs_le] at hfa hga hfb hgb ⊢; simp only [frmD]; push_cast; constructor <;> linarith
        · rw [eA1, eB2, eA2]; simp only [frmD]; push_cast; field_simp; ring
        · rw [eA1, eB1, eA2]; simp only [frmD]; push_cast; field_simp; ring
    have hp' : p ∈ cl.filter fun p => !miss (frmC a b) c p := by
      refine List.mem_filter.2 ⟨hp, ?_⟩
      cases hm : miss (frmC a b) c p with
      | false => rfl
      | true =>
        refine absurd hpC (miss_sound hm (e1 := fb - (gb - ga)) (e2 := gb + (fb - fa)) hX0 hX1 hY0 hY1 ?_ ?_ ?_ ?_)
        · rw [abs_le] at hfa hga hfb hgb ⊢; simp only [frmC]; push_cast; constructor <;> linarith
        · rw [abs_le] at hfa hga hfb hgb ⊢; simp only [frmC]; push_cast; constructor <;> linarith
        · rw [eB1, eB2, eA2]; simp only [frmC]; push_cast; field_simp; ring
        · rw [eA1, eB1, eB2]; simp only [frmC]; push_cast; field_simp; ring
    rw [run] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ((h | h) | h) | ⟨h1, h2⟩
    · rw [h] at hq'; exact absurd hq' (by simp)
    · rw [h] at hp'; exact absurd hp' (by simp)
    · exact ⟨_, _, h, hq', hp'⟩
    · unfold halve at h1 h2
      cases hs : leB ((c.y1 - c.y0) * mx (ab b.ex) (ab b.ey)) ((c.x1 - c.x0) * mx (ab a.ex) (ab a.ey)) with
      | true =>
        rw [hs] at h1 h2
        rcases le_total X (((c.x0 + c.x1) / 2 : ℤ) : ℝ) with hh | hh
        · exact ih h1 hX0 hh hY0 hY1 hq' hp'
        · exact ih h2 hh hX1 hY0 hY1 hq' hp'
      | false =>
        rw [hs] at h1 h2
        rcases le_total Y (((c.y0 + c.y1) / 2 : ℤ) : ℝ) with hh | hh
        · exact ih h1 hX0 hX1 hY0 hh hq' hp'
        · exact ih h2 hX0 hX1 hh hY1 hq' hp'

/-- The form used below: if `run` succeeds on the whole parameter square, every square with `A` on `a`, `B` on
`b`, `C` on a piece of `cl` and `D` on a piece of `dl` is accounted for by the closing rule. -/
theorem run_square {close : Rule} {a b : Pc} {n : ℕ} {dl cl : List Pc}
    (h : run close a b n ⟨0, Q, 0, Q⟩ dl cl = true) {A1 A2 B1 B2 : ℝ} (hA : a.Has A1 A2) (hB : b.Has B1 B2)
    {p q : Pc} (hq : q ∈ dl) (hqD : q.Has (A1 - (B2 - A2)) (A2 + (B1 - A1)))
    (hp : p ∈ cl) (hpC : p.Has (B1 - (B2 - A2)) (B2 + (B1 - A1))) :
    ∃ dl' cl', close a b dl' cl' = true ∧ q ∈ dl' ∧ p ∈ cl' := by
  obtain ⟨s, f, g, s0, s1, hf, hg, e1, e2⟩ := hA
  obtain ⟨t, f', g', t0, t1, hf', hg', e1', e2'⟩ := hB
  have Q0 : (0:ℝ) < ((Q:ℤ):ℝ) := by unfold Q; norm_num
  refine run_sound h (X := s * Q) (Y := t * Q) ?_ ?_ ?_ ?_ hf hg hf' hg' ?_ ?_ ?_ ?_ hq hqD hp hpC
  · push_cast; positivity
  · dsimp only; nlinarith
  · push_cast; positivity
  · dsimp only; nlinarith
  · rw [mul_div_assoc, div_self Q0.ne', mul_one]; exact e1
  · rw [mul_div_assoc, div_self Q0.ne', mul_one]; exact e2
  · rw [mul_div_assoc, div_self Q0.ne', mul_one]; exact e1'
  · rw [mul_div_assoc, div_self Q0.ne', mul_one]; exact e2'

end InscribedSquare.Sink
