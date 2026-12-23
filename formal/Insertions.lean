module

public import LocalIndex
public import NonLiouville
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Separated insertions, straight pieces, and the area identity

* `line_no_square`: a line contains no square (local model of a regular point).
* `separated_insertions`: the theorem on separated coils (Theorem 13.6(2)).  Let `β` be locally a graph of slope at
  most `1/100`, and let `γ` arise from `β` by replacing arcs in discs `D k` such that the discs `10 D k` are pairwise
  disjoint and the radii tend to `0`.  If every curve with only the first `N` insertions inscribes a square, so does `γ`.
  The hypothesis is the classical theorem for piecewise regular curves.
* `splice_inscribes`: the limit step of the splicing and trimming arguments.
* `area_identity`: the exact relation between the areas swept by the segment `[f₁, f₂]` and by its translate by
  `i(f₂ - f₁)`; the two differ by half the area of the square on `f₁(0), f₂(0)`.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set Complex

namespace InscribedSquare

/-- A point of the plane as a complex number; `‖toC p - toC q‖` is the Euclidean distance. -/
def toC (p : Plane) : ℂ := ⟨p.1, p.2⟩

theorem IsSquare4.toC {A B C D : Plane} (h : IsSquare4 A B C D) : ∃ w : ℂ, w ≠ 0 ∧
    toC B = toC A + w ∧ toC C = toC A + w + I * w ∧ toC D = toC A + I * w := by
  obtain ⟨u, v, h0, rfl, rfl, rfl⟩ := h
  refine ⟨⟨u, v⟩, fun h => h0 ?_, ?_, ?_, ?_⟩
  · exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  all_goals apply Complex.ext <;> simp [InscribedSquare.toC]
  all_goals ring

/-- The component of `z` normal to the unit vector `u`, and the tangential one. -/
def nor (u z : ℂ) : ℝ := u.re * z.im - u.im * z.re
def tan' (u z : ℂ) : ℝ := u.re * z.re + u.im * z.im

theorem nor_sub (u z w : ℂ) : nor u (z - w) = nor u z - nor u w := by simp [nor]; ring

theorem nor_tan {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) : nor u z ^ 2 + tan' u z ^ 2 = ‖z‖ ^ 2 := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold nor tan'
  linear_combination (z.re ^ 2 + z.im ^ 2) * h

theorem abs_nor_le {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) : |nor u z| ≤ ‖z‖ :=
  abs_le_of_sq_le_sq (by nlinarith [nor_tan hu z, sq_nonneg (tan' u z)]) (norm_nonneg _)

theorem abs_tan_le {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) : |tan' u z| ≤ ‖z‖ :=
  abs_le_of_sq_le_sq (by nlinarith [nor_tan hu z, sq_nonneg (nor u z)]) (norm_nonneg _)

/-- One of the two diagonals of a square with side vector `w` has normal component at least `‖w‖`. -/
theorem wide {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) : ‖w‖ ≤ |nor u (w + I * w)| ∨ ‖w‖ ≤ |nor u (I * w - w)| := by
  have e1 : nor u (w + I * w) = nor u w + tan' u w := by simp [nor, tan']; ring
  have e2 : nor u (I * w - w) = tan' u w - nor u w := by simp [nor, tan']; ring
  have h := nor_tan hu w
  rw [e1, e2]
  rcases le_total 0 (nor u w * tan' u w) with h' | h'
  · left; exact abs_le_abs_of_sq_le_sq' (by nlinarith) (norm_nonneg w)
  · right; exact abs_le_abs_of_sq_le_sq' (by nlinarith) (norm_nonneg w)
where
  abs_le_abs_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (_ : 0 ≤ a) : a ≤ |b| := by
    exact abs_le_abs_of_sq h
  abs_le_abs_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : a ≤ |b| := (le_abs_self a).trans (sq_le_sq.1 h)

/-- The side `s` of a square and its diameter. -/
theorem square_diam {ι : Type*} {p : ι → Plane} {a b c d : ι} (h : IsSquare4 (p a) (p b) (p c) (p d)) {s : ℝ}
    (s0 : 0 ≤ s) (hs : s ^ 2 = sqd (p a) (p b)) : 0 < s ∧ ∀ x ∈ ({a, b, c, d} : Set ι), ∀ y ∈ ({a, b, c, d} : Set ι),
      ‖toC (p x) - toC (p y)‖ ≤ 3/2 * s := by
  obtain ⟨w, w0, eB, eC, eD⟩ := h.toC
  have hw : ‖w‖ = s := by
    have : ‖w‖ ^ 2 = s ^ 2 := by
      rw [hs, show w = toC (p b) - toC (p a) by rw [eB]; ring, Complex.sq_norm, Complex.normSq_apply]
      simp only [toC, sqd, Complex.sub_re, Complex.sub_im]; ring
    exact (pow_left_inj₀ (norm_nonneg _) s0 two_ne_zero).1 this
  have s1 : 0 < s := hw ▸ norm_pos_iff.2 w0
  have hI : ‖I * w‖ = s := by rw [norm_mul, Complex.norm_I, one_mul, hw]
  have diag : ∀ z : ℂ, z ^ 2 = 2 * I * w ^ 2 ∨ z ^ 2 = -(2 * I * w ^ 2) → ‖z‖ ≤ 3/2 * s := by
    intro z hz
    have h1 : ‖z‖ ^ 2 = 2 * s ^ 2 := by
      rw [← norm_pow]; rcases hz with hz | hz <;> rw [hz] <;> simp [hw]
    exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  have d1 : ‖w + I * w‖ ≤ 3/2 * s := diag _ (Or.inl (by linear_combination w ^ 2 * Complex.I_sq))
  have d2 : ‖I * w - w‖ ≤ 3/2 * s := diag _ (Or.inr (by linear_combination w ^ 2 * Complex.I_sq))
  refine ⟨s1, ?_⟩
  have sym : ∀ z y : ℂ, ‖z - y‖ ≤ 3/2 * s → ‖y - z‖ ≤ 3/2 * s := fun z y h => by rwa [norm_sub_rev]
  have AB : ‖toC (p b) - toC (p a)‖ ≤ 3/2 * s := by rw [eB, add_sub_cancel_left, hw]; linarith
  have AC : ‖toC (p c) - toC (p a)‖ ≤ 3/2 * s := by
    rw [eC, show toC (p a) + w + I * w - toC (p a) = w + I * w by ring]; exact d1
  have AD : ‖toC (p d) - toC (p a)‖ ≤ 3/2 * s := by rw [eD, add_sub_cancel_left, hI]; linarith
  have BC : ‖toC (p c) - toC (p b)‖ ≤ 3/2 * s := by rw [eC, eB, add_sub_cancel_left, hI]; linarith
  have BD : ‖toC (p d) - toC (p b)‖ ≤ 3/2 * s := by
    rw [eD, eB, show toC (p a) + I * w - (toC (p a) + w) = I * w - w by ring]; exact d2
  have CD : ‖toC (p c) - toC (p d)‖ ≤ 3/2 * s := by
    rw [eD, eC, show toC (p a) + w + I * w - (toC (p a) + I * w) = w by ring, hw]; linarith
  have refl : ∀ z : ℂ, ‖z - z‖ ≤ 3/2 * s := fun z => by rw [sub_self, norm_zero]; positivity
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl)
  all_goals first | exact refl _ | assumption | (apply sym; assumption)

/-- **Width argument.**  All vertices of a square of side `s` are within `ρ` of points `y` whose mutual differences
have slope at most `1/100` in the direction `u`.  Then `s ≤ 2.1 ρ`. -/
theorem side_le {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} {ι : Type*} {p : ι → Plane} {y : ι → ℂ} {a b c d : ι}
    (h : IsSquare4 (p a) (p b) (p c) (p d)) {s : ℝ} (s0 : 0 ≤ s) (hs : s ^ 2 = sqd (p a) (p b))
    (hy : ∀ x ∈ ({a, b, c, d} : Set ι), ‖toC (p x) - y x‖ ≤ ρ)
    (hf : ∀ x ∈ ({a, b, c, d} : Set ι), ∀ z ∈ ({a, b, c, d} : Set ι),
      |nor u (y x - y z)| ≤ 1/100 * |tan' u (y x - y z)|) : s ≤ 21/10 * ρ := by
  obtain ⟨s1, hd⟩ := square_diam h s0 hs
  obtain ⟨w, w0, eB, eC, eD⟩ := h.toC
  have hw : ‖w‖ = s := by
    have : ‖w‖ ^ 2 = s ^ 2 := by
      rw [hs, show w = toC (p b) - toC (p a) by rw [eB]; ring, Complex.sq_norm, Complex.normSq_apply]
      simp only [toC, sqd, Complex.sub_re, Complex.sub_im]; ring
    exact (pow_left_inj₀ (norm_nonneg _) s0 two_ne_zero).1 this
  have key : ∀ x ∈ ({a, b, c, d} : Set ι), ∀ z ∈ ({a, b, c, d} : Set ι),
      s ≤ |nor u (toC (p x) - toC (p z))| → s ≤ 21/10 * ρ := by
    intro x hx z hz h2
    have n1 := (abs_nor_le hu (toC (p x) - y x)).trans (hy x hx)
    have n2 := (abs_nor_le hu (toC (p z) - y z)).trans (hy z hz)
    have n3 := hf x hx z hz
    have t : |tan' u (y x - y z)| ≤ 3/2 * s + 2 * ρ := by
      refine (abs_tan_le hu _).trans ?_
      have : y x - y z = (toC (p x) - toC (p z)) - (toC (p x) - y x) + (toC (p z) - y z) := by ring
      rw [this]
      have := norm_add_le ((toC (p x) - toC (p z)) - (toC (p x) - y x)) (toC (p z) - y z)
      have := norm_sub_le (toC (p x) - toC (p z)) (toC (p x) - y x)
      linarith [hy x hx, hy z hz, hd x hx z hz]
    have n4 : |nor u (toC (p x) - toC (p z))| ≤
        |nor u (toC (p x) - y x)| + |nor u (toC (p z) - y z)| + |nor u (y x - y z)| := by
      have : nor u (toC (p x) - toC (p z)) = nor u (toC (p x) - y x) - nor u (toC (p z) - y z) + nor u (y x - y z) := by
        simp only [nor_sub]; ring
      rw [this]
      have h1 := abs_add_le (nor u (toC (p x) - y x) - nor u (toC (p z) - y z)) (nor u (y x - y z))
      have h2 := abs_sub (nor u (toC (p x) - y x)) (nor u (toC (p z) - y z))
      linarith
    linarith
  rcases wide hu w with h1 | h1 <;> rw [hw] at h1
  · refine key c (by simp) a (by simp) ?_
    rwa [eC, show toC (p a) + w + I * w - toC (p a) = w + I * w by ring]
  · refine key d (by simp) b (by simp) ?_
    rwa [eD, eB, show toC (p a) + I * w - (toC (p a) + w) = I * w - w by ring]

/-- **A line contains no square.** -/
theorem line_no_square {p e : Plane} {A B C D : Plane} (hA : ∃ s : ℝ, A = (p.1 + s * e.1, p.2 + s * e.2))
    (hB : ∃ s : ℝ, B = (p.1 + s * e.1, p.2 + s * e.2)) (hC : ∃ s : ℝ, C = (p.1 + s * e.1, p.2 + s * e.2)) :
    ¬ IsSquare4 A B C D := by
  rintro ⟨u, v, h0, e1, e2, -⟩
  obtain ⟨a, rfl⟩ := hA; obtain ⟨b, rfl⟩ := hB; obtain ⟨c, rfl⟩ := hC
  simp only [Prod.mk.injEq] at e1 e2
  have u1 : u = (b - a) * e.1 := by linarith [e1.1]
  have v1 : v = (b - a) * e.2 := by linarith [e1.2]
  have m1 : (c - b) * e.1 = -v := by linarith [e1.1, e2.1]
  have m2 : (c - b) * e.2 = u := by linarith [e1.2, e2.2]
  have : u ^ 2 + v ^ 2 = 0 := by
    have : u * u + v * v = 0 := by
      calc u * u + v * v = (c - b) * e.2 * ((b - a) * e.1) + (-((c - b) * e.1)) * ((b - a) * e.2) := by
            rw [← u1, ← v1, m2, m1]; ring
        _ = 0 := by ring
    linarith
  have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
  exact h0 (by rw [hu, hv])

/-! ### Separated insertions -/

/-- Near each of its points, `β` is a graph of slope at most `1/100` in a suitable direction, with a uniform
radius.  This holds for all regular `C¹` Jordan curves. -/
def LocallyFlat (β : T → Plane) : Prop :=
  ∃ l > 0, ∀ t₀, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ s t, ‖toC (β s) - toC (β t₀)‖ ≤ l → ‖toC (β t) - toC (β t₀)‖ ≤ l →
    |nor u (toC (β s) - toC (β t))| ≤ 1/100 * |tan' u (toC (β s) - toC (β t))|

/-- `γ` arises from `β` by changing it on the sets `P k` of parameters inside the discs with centres `β (c k)` and radii
`ρ k`; the discs with ten times the radii are pairwise disjoint. -/
structure Separated (β γ : T → Plane) (c : ℕ → T) (ρ : ℕ → ℝ) (P : ℕ → Set T) : Prop where
  pos : ∀ k, 0 < ρ k
  lim : Tendsto ρ atTop (𝓝 0)
  sep : ∀ j k, j ≠ k → 10 * (ρ j + ρ k) < ‖toC (β (c j)) - toC (β (c k))‖
  new : ∀ k, ∀ t ∈ P k, ‖toC (γ t) - toC (β (c k))‖ ≤ ρ k
  old : ∀ k, ∀ t ∈ P k, ‖toC (β t) - toC (β (c k))‖ ≤ ρ k
  off : ∀ t, (∀ k, t ∉ P k) → γ t = β t

open Classical in
/-- The curve with only the first `N` insertions. -/
noncomputable def stage (β γ : T → Plane) (P : ℕ → Set T) (N : ℕ) (t : T) : Plane :=
  if ∃ k ≥ N, t ∈ P k then β t else γ t

theorem toC_sub_norm_le (p q : Plane) : ‖toC p - toC q‖ ≤ 2 * dist p q := by
  have h := Complex.norm_le_abs_re_add_abs_im (toC p - toC q)
  have h1 : |(toC p - toC q).re| ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have h2 : |(toC p - toC q).im| ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_right (dist p.1 q.1) (dist p.2 q.2)
  linarith

theorem dist_le_toC (p q : Plane) : dist p q ≤ ‖toC p - toC q‖ := by
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [Real.dist_eq]; exact Complex.abs_re_le_norm (toC p - toC q)
  · rw [Real.dist_eq]; exact Complex.abs_im_le_norm (toC p - toC q)

theorem stage_tendsto {β γ : T → Plane} {c : ℕ → T} {ρ : ℕ → ℝ} {P : ℕ → Set T} (h : Separated β γ c ρ P) :
    TendstoUniformly (stage β γ P) γ atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have := (h.lim.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 this
  filter_upwards [eventually_ge_atTop N] with n hn t
  unfold stage
  split_ifs with hk
  · obtain ⟨k, hk, ht⟩ := hk
    have h1 := h.new k t ht
    have h2 := h.old k t ht
    have h3 := hN k (hn.trans hk)
    refine (dist_le_toC _ _).trans_lt ?_
    have : toC (γ t) - toC (β t) = (toC (γ t) - toC (β (c k))) - (toC (β t) - toC (β (c k))) := by ring
    rw [this]
    linarith [norm_sub_le (toC (γ t) - toC (β (c k))) (toC (β t) - toC (β (c k)))]
  · rw [dist_self]; exact hε

open Classical in
/-- **Separated insertions do not absorb squares.**  If all curves with finitely many of the insertions inscribe
squares, so does the curve with all of them.  Nothing is assumed about the inserted arcs. -/
theorem separated_insertions (γ : JordanCurve) {β : T → Plane} {c : ℕ → T} {ρ : ℕ → ℝ} {P : ℕ → Set T}
    (hβ : LocallyFlat β) (h : Separated β γ.toFun c ρ P)
    (hsq : ∀ N, InscribesSquare (range (stage β γ.toFun P N))) : InscribesSquare (range γ.toFun) := by
  by_contra hγ
  obtain ⟨l, hl, hflat⟩ := hβ
  -- all but finitely many discs are small
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.lim.eventually (gt_mem_nhds (show 0 < l / 100 by positivity)))
  -- the others have a smallest radius
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ k < K, m ≤ ρ k := by
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_min_image (Finset.range K) ρ ⟨0, Finset.mem_range.2 hK0⟩
      exact ⟨ρ j, h.pos j, fun k hk => hj k (Finset.mem_range.2 hk)⟩
  -- squares of the stages are small
  have hr : 0 < min (l/8) m := by positivity
  obtain ⟨N, hN, hcol⟩ := ((eventually_ge_atTop K).and
    (squares_collapse γ hγ (stage_tendsto h) (show 0 < (min (l/8) m) ^ 2 by positivity))).exists
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c', rfl⟩, _, ⟨d, rfl⟩, hS⟩ := hsq N
  have hside := hcol a b c' d hS
  have hsq0 : 0 ≤ sqd (stage β γ.toFun P N a) (stage β γ.toFun P N b) := by unfold sqd; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = √(sqd (stage β γ.toFun P N a) (stage β γ.toFun P N b)) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = sqd (stage β γ.toFun P N a) (stage β γ.toFun P N b) := by rw [hs]; exact Real.sq_sqrt hsq0
  have hsr : s < min (l/8) m := lt_of_pow_lt_pow_left₀ 2 hr.le (by rw [hs2]; exact hside)
  have hsl : s < l/8 := hsr.trans_le (min_le_left _ _)
  have hsm : s < m := hsr.trans_le (min_le_right _ _)
  obtain ⟨s1, hd⟩ := square_diam hS s0 hs2
  set g := stage β γ.toFun P N with hg
  -- one vertex is on a part of `β` that is still to be replaced
  obtain ⟨t₀, ht₀, k₀, hk₀, hP₀⟩ : ∃ t ∈ ({a, b, c', d} : Set T), ∃ k ≥ N, t ∈ P k := by
    by_contra hno
    push Not at hno
    have e : ∀ t ∈ ({a, b, c', d} : Set T), g t = γ.toFun t := fun t ht => by
      have : ¬ ∃ k ≥ N, t ∈ P k := by push Not; exact hno t ht
      simp only [hg, stage, this, ite_false]
    rw [e a (by simp), e b (by simp), e c' (by simp), e d (by simp)] at hS
    exact hγ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c', rfl⟩, _, ⟨d, rfl⟩, hS⟩
  have g₀ : g t₀ = β t₀ := by
    have : ∃ k ≥ N, t₀ ∈ P k := ⟨k₀, hk₀, hP₀⟩
    simp only [hg, stage, this, ite_true]
  have v₀ := h.old k₀ t₀ hP₀
  -- anchors on `β`
  have anchor : ∀ t, ∃ r : ℝ, ∃ q : T, 0 ≤ r ∧ ‖toC (g t) - toC (β q)‖ ≤ r ∧ (r = 0 ∨ ∃ j < N, r = ρ j ∧ q = c j) := by
    intro t
    by_cases h1 : ∃ k ≥ N, t ∈ P k
    · refine ⟨0, t, le_rfl, ?_, Or.inl rfl⟩
      have : g t = β t := by simp only [hg, stage, h1, ite_true]
      rw [this, sub_self, norm_zero]
    · have e : g t = γ.toFun t := by simp only [hg, stage, h1, ite_false]
      by_cases h2 : ∃ j, t ∈ P j
      · obtain ⟨j, hj⟩ := h2
        have hjN : j < N := by
          by_contra hh; exact h1 ⟨j, not_lt.1 hh, hj⟩
        exact ⟨ρ j, c j, (h.pos j).le, by rw [e]; exact h.new j t hj, Or.inr ⟨j, hjN, rfl, rfl⟩⟩
      · push Not at h2
        refine ⟨0, t, le_rfl, ?_, Or.inl rfl⟩
        rw [e, h.off t h2, sub_self, norm_zero]
  choose r q r0 hrq hrj using anchor
  -- a vertex in the disc `j < N` contradicts the separation from the disc `k₀` unless the square is large
  have far : ∀ t j, j < N → r t = ρ j → q t = c j → ‖toC (g t) - toC (g t₀)‖ ≤ 5 * ρ j → False := by
    intro t j hj h1 h2 h3
    have h4 := h.sep j k₀ (by omega)
    have h5 := hrq t
    rw [h1, h2, norm_sub_rev] at h5
    rw [g₀] at h3
    have e : toC (β (c j)) - toC (β (c k₀)) =
        (toC (β (c j)) - toC (g t)) + (toC (g t) - toC (β t₀)) + (toC (β t₀) - toC (β (c k₀))) := by ring
    rw [e] at h4
    have := norm_add₃_le (a := toC (β (c j)) - toC (g t)) (b := toC (g t) - toC (β t₀))
      (c := toC (β t₀) - toC (β (c k₀)))
    linarith [h.pos j, h.pos k₀]
  have rl : ∀ t ∈ ({a, b, c', d} : Set T), r t ≤ l/100 := by
    intro t ht
    rcases hrj t with h1 | ⟨j, hj, h1, h2⟩
    · rw [h1]; positivity
    · rcases lt_or_ge j K with hjK | hjK
      · exfalso
        have := hmin j hjK
        exact far t j hj h1 h2 ((hd t ht t₀ ht₀).trans (by linarith))
      · rw [h1]; exact (hK j hjK).le
  obtain ⟨u, hu, hfl⟩ := hflat t₀
  have near : ∀ t ∈ ({a, b, c', d} : Set T), ‖toC (β (q t)) - toC (β t₀)‖ ≤ l := by
    intro t ht
    have h1 := hrq t
    rw [norm_sub_rev] at h1
    have h2 := hd t ht t₀ ht₀
    rw [g₀] at h2
    have e : toC (β (q t)) - toC (β t₀) = (toC (β (q t)) - toC (g t)) + (toC (g t) - toC (β t₀)) := by ring
    rw [e]
    linarith [norm_add_le (toC (β (q t)) - toC (g t)) (toC (g t) - toC (β t₀)), rl t ht]
  -- the largest anchor radius
  obtain ⟨x, hx, hxmax⟩ := (Set.toFinite ({a, b, c', d} : Set T)).exists_maximalFor r _ ⟨a, by simp⟩
  have hmax : ∀ t ∈ ({a, b, c', d} : Set T), r t ≤ r x := fun t ht => by
    rcases le_total (r t) (r x) with h | h
    · exact h
    · exact hxmax ht h
  have hfin := side_le hu (y := fun t => toC (β (q t))) hS s0 hs2 (fun t ht => (hrq t).trans (hmax t ht))
    fun t ht t' ht' => hfl _ _ (near t ht) (near t' ht')
  rcases hrj x with h1 | ⟨j, hj, h1, h2⟩
  · rw [h1] at hfin; linarith
  · rw [h1] at hfin
    exact far x j hj h1 h2 ((hd x hx t₀ ht₀).trans (by linarith))

/-- **Splicing.**  Let the curves `g k` converge uniformly to a Jordan curve `γ` and let all of them inscribe squares.
If the squares of the `g k` have a common lower bound for their size, then `γ` inscribes a square.  (Used with
`g k = γ` outside a small ball and `g k` equal to a fixed regular germ near the bad point.) -/
theorem splice_inscribes (γ : JordanCurve) {g : ℕ → T → Plane} (hlim : TendstoUniformly g γ.toFun atTop)
    (hsq : ∀ k, InscribesSquare (range (g k))) {η : ℝ} (hη : 0 < η)
    (hgap : ∀ k, ∀ a b c d : T, IsSquare4 (g k a) (g k b) (g k c) (g k d) → η ≤ sqd (g k a) (g k b)) :
    InscribesSquare (range γ.toFun) := by
  by_contra hγ
  obtain ⟨k, hk⟩ := (squares_collapse γ hγ hlim hη).exists
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨d, rfl⟩, hS⟩ := hsq k
  exact absurd (hk a b c d hS) (not_lt.2 (hgap k a b c d hS))

/-! ### The area identity -/

/-- `Im (z̄ w)`: twice the signed area of the triangle `0, z, w`. -/
def cr (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Twice the rate at which the oriented segment from `p` to `q` sweeps area when its ends move with velocities
`p'`, `q'`. -/
noncomputable def sweep (p q p' q' : ℂ) : ℝ := cr (p' + q') (q - p)

/-- **Rate form of the area identity.**  If `p, q` move with velocities `p', q'`, the segment from `S₁ = p + i(q - p)` to
`S₂ = q + i(q - p)` sweeps area at the rate of the segment `p q` minus `d/dt |q - p|²`. -/
theorem sweep_translate (p q p' q' : ℂ) :
    sweep (p + I * (q - p)) (q + I * (q - p)) (p' + I * (q' - p')) (q' + I * (q' - p')) =
      sweep p q p' q' - 2 * ((q - p).re * (q' - p').re + (q - p).im * (q' - p').im) := by
  simp [sweep, cr]; ring

/-- **Area identity.**  Let `p, q : ℝ → ℂ` be differentiable with the given derivatives and let `F, G` be primitives of
the swept areas (times two) of the segments `[p, q]` and `[S₁, S₂]`.  Between two times `s ≤ t` the increments of `F` and
`G` differ by the increment of `|q - p|²`.  So if both ends tend to one point, the total areas swept differ by half the
area `|q - p|²` of the square on `p q`; they are never equal. -/
theorem area_identity {p q p' q' : ℝ → ℂ} {F G : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t) (hq : ∀ t, HasDerivAt q (q' t) t)
    (hF : ∀ t, HasDerivAt F (sweep (p t) (q t) (p' t) (q' t)) t)
    (hG : ∀ t, HasDerivAt G (sweep (p t + I * (q t - p t)) (q t + I * (q t - p t)) (p' t + I * (q' t - p' t))
      (q' t + I * (q' t - p' t))) t) (s t : ℝ) :
    G t - G s = F t - F s - (Complex.normSq (q t - p t) - Complex.normSq (q s - p s)) := by
  have hn : ∀ t, HasDerivAt (fun t => Complex.normSq (q t - p t))
      (2 * ((q t - p t).re * (q' t - p' t).re + (q t - p t).im * (q' t - p' t).im)) t := by
    intro t
    have h := (hq t).sub (hp t)
    have h1 : HasDerivAt (fun t => (q t - p t).re) (q' t - p' t).re t :=
      HasFDerivAt.comp_hasDerivAt t Complex.reCLM.hasFDerivAt h
    have h2 : HasDerivAt (fun t => (q t - p t).im) (q' t - p' t).im t :=
      HasFDerivAt.comp_hasDerivAt t Complex.imCLM.hasFDerivAt h
    have h3 := (h1.mul h1).add (h2.mul h2)
    have e : (fun t => Complex.normSq (q t - p t)) =
        (fun t => (q t - p t).re) * (fun t => (q t - p t).re) + (fun t => (q t - p t).im) * fun t => (q t - p t).im := by
      ext t; simp [Complex.normSq_apply]
    rw [e]
    convert h3 using 1; ring
  have hH : ∀ t, HasDerivAt (fun t => G t - F t + Complex.normSq (q t - p t)) 0 t := by
    intro t
    have := ((hG t).sub (hF t)).add (hn t)
    rw [sweep_translate] at this
    convert this using 1; ring
  have := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt) (fun t => (hH t).deriv) t s
  linarith

end InscribedSquare
