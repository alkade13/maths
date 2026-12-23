module

public import InscribedSquare
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Squares on spirals that are not Liouville regular

`coil_inscribes`: a finite monotone arm `u ↦ r(u) e^{iu}` which first loses 10% of `r²` within a fixed number
of turns, then runs almost flat for a long angle, and later loses 15%, contains the vertices of a square.

`spiral_dichotomy`, `inscribes_of_spiral`: hence an infinite monotone arm either decays uniformly
exponentially or contains squares arbitrarily close to its centre.  This covers every monotone spiral
that is not Liouville regular, inside any Jordan curve whatsoever.

The only unproved input is Leray--Schauder continuation in dimension 3 (`LeraySchauder`), a
classical theorem that is not in Mathlib and appears as an explicit hypothesis.

`fermat_spiral_no_square`: the two-armed spiral `±√(c·u) e^{iu}`, which winds arbitrarily often inside
arbitrarily small discs, contains no square: winding alone does not create squares.

`squares_collapse`, `parameters_collapse`: along any uniform approximation of a square-free Jordan
curve, all inscribed squares shrink to points, in the plane and in the parameter circle.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare

/-! ### Collapse along approximations of a square-free curve -/

/-- **Collapse.**  If a Jordan curve inscribes no square, then along every uniform approximation all
inscribed squares shrink to zero size. -/
theorem squares_collapse (γ : JordanCurve) (hγ : ¬ InscribesSquare (range γ.toFun)) {g : ℕ → T → Plane}
    (hlim : TendstoUniformly g γ.toFun atTop) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ a b c d : T, IsSquare4 (g k a) (g k b) (g k c) (g k d) →
      sqd (g k a) (g k b) < η := by
  by_contra H
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 H)
  have hsub : TendstoUniformly (fun k => g (φ k)) γ.toFun atTop := fun U hU =>
    hφ.tendsto_atTop.eventually (hlim U hU)
  obtain ⟨a, b, c, d, hS, -⟩ := square_of_limit γ.continuous' hsub hη fun k => by
    have hk := h k
    push Not at hk
    exact hk
  exact hγ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨d, rfl⟩, hS⟩

theorem sqd_triangle (p q r s : Plane) : sqd p s ≤ 3 * (sqd p q + sqd q r + sqd r s) := by
  unfold sqd
  nlinarith [sq_nonneg ((p.1-q.1)-(q.1-r.1)), sq_nonneg ((q.1-r.1)-(r.1-s.1)), sq_nonneg ((p.1-q.1)-(r.1-s.1)),
    sq_nonneg ((p.2-q.2)-(q.2-r.2)), sq_nonneg ((q.2-r.2)-(r.2-s.2)), sq_nonneg ((p.2-q.2)-(r.2-s.2))]

theorem sqd_le_of_dist {p q : Plane} {θ : ℝ} (h : dist p q < θ) : sqd p q ≤ 2 * θ^2 := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  have h1 := sq_le_sq' (abs_lt.1 h.1).1.le (abs_lt.1 h.1).2.le
  have h2 := sq_le_sq' (abs_lt.1 h.2).1.le (abs_lt.1 h.2).2.le
  unfold sqd; linarith

/-- Close points of an approximating loop have close parameters. -/
theorem parameters_close (γ : JordanCurve) {g : ℕ → T → Plane} (hlim : TendstoUniformly g γ.toFun atTop)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ᶠ k in atTop, ∀ s t : T, sqd (g k s) (g k t) < ε → dist s t < η := by
  obtain ⟨m, hm, hmod⟩ := γ.modulus_pos hη
  refine ⟨m/10, by positivity, ?_⟩
  have hθ : 0 < min 1 (m/100) := lt_min one_pos (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.1 hlim _ hθ] with k hk s t hst
  by_contra hcon
  have h1 := hmod s t (le_of_not_gt hcon)
  have h2 := sqd_triangle (γ.toFun s) (g k s) (g k t) (γ.toFun t)
  have h3 := sqd_le_of_dist (hk s)
  have h4 := sqd_le_of_dist (hk t)
  rw [sqd_comm] at h4
  have h5 : (min 1 (m/100))^2 ≤ m/100 := by
    have a1 := min_le_left 1 (m/100)
    have a2 := min_le_right 1 (m/100)
    nlinarith
  linarith

/-- In a square-free Jordan curve the squares of the approximations collapse to single parameters. -/
theorem parameters_collapse (γ : JordanCurve) (hγ : ¬ InscribesSquare (range γ.toFun)) {g : ℕ → T → Plane}
    (hlim : TendstoUniformly g γ.toFun atTop) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ a b c d : T, IsSquare4 (g k a) (g k b) (g k c) (g k d) →
      dist a b < η ∧ dist a c < η ∧ dist a d < η := by
  obtain ⟨ε, hε, h⟩ := parameters_close γ hlim hη
  filter_upwards [h, squares_collapse γ hγ hlim (half_pos hε)] with k h1 h2 a b c d hS
  have hs := h2 a b c d hS
  obtain ⟨u, v, -, hB, hC, hD⟩ := hS
  have e1 : sqd (g k a) (g k b) = u^2 + v^2 := by rw [hB]; unfold sqd; ring
  have e2 : sqd (g k a) (g k c) = 2 * (u^2 + v^2) := by rw [hC]; unfold sqd; ring
  have e3 : sqd (g k a) (g k d) = u^2 + v^2 := by rw [hD]; unfold sqd; ring
  refine ⟨h1 _ _ (by linarith), h1 _ _ (by linarith), h1 _ _ (by linarith)⟩

namespace Spiral

variable {ρ : ℝ → ℝ} {τ : ℝ}

def Near (τ : ℝ) (a c : ℕ) (φ u₁ u₂ u₃ u₄ : ℝ) : Prop :=
  |u₁ - φ| ≤ 1/10 ∧ |u₂ - φ - (2*τ*a + τ/2)| ≤ 1/10 ∧
  |u₃ - φ - (2*τ*(a+c) + τ)| ≤ 1/10 ∧ |u₄ - φ - (2*τ*c - τ/2)| ≤ 1/10

noncomputable def gap (ρ : ℝ → ℝ) (u₁ u₂ u₃ u₄ : ℝ) : ℝ :=
  ρ u₁ - max (ρ u₂) (9/10 * ρ u₁) + max (ρ u₃) (9/10 * ρ u₁) - ρ u₄

theorem telescope (s : ℕ → ℝ) (m A : ℕ) :
    ∑ i ∈ Finset.range m, (s i - s (i + A)) =
      ∑ i ∈ Finset.range A, s i - ∑ i ∈ Finset.range A, s (m + i) := by
  have h1 := Finset.sum_range_add s m A
  have h2 := Finset.sum_range_add s A m
  rw [Nat.add_comm A m] at h2
  have h3 : ∑ i ∈ Finset.range m, s (A + i) = ∑ i ∈ Finset.range m, s (i + A) :=
    Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]
  rw [Finset.sum_sub_distrib]
  linarith

theorem le_sum_range (n : ℕ) (f : ℕ → ℝ) (x : ℝ) (h : ∀ i < n, x ≤ f i) :
    (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, f i := by
  have := Finset.card_nsmul_le_sum (Finset.range n) f x fun i hi => h i (Finset.mem_range.1 hi)
  simpa using this

theorem sum_range_le (n : ℕ) (f : ℕ → ℝ) (x : ℝ) (h : ∀ i < n, f i ≤ x) :
    ∑ i ∈ Finset.range n, f i ≤ (n : ℝ) * x := by
  have := Finset.sum_le_card_nsmul (Finset.range n) f x fun i hi => h i (Finset.mem_range.1 hi)
  simpa using this

/-- Summation over a grid of step `τ/8`: the comparison on slices forces `r` to stay near `R`. -/
theorem grid_average {r : ℝ → ℝ} (hr : Antitone r) (hτ : 2 ≤ τ) (a : ℕ) {R Y φ₁ P ε : ℝ}
    (hP : 2*τ*a + 3*τ/2 ≤ P) (hYφ : Y ≤ φ₁) (hrR : r (Y - 1/10) ≤ R)
    (hflat : (1 - ε) * R ≤ r (Y + P + (2*τ*a + 3*τ/2)))
    (key : ∀ φ ∈ Icc Y φ₁, r (φ + P + 1/10) - r (φ + P + (2*τ*a + 3*τ/2) - 1/10) ≤
      r (φ - 1/10) - r (φ + (2*τ*a + τ/2) + 1/10)) :
    5 * (R - r (φ₁ + (2*τ*a + τ/2) + 1/10)) ≤ ε * (16*a+11) * R := by
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hτa : 0 ≤ τ * a := by positivity
  obtain ⟨h, hh⟩ : ∃ L, τ = 8 * L := ⟨τ/8, by ring⟩
  subst hh
  have hh0 : 1/4 ≤ h := by linarith
  have hh1 : 0 < h := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊(φ₁ - Y)/h⌋₊ := ⟨_, rfl⟩
  have hm1 : (m:ℝ) * h ≤ φ₁ - Y := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 hYφ) hh1.le)
    rw [← hm] at this
    exact (le_div_iff₀ hh1).1 this
  have hm2 : φ₁ - Y < m * h + h := by
    have := Nat.lt_floor_add_one ((φ₁ - Y)/h)
    rw [← hm] at this
    linarith [(div_lt_iff₀ hh1).1 this]
  clear hm
  let s : ℕ → ℝ := fun i => r (Y - 1/10 + i * h)
  let t : ℕ → ℝ := fun i => r (Y + P + 1/10 + i * h)
  have hst : ∀ i ∈ Finset.range m, t i - t (i + (16*a+11)) ≤ s i - s (i + (16*a+6)) := by
    intro i hi
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hi).le
    have hi0 : 0 ≤ (i:ℝ) * h := by positivity
    have hi1 : (i:ℝ) * h ≤ m * h := mul_le_mul_of_nonneg_right hi' hh1.le
    have := key (Y + i*h) ⟨by linarith, by linarith⟩
    have a1 : r (Y + i*h + P + (2*(8*h)*a + 3*(8*h)/2) - 1/10) ≤ t (i + (16*a+11)) := by
      refine hr ?_
      push_cast
      linarith
    have a2 : s (i + (16*a+6)) ≤ r (Y + i*h + (2*(8*h)*a + (8*h)/2) + 1/10) := by
      refine hr ?_
      push_cast
      linarith
    have a3 : t i = r (Y + i*h + P + 1/10) := by simp only [t]; congr 1; ring
    have a4 : s i = r (Y + i*h - 1/10) := by simp only [s]; congr 1; ring
    linarith
  have hsum := Finset.sum_le_sum hst
  rw [telescope, telescope] at hsum
  obtain ⟨y, hy⟩ : ∃ y, y = s (m + (16*a+6)) := ⟨_, rfl⟩
  have b1 : ((16*a+11 : ℕ):ℝ) * ((1-ε)*R) ≤ ∑ i ∈ Finset.range (16*a+11), t i := by
    refine le_sum_range _ _ _ fun i hi => hflat.trans (hr ?_)
    have hi' : (i:ℝ) + 1 ≤ 16*a+11 := by exact_mod_cast hi
    have : ((i:ℝ) + 1) * h ≤ (16*a+11) * h := mul_le_mul_of_nonneg_right hi' hh1.le
    linarith
  have b2 : ∑ i ∈ Finset.range (16*a+11), t (m+i) ≤ ((16*a+11 : ℕ):ℝ) * y := by
    refine sum_range_le _ _ _ fun i hi => hy ▸ hr ?_
    push_cast
    have hi0 : 0 ≤ (i:ℝ) * h := by positivity
    linarith
  have b3 : ∑ i ∈ Finset.range (16*a+6), s i ≤ ((16*a+6 : ℕ):ℝ) * R := by
    refine sum_range_le _ _ _ fun i hi => (hr ?_).trans hrR
    have hi0 : 0 ≤ (i:ℝ) * h := by positivity
    linarith
  have b4 : ((16*a+6 : ℕ):ℝ) * y ≤ ∑ i ∈ Finset.range (16*a+6), s (m+i) := by
    refine le_sum_range _ _ _ fun i hi => hy ▸ hr ?_
    have hi' : (i:ℝ) ≤ 16*a+6 := by exact_mod_cast hi.le
    have : (i:ℝ) * h ≤ (16*a+6) * h := mul_le_mul_of_nonneg_right hi' hh1.le
    push_cast
    linarith
  have hyy : y ≤ r (φ₁ + (2*(8*h)*a + (8*h)/2) + 1/10) := by
    refine hy ▸ hr ?_
    push_cast
    linarith
  push_cast at b1 b2 b3 b4
  linarith

/-- Averaging: an earlier short block cannot always drop more than a later longer one. -/
theorem not_all_pos (hρ : Antitone ρ) (hτ : 2 ≤ τ) {a c : ℕ} (hac : a + 1 ≤ c)
    {R Y p ε : ℝ} (hR : 0 < R) (hRY : ρ (Y - 1/10) ≤ R)
    (hp : ρ p ≤ 19/20 * R) (hp' : ∀ u < p, 19/20 * R < ρ u)
    (hW : Y + (2*τ*c - τ/2) + (2*c+3) * (2*τ*a + 3*τ/2) ≤ p)
    (hflat : (1 - ε) * R ≤ ρ (Y + (2*τ*c - τ/2) + (2*τ*a + 3*τ/2)))
    (hκ : ε * (16*a+11) * (2*c+4) < 1/4) :
    ¬ ∀ φ ∈ Icc Y (p - (2*τ*c - τ/2) - (2*τ*a + 3*τ/2) + 1/10),
        ∃ u₁ u₂ u₃ u₄, Near τ a c φ u₁ u₂ u₃ u₄ ∧ 0 < gap ρ u₁ u₂ u₃ u₄ := by
  intro H
  have hac' : (a:ℝ) + 1 ≤ c := by exact_mod_cast hac
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  have hτa : 0 ≤ τ * a := by positivity
  have hτc : τ * a + τ ≤ τ * c := by nlinarith
  obtain ⟨P, hP⟩ : ∃ L, L = 2*τ*c - τ/2 := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = 2*τ*a + 3*τ/2 := ⟨_, rfl⟩
  obtain ⟨φ₁, hφ₁⟩ : ∃ L, L = p - P - L₂ + 1/10 := ⟨_, rfl⟩
  rw [← hP, ← hL₂] at hW hflat H
  rw [← hφ₁] at H
  have hP1 : 2*τ*a + 3*τ/2 ≤ P := by linarith
  have hL3 : 3 ≤ L₂ := by linarith
  have hcL : 0 ≤ c * L₂ := by positivity
  have hYφ : Y ≤ φ₁ := by linarith
  let r : ℝ → ℝ := fun u => max (ρ u) (9/10 * R)
  have hr : Antitone r := fun x y h => max_le_max_right _ (hρ h)
  have hrp : ∀ u < p, r u = ρ u := fun u hu => max_eq_left (by linarith [hp' u hu])
  have hrR : ∀ u, Y - 1/10 ≤ u → r u ≤ R := fun u hu =>
    max_le ((hρ hu).trans hRY) (by linarith)
  have key : ∀ φ ∈ Icc Y φ₁, r (φ + P + 1/10) - r (φ + P + L₂ - 1/10) ≤
      r (φ - 1/10) - r (φ + (2*τ*a + τ/2) + 1/10) := by
    intro φ hφ
    obtain ⟨u₁, u₂, u₃, u₄, ⟨h1, h2, h3, h4⟩, hg⟩ := H φ hφ
    rw [abs_le] at h1 h2 h3 h4
    have hφ1 := hφ.1
    have hφ2 := hφ.2
    have e1 : ρ u₁ ≤ r (φ - 1/10) := (hρ (by linarith)).trans (le_max_left _ _)
    have e2 : r (φ + (2*τ*a + τ/2) + 1/10) ≤ max (ρ u₂) (9/10 * ρ u₁) := by
      rw [hrp _ (by linarith)]
      exact (hρ (by linarith)).trans (le_max_left _ _)
    have e4 : r (φ + P + 1/10) ≤ ρ u₄ := by
      rw [hrp _ (by linarith)]
      exact hρ (by linarith)
    have e3 : max (ρ u₃) (9/10 * ρ u₁) ≤ r (φ + P + L₂ - 1/10) := by
      refine max_le_max (hρ (by linarith)) ?_
      have : ρ u₁ ≤ R := (hρ (by linarith)).trans hRY
      linarith
    unfold gap at hg
    linarith
  have hyR := grid_average (ε := ε) hr hτ a hP1 hYφ (hrR _ le_rfl)
    (by rw [← hL₂]; exact hflat.trans (le_max_left _ _)) (by rw [← hL₂]; exact key)
  obtain ⟨y, hy⟩ : ∃ y, y = r (φ₁ + (2*τ*a + τ/2) + 1/10) := ⟨_, rfl⟩
  rw [← hy] at hyR
  -- blocks of length ℓ going back from p
  obtain ⟨l, hl⟩ : ∃ l, l = L₂ - 2/10 := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by linarith
  have hback : ∀ i : ℕ, i ≤ 2*c+3 → r (p - i*l) ≤ 19/20*R + i*(R - y) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
      exact max_le hp (by linarith)
    | succ i ih =>
      intro hi
      have hi' : (i:ℝ) ≤ 2*c+2 := by exact_mod_cast (Nat.le_of_succ_le_succ hi)
      have hi0 : 0 ≤ (i:ℝ) * l := by positivity
      have hil : (i:ℝ) * l ≤ (2*c+2) * l := mul_le_mul_of_nonneg_right hi' hl0
      have hil' : (i:ℝ) * l + c * (2/10) * 2 ≤ 2 * (c * L₂) + 2 * L₂ := by
        rw [hl] at hil ⊢; linarith
      have hφY : Y ≤ φ₁ - i*l := by
        have : 0 ≤ (c:ℝ) * (2/10) * 2 := by positivity
        linarith
      have := key (φ₁ - i*l) ⟨hφY, by linarith⟩
      have c1 : φ₁ - i*l + P + L₂ - 1/10 = p - i*l := by rw [hφ₁]; ring
      have c2 : φ₁ - i*l + P + 1/10 = p - (i+1)*l := by rw [hφ₁, hl]; ring
      rw [c1, c2] at this
      have c3 : r (φ₁ - i*l - 1/10) ≤ R := hrR _ (by linarith)
      have c4 : y ≤ r (φ₁ - i*l + (2*τ*a + τ/2) + 1/10) := hy ▸ hr (by linarith)
      have hih := ih (by omega)
      push_cast
      linarith
  have hlast := hback (2*c+3) le_rfl
  have hyl : y ≤ r (p - ((2*c+3 : ℕ):ℝ)*l) := by
    refine hy ▸ hr ?_
    push_cast
    have g1 : (2*(c:ℝ)+3) * (3*τ/2 - 2/10) ≤ (2*c+3) * l :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have g2 : 2*(c:ℝ) ≤ τ * c := by nlinarith
    linarith
  push_cast at hlast hyl
  have h1 : R/20 ≤ (2*c+4) * (R - y) := by linarith
  have h2 : (2*(c:ℝ)+4) * (5 * (R - y)) ≤ (2*c+4) * (ε * (16*a+11) * R) :=
    mul_le_mul_of_nonneg_left hyR (by positivity)
  have h3 : ε * (16*a+11) * (2*c+4) * R < 1/4 * R := mul_lt_mul_of_pos_right hκ hR
  linarith


/-- Connected families of solutions over every parameter interval (from Leray--Schauder). -/
def Continua (ρ : ℝ → ℝ) (τ : ℝ) (Sq : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ a c : ℕ, a + 1 ≤ c → ∀ X Z : ℝ, X ≤ Z → ∃ K : Set (ℝ × ℝ × ℝ × ℝ × ℝ), IsPreconnected K ∧
    (∀ φ ∈ Icc X Z, ∃ q ∈ K, q.1 = φ) ∧
    ∀ q ∈ K, q.1 ∈ Icc X Z ∧ Near τ a c q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
      (9/10 * ρ q.2.1 ≤ ρ q.2.2.1 → 9/10 * ρ q.2.1 ≤ ρ q.2.2.2.1 →
        gap ρ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 = 0 → Sq q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

theorem pos_or_neg {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsPreconnected K) {G : E → ℝ}
    (hG : Continuous G) (h0 : ∀ q ∈ K, G q ≠ 0) : (∀ q ∈ K, 0 < G q) ∨ ∀ q ∈ K, G q < 0 := by
  by_contra H
  push Not at H
  obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := H
  obtain ⟨z, hz, hz0⟩ := hK.intermediate_value hx hy hG.continuousOn ⟨hx0, hy0⟩
  exact h0 z hz hz0

theorem continuous_gap (hρ : Continuous ρ) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ × ℝ => gap ρ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold gap; fun_prop

/-- `Y` starts a window of length `W` on which `ρ` drops by a relative amount at most `ε`. -/
def Flat (ρ : ℝ → ℝ) (Y W ε : ℝ) : Prop := (1 - ε) * ρ (Y - 1/10) ≤ ρ (Y + W)

set_option maxHeartbeats 1000000 in
/-- Without squares, the gap is negative somewhere on every slice before a flat window. -/
theorem neg_of_no_square (hc : Continuous ρ) (hρ : Antitone ρ) (hpos : ∀ u, 0 < ρ u)
    (hτ : 2 ≤ τ) {Sq : ℝ → ℝ → ℝ → ℝ → Prop}
    (hK : Continua ρ τ Sq) {a c : ℕ} (hac : a + 1 ≤ c) {X Y W ε Z : ℝ} (hXY : X ≤ Y) (hε0 : 0 ≤ ε)
    (hflat : Flat ρ Y W ε) (hZ : ρ Z ≤ 19/20 * ρ (Y - 1/10))
    (hW : (2*τ*c - τ/2) + (2*c+3) * (2*τ*a + 3*τ/2) ≤ W)
    (hκ : ε * (16*a+11) * (2*c+4) < 1/4)
    (hno : ∀ u₁ ∈ Icc (X - 1/10) (Z + 1/5), ∀ u₂ ∈ Icc (X - 1/10) (Z + 1/5),
      ∀ u₃ ∈ Icc (X - 1/10) (Z + 1/5), ∀ u₄ ∈ Icc (X - 1/10) (Z + 1/5), ¬ Sq u₁ u₂ u₃ u₄)
    (hfalse : ∀ φ ∈ Icc X Y, ∀ u₁ u₂ u₃ u₄, Near τ a c φ u₁ u₂ u₃ u₄ → gap ρ u₁ u₂ u₃ u₄ = 0 →
      9/10 * ρ u₁ ≤ ρ u₂ ∧ 9/10 * ρ u₁ ≤ ρ u₃) :
    ∀ φ ∈ Icc X Y, ∃ u₁ u₂ u₃ u₄, Near τ a c φ u₁ u₂ u₃ u₄ ∧ gap ρ u₁ u₂ u₃ u₄ < 0 := by
  have hac' : (a:ℝ) + 1 ≤ c := by exact_mod_cast hac
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  have hτa : 0 ≤ τ * a := by positivity
  have hτc : τ * a + τ ≤ τ * c := by nlinarith
  obtain ⟨R, hR⟩ : ∃ R, R = ρ (Y - 1/10) := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ hpos _
  have hε1 : ε < 1/20 := by
    have : 44 * ε ≤ ε * (16*a+11) * (2*c+4) := by
      have : (44:ℝ) ≤ (16*a+11) * (2*c+4) := by nlinarith
      nlinarith
    linarith
  -- first point where ρ ≤ 0.95 R
  let A : Set ℝ := {u | ρ u ≤ 19/20 * R}
  have hAc : IsClosed A := isClosed_le hc continuous_const
  have hAlow : ∀ u ∈ A, Y + W ≤ u := by
    intro u hu
    by_contra h
    have h1 := hρ (le_of_not_ge h)
    have h2 : ρ u ≤ 19/20 * R := hu
    unfold Flat at hflat
    rw [← hR] at hflat
    nlinarith
  have hZA : ρ Z ≤ 19/20 * R := by rw [hR]; exact hZ
  have hAne : A.Nonempty := ⟨Z, hZA⟩
  have hAb : BddBelow A := ⟨Y + W, hAlow⟩
  obtain ⟨p, hpdef⟩ : ∃ p, p = sInf A := ⟨_, rfl⟩
  have hpA : p ∈ A := hpdef ▸ hAc.csInf_mem hAne hAb
  have hpW := hAlow p hpA
  have hpZ : p ≤ Z := hpdef ▸ csInf_le hAb hZA
  have hp' : ∀ u < p, 19/20 * R < ρ u := by
    intro u hu
    by_contra h
    have : p ≤ u := hpdef ▸ csInf_le hAb (show u ∈ A from le_of_not_gt h)
    linarith
  have hcL : 0 ≤ c * (2*τ*a + 3*τ/2) := by positivity
  have hflat' : (1 - ε) * R ≤ ρ (Y + (2*τ*c - τ/2) + (2*τ*a + 3*τ/2)) := by
    refine hR ▸ hflat.trans (hρ ?_)
    nlinarith
  have hnot := not_all_pos hρ hτ hac hR0 hR.ge hpA hp' (by linarith) hflat' hκ
  obtain ⟨φ₁, hφ₁⟩ : ∃ L, L = p - (2*τ*c - τ/2) - (2*τ*a + 3*τ/2) + 1/10 := ⟨_, rfl⟩
  rw [← hφ₁] at hnot
  have hYφ : Y ≤ φ₁ := by nlinarith
  obtain ⟨K, hKc, hKs, hKp⟩ := hK a c hac X φ₁ (hXY.trans hYφ)
  have h0 : ∀ q ∈ K, gap ρ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ≠ 0 := by
    intro q hq hg
    obtain ⟨hφ, hN, hS⟩ := hKp q hq
    have hN' := hN
    obtain ⟨h1, h2, h3, h4⟩ := hN
    rw [abs_le] at h1 h2 h3 h4
    have hun : 9/10 * ρ q.2.1 ≤ ρ q.2.2.1 ∧ 9/10 * ρ q.2.1 ≤ ρ q.2.2.2.1 := by
      rcases le_total q.1 Y with hY | hY
      · exact hfalse q.1 ⟨hφ.1, hY⟩ _ _ _ _ hN' hg
      · have r1 : ρ q.2.1 ≤ R := hR ▸ hρ (by linarith)
        have r2 := hp' q.2.2.1 (by linarith [hφ.2])
        have r4 := hp' q.2.2.2.2 (by linarith [hφ.2])
        have s2 : 9/10 * ρ q.2.1 ≤ ρ q.2.2.1 := by linarith
        refine ⟨s2, ?_⟩
        by_contra h
        unfold gap at hg
        rw [max_eq_left s2, max_eq_right (le_of_not_ge h)] at hg
        linarith
    refine hno _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩ (hS hun.1 hun.2 hg)
    all_goals linarith [hφ.1, hφ.2]
  rcases pos_or_neg hKc (continuous_gap hc) h0 with h | h
  · refine absurd (fun φ hφ => ?_) hnot
    obtain ⟨q, hq, rfl⟩ := hKs φ ⟨hXY.trans hφ.1, hφ.2⟩
    exact ⟨_, _, _, _, (hKp q hq).2.1, h q hq⟩
  · intro φ hφ
    obtain ⟨q, hq, rfl⟩ := hKs φ ⟨hφ.1, hφ.2.trans hYφ⟩
    exact ⟨_, _, _, _, (hKp q hq).2.1, h q hq⟩

/-- Consequence for the drops of `ρ`: `S(x;a) ≤ S(x + (c-1) turns; a+2)`. -/
theorem drop_le (hρ : Antitone ρ) (hτ : 2 ≤ τ) {a c : ℕ} {φ : ℝ}
    {u₁ u₂ u₃ u₄ : ℝ} (hN : Near τ a c φ u₁ u₂ u₃ u₄) (hg : gap ρ u₁ u₂ u₃ u₄ < 0)
    (h2 : 9/10 * ρ u₁ ≤ ρ u₂) :
    ρ (φ + 1/10) - ρ (φ + 1/10 + 2*τ*a) ≤
      ρ (φ + 1/10 + 2*τ*(c-1)) - ρ (φ + 1/10 + 2*τ*(c+a+1)) := by
  obtain ⟨k1, k2, k3, k4⟩ := hN
  rw [abs_le] at k1 k2 k3 k4
  have e1 : ρ (φ + 1/10) ≤ ρ u₁ := hρ (by linarith)
  have e2 : ρ u₂ ≤ ρ (φ + 1/10 + 2*τ*a) := hρ (by linarith)
  have e4 : ρ u₄ ≤ ρ (φ + 1/10 + 2*τ*(c-1)) := hρ (by linarith)
  have e3 : ρ (φ + 1/10 + 2*τ*(c+a+1)) ≤ ρ u₃ := hρ (by linarith)
  unfold gap at hg
  rw [max_eq_left h2] at hg
  have := le_max_left (ρ u₃) (9/10 * ρ u₁)
  linarith

/-- Chain: drops that keep growing from block to block must be small to begin with. -/
theorem chain (hρ : Antitone ρ) (hpos : ∀ u, 0 < ρ u) (hτ : 2 ≤ τ) {k : ℕ} {x : ℝ}
    (H : ∀ j < k, ρ (x + 2*τ*(3*k*j)) - ρ (x + 2*τ*(3*k*j + (k+2*j))) ≤
      ρ (x + 2*τ*(3*k*(j+1))) - ρ (x + 2*τ*(3*k*(j+1) + (k+2*(j+1))))) :
    (k+1) * (ρ x - ρ (x + 2*τ*k)) ≤ ρ x := by
  have h1 : ∀ j : ℕ, j ≤ k → ρ x - ρ (x + 2*τ*k) ≤
      ρ (x + 2*τ*(3*k*j)) - ρ (x + 2*τ*(3*k*j + (k+2*j))) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := (ih (by omega)).trans (H j (by omega))
      push_cast
      exact this
  have h2 : ∀ j : ℕ, j ≤ k → (j+1) * (ρ x - ρ (x + 2*τ*k)) ≤
      ρ x - ρ (x + 2*τ*(3*k*j + (k+2*j))) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e1 := ih (by omega)
      have e2 := h1 (j+1) hj
      have hj' : (j:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_succ_le hj)
      have e3 : ρ (x + 2*τ*(3*k*((j+1:ℕ):ℝ))) ≤ ρ (x + 2*τ*(3*k*j + (k+2*j))) := by
        refine hρ ?_
        push_cast
        nlinarith
      push_cast at e2 e3 ⊢
      linarith
  have := h2 k le_rfl
  linarith [hpos (x + 2*τ*(3*k*k + (k+2*k)))]


/-- In a long window on which `ρ` loses at most 10%, some sub-window is `ε`-flat. -/
theorem exists_flat (hpos : ∀ u, 0 < ρ u) {ε w V : ℝ} (hε1 : ε < 1) {M : ℕ}
    (hM : (1 - ε)^M < 9/10) (hV : 9/10 * ρ V ≤ ρ (V + M*w)) :
    ∃ i < M, (1 - ε) * ρ (V + i*w) ≤ ρ (V + (i+1)*w) := by
  by_contra H
  push Not at H
  have : ∀ i : ℕ, i ≤ M → ρ (V + i*w) ≤ (1-ε)^i * ρ V := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := H i (by omega)
      push_cast
      calc ρ (V + (i+1)*w) ≤ (1-ε) * ρ (V + i*w) := h2.le
        _ ≤ (1-ε) * ((1-ε)^i * ρ V) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (1-ε)^(i+1) * ρ V := by ring
  have h1 := this M le_rfl
  have h2 := mul_lt_mul_of_pos_right hM (hpos V)
  linarith

/-- Drops over seven consecutive blocks. -/
theorem seven_blocks (hρ : Antitone ρ) {k : ℕ} {z τ : ℝ} (hτ : 0 ≤ τ)
    (H : ∀ i : ℕ, i < 7 → (k+1) * (ρ (z + 2*τ*(k*i)) - ρ (z + 2*τ*(k*i) + 2*τ*k)) ≤ ρ (z + 2*τ*(k*i))) :
    (k+1) * (ρ z - ρ (z + 14*τ*k)) ≤ 7 * ρ z := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hτk : 0 ≤ τ * k := mul_nonneg hτ hk
  have : ∀ i : ℕ, i ≤ 7 → (k+1) * (ρ z - ρ (z + 2*τ*(k*i))) ≤ i * ρ z := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := H i (by omega)
      have h3 : ρ (z + 2*τ*(k*i)) ≤ ρ z := hρ (by nlinarith [mul_nonneg hτk (Nat.cast_nonneg (α := ℝ) i)])
      have h4 : z + 2*τ*(k*((i+1:ℕ):ℝ)) = z + 2*τ*(k*i) + 2*τ*k := by push_cast; ring
      rw [h4]
      push_cast
      linarith
  have h := this 7 le_rfl
  have e : z + 2*τ*(k*((7:ℕ):ℝ)) = z + 14*τ*k := by push_cast; ring
  rw [e] at h
  exact_mod_cast h

set_option maxHeartbeats 1000000 in
/-- **Analytic core.**  Three events along a monotone arm, in this order: a 10% loss of `ρ = r²` within
`6k+3` turns (at `V`), a long stretch with less than 10% loss (at `Yl`), and later a total loss of 15% (at `Z`).
Then a balanced quadruple between `V - 1` and `Z + 1/5` is a square. -/
theorem coil_core {τ : ℝ} (hτ : 2 ≤ τ) (hτ4 : τ ≤ 4) {k : ℕ} (hk160 : 160 ≤ k) :
    ∃ L > 0, ∀ {ρ : ℝ → ℝ}, Continuous ρ → Antitone ρ → (∀ u, 0 < ρ u) →
      ∀ {Sq : ℝ → ℝ → ℝ → ℝ → Prop}, Continua ρ τ Sq → ∀ {V Yl Z : ℝ},
      ρ (V + 2*τ*(6*k+3)) < 9/10 * ρ V → V ≤ Yl → 9/10 * ρ Yl ≤ ρ (Yl + L) → ρ Z ≤ 17/20 * ρ Yl →
      ∃ u₁ ∈ Icc (V - 1) (Z + 1/5), ∃ u₂ ∈ Icc (V - 1) (Z + 1/5), ∃ u₃ ∈ Icc (V - 1) (Z + 1/5),
        ∃ u₄ ∈ Icc (V - 1) (Z + 1/5), Sq u₁ u₂ u₃ u₄ := by
  have hk : (160:ℝ) ≤ k := by exact_mod_cast hk160
  have hτk : 320 ≤ τ * k := by nlinarith
  have hτk4 : τ * k ≤ 4 * k := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, n = 2*τ*(6*k+3) := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; nlinarith
  -- flatness constants
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/(4*((48*k+12)*(6*k+7))) := ⟨_, rfl⟩
  have hEpos : (0:ℝ) < (48*k+12)*(6*k+7) := by positivity
  have hE1 : (1:ℝ) ≤ (48*k+12)*(6*k+7) := by nlinarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεE : ε * ((48*k+12)*(6*k+7)) = 1/4 := by rw [hε]; field_simp
  have hε1 : ε < 1 := by nlinarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 8*(3*k+1) + (6*k+5)*(24*k+6) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; positivity
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 9/10 by norm_num) (show 1 - ε < 1 by linarith)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2*τ*(3*k*k) + 16*τ*k + 2 := ⟨_, rfl⟩
  have hkk : 0 ≤ τ * (k * k) := by positivity
  have hD0 : 0 ≤ D := by rw [hD]; nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = W + 1 := ⟨_, rfl⟩
  have hMw : 0 ≤ (M:ℝ) * w := by rw [hw]; positivity
  refine ⟨D + M*w + n + 2, by linarith, ?_⟩
  intro ρ hc hρ hpos Sq hK V Yl Z hkV hYlV hYl hZ
  rw [← hn] at hkV
  by_contra hcon0
  have hno : ∀ u₁ ∈ Icc (V - 1) (Z + 1/5), ∀ u₂ ∈ Icc (V - 1) (Z + 1/5),
      ∀ u₃ ∈ Icc (V - 1) (Z + 1/5), ∀ u₄ ∈ Icc (V - 1) (Z + 1/5), ¬ Sq u₁ u₂ u₃ u₄ :=
    fun u₁ h1 u₂ h2 u₃ h3 u₄ h4 h => hcon0 ⟨u₁, h1, u₂, h2, u₃, h3, u₄, h4, h⟩
  have hflatV : 9/10 * ρ (Yl + D) ≤ ρ (Yl + D + M*w) := by
    have h1 : ρ (Yl + D) ≤ ρ Yl := hρ (by linarith)
    have h2 : ρ (Yl + (D + M*w + n + 2)) ≤ ρ (Yl + D + M*w) := hρ (by linarith)
    linarith
  obtain ⟨i, hiM, hi⟩ := exists_flat hpos hε1 hM hflatV
  have hiM' : (i:ℝ) + 1 ≤ M := by exact_mod_cast hiM
  have hiw : 0 ≤ (i:ℝ) * w := by rw [hw]; positivity
  have hiw' : ((i:ℝ) + 1) * w ≤ M * w := mul_le_mul_of_nonneg_right hiM' (by linarith)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Yl + D + i*w + 1/10 := ⟨_, rfl⟩
  have hflat : Flat ρ Y W ε := by
    unfold Flat
    have e : Y - 1/10 = Yl + D + i*w := by rw [hY]; ring
    rw [e]
    exact hi.trans (hρ (by rw [hY, hw]; linarith))
  have hZ' : ρ Z ≤ 19/20 * ρ (Y - 1/10) := by
    have h1 : ρ (Yl + (D + M*w + n + 2)) ≤ ρ (Y - 1/10) := hρ (by rw [hY]; linarith)
    linarith [hpos Yl]
  have hYN : Y + 1 + n ≤ Yl + (D + M*w + n + 2) := by rw [hY]; linarith
  -- the last point before `Yl` where 10% is lost within the next `6k+3` turns
  let B : Set ℝ := {x | x ∈ Icc V Yl ∧ ρ (x + n) < 9/10 * ρ x}
  have hBne : B.Nonempty := ⟨V, ⟨le_rfl, hYlV⟩, hkV⟩
  have hBb : BddAbove B := ⟨Yl, fun x hx => hx.1.2⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = sSup B := ⟨_, rfl⟩
  have hx₀V : V ≤ x₀ := hx₀ ▸ le_csSup hBb ⟨⟨le_rfl, hYlV⟩, hkV⟩
  have hx₀Y : x₀ ≤ Yl := hx₀ ▸ csSup_le hBne fun x hx => hx.1.2
  have hcn : Continuous fun x => ρ (x + n) := hc.comp (continuous_id.add continuous_const)
  have hgood : ∀ x, x₀ < x → x ≤ Y + 1 → 9/10 * ρ x ≤ ρ (x + n) := by
    intro x hx hxY
    rcases le_total x Yl with h | h
    · by_contra hcon
      have : x ≤ x₀ := hx₀ ▸ le_csSup hBb ⟨⟨by linarith, h⟩, lt_of_not_ge hcon⟩
      linarith
    · have h1 : ρ x ≤ ρ Yl := hρ h
      have h2 : ρ (Yl + (D + M*w + n + 2)) ≤ ρ (x + n) := hρ (by linarith)
      linarith
  have hx₀up : ρ (x₀ + n) ≤ 9/10 * ρ x₀ := by
    have hC : IsClosed {x | ρ (x + n) ≤ 9/10 * ρ x} := isClosed_le hcn (continuous_const.mul hc)
    have : x₀ ∈ closure B := hx₀ ▸ csSup_mem_closure hBne hBb
    exact closure_minimal (fun x (hx : x ∈ B) => hx.2.le) hC this
  have hYx : x₀ + D < Y := by rw [hY]; linarith
  have hx₀lo : 9/10 * ρ x₀ ≤ ρ (x₀ + n) := by
    have hC : IsClosed {x | 9/10 * ρ x ≤ ρ (x + n)} := isClosed_le (continuous_const.mul hc) hcn
    have : x₀ ∈ closure (Ioo x₀ (x₀ + 1)) := by
      rw [closure_Ioo (by linarith)]; exact ⟨le_rfl, by linarith⟩
    exact closure_minimal (fun x (hx : x ∈ Ioo x₀ (x₀+1)) => hgood x hx.1 (by linarith [hx.2])) hC this
  -- numerical conditions, uniformly in the block lengths
  have hnum : ∀ a c : ℕ, a ≤ 3*k → c ≤ 3*k+1 →
      (2*τ*c - τ/2) + (2*c+3) * (2*τ*a + 3*τ/2) ≤ W ∧ ε * (16*a+11) * (2*c+4) < 1/4 := by
    intro a c ha hc'
    have ha' : (a:ℝ) ≤ 3*k := by exact_mod_cast ha
    have hc'' : (c:ℝ) ≤ 3*k+1 := by exact_mod_cast hc'
    have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
    have t1 : τ * c ≤ 4 * (3*k+1) := mul_le_mul hτ4 hc'' hc0 (by norm_num)
    have t2 : τ * a ≤ 4 * (3*k) := mul_le_mul hτ4 ha' ha0 (by norm_num)
    constructor
    · have t3 : (2*(c:ℝ)+3) * (2*τ*a + 3*τ/2) ≤ (6*k+5) * (24*k+6) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      rw [hW]; linarith
    · have t4 : (16*(a:ℝ)+11) * (2*c+4) ≤ (48*k+11)*(6*k+6) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have t5 : (48*(k:ℝ)+11)*(6*k+6) < (48*k+12)*(6*k+7) := by nlinarith
      calc ε * (16*a+11) * (2*c+4) = ε * ((16*a+11) * (2*c+4)) := by ring
        _ < ε * ((48*k+12)*(6*k+7)) := mul_lt_mul_of_pos_left (t4.trans_lt t5) hε0
        _ = 1/4 := hεE
  -- beyond `x₀` balanced quadruples are never clamped
  have hunc : ∀ a c : ℕ, a ≤ 3*k → c ≤ 3*k+1 → a + 1 ≤ c → ∀ φ, x₀ + 1/10 < φ → φ ≤ Y →
      ∀ u₁ u₂ u₃ u₄, Near τ a c φ u₁ u₂ u₃ u₄ → 9/10 * ρ u₁ ≤ ρ u₂ ∧ 9/10 * ρ u₁ ≤ ρ u₃ := by
    intro a c ha hc' hac φ hφ hφY u₁ u₂ u₃ u₄ ⟨h1, h2, h3, h4⟩
    have ha' : (a:ℝ) ≤ 3*k := by exact_mod_cast ha
    have hc'' : (c:ℝ) ≤ 3*k+1 := by exact_mod_cast hc'
    have t1 : τ * c ≤ τ * (3*k+1) := mul_le_mul_of_nonneg_left hc'' (by linarith)
    have t2 : τ * a ≤ τ * (3*k) := mul_le_mul_of_nonneg_left ha' (by linarith)
    have t0 : 0 ≤ τ * c := by positivity
    rw [abs_le] at h1 h2 h3 h4
    have h := hgood u₁ (by linarith) (by linarith)
    exact ⟨h.trans (hρ (by rw [hn]; linarith)), h.trans (hρ (by rw [hn]; linarith))⟩
  -- drops grow along the spiral
  have hdrop : ∀ a : ℕ, a ≤ 3*k → ∀ x, x₀ + 2/10 < x → x ≤ Y →
      ρ x - ρ (x + 2*τ*a) ≤ ρ (x + 2*τ*(3*k)) - ρ (x + 2*τ*(3*k+a+2)) := by
    intro a ha x hx hxY
    have hac : a + 1 ≤ 3*k+1 := by omega
    obtain ⟨u₁, u₂, u₃, u₄, hN, hg⟩ := neg_of_no_square hc hρ hpos hτ hK hac
      (X := x - 1/10) (Y := Y) (by linarith) hε0.le hflat hZ' (hnum a _ ha le_rfl).1
      (hnum a _ ha le_rfl).2
      (fun u₁ h1 u₂ h2 u₃ h3 u₄ h4 => hno u₁ ⟨by linarith [h1.1], h1.2⟩ u₂ ⟨by linarith [h2.1], h2.2⟩
        u₃ ⟨by linarith [h3.1], h3.2⟩ u₄ ⟨by linarith [h4.1], h4.2⟩)
      (fun φ hφ u₁ u₂ u₃ u₄ hN _ => hunc a _ ha le_rfl hac φ (by linarith [hφ.1]) hφ.2 _ _ _ _ hN)
      (x - 1/10) ⟨le_rfl, by linarith⟩
    have h := drop_le hρ hτ hN hg (hunc a _ ha le_rfl hac _ (by linarith) (by linarith) _ _ _ _ hN).1
    have e0 : x - 1/10 + 1/10 = x := by ring
    have e1 : x + 2*τ*(((3*k+1:ℕ):ℝ)-1) = x + 2*τ*(3*k) := by push_cast; ring
    have e2 : x + 2*τ*(((3*k+1:ℕ):ℝ)+a+1) = x + 2*τ*(3*k+a+2) := by push_cast; ring
    rwa [e0, e1, e2] at h
  -- hence `ρ` is almost constant right after `x₀`
  obtain ⟨z, hz⟩ : ∃ z, z = x₀ + 3/10 := ⟨_, rfl⟩
  have hblock : ∀ i : ℕ, i < 7 →
      (k+1) * (ρ (z + 2*τ*(k*i)) - ρ (z + 2*τ*(k*i) + 2*τ*k)) ≤ ρ (z + 2*τ*(k*i)) := by
    intro i hi
    have hi' : (i:ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ hi
    have hi0 : 0 ≤ τ * k * i := by positivity
    have hi1 : τ * k * i ≤ τ * k * 6 := mul_le_mul_of_nonneg_left hi' (by positivity)
    refine chain hρ hpos hτ fun j hj => ?_
    have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj.le
    have hj0 : 0 ≤ τ * k * j := by positivity
    have hj1 : τ * k * j ≤ τ * k * k := mul_le_mul_of_nonneg_left hj' (by positivity)
    have h := hdrop (k+2*j) (by omega) (z + 2*τ*(k*i) + 2*τ*(3*k*j)) (by linarith) (by linarith)
    have e1 : z + 2*τ*(k*i) + 2*τ*(3*k*j) + 2*τ*((k+2*j:ℕ):ℝ) = z + 2*τ*(k*i) + 2*τ*(3*k*j + (k+2*j)) := by
      push_cast; ring
    have e2 : z + 2*τ*(k*i) + 2*τ*(3*k*j) + 2*τ*(3*k) = z + 2*τ*(k*i) + 2*τ*(3*k*(j+1)) := by ring
    have e3 : z + 2*τ*(k*i) + 2*τ*(3*k*j) + 2*τ*(3*k+((k+2*j:ℕ):ℝ)+2) =
        z + 2*τ*(k*i) + 2*τ*(3*k*(j+1) + (k+2*(j+1))) := by push_cast; ring
    rwa [e1, e2, e3] at h
  have hseven := seven_blocks hρ (by linarith) hblock
  have hr0 := hpos x₀
  have hznear : ρ z ≤ 944/1000 * ρ x₀ := by
    have h1 : ρ z ≤ ρ x₀ := hρ (by linarith)
    have h2 : ρ (z + 14*τ*k) ≤ ρ (x₀ + n) := hρ (by rw [hz, hn]; linarith)
    by_contra hcon
    have h3 : 44/1000 * ρ x₀ < ρ z - ρ (z + 14*τ*k) := by linarith
    have h4 : 161 * (44/1000 * ρ x₀) ≤ (k+1) * (ρ z - ρ (z + 14*τ*k)) :=
      mul_le_mul (by linarith) h3.le (by positivity) (by positivity)
    linarith
  -- so 10% are lost right at `x₀`, and the shortest blocks see this with the opposite sign
  have hsmall : ∀ φ, x₀ - 1/10 ≤ φ → φ ≤ x₀ + 1/10 → ∀ u₁ u₂ u₃ u₄, Near τ 0 1 φ u₁ u₂ u₃ u₄ →
      ρ u₂ ≤ 944/1000 * ρ x₀ ∧ ρ u₄ ≤ ρ u₂ ∧ ρ u₃ ≤ ρ u₂ ∧ 9/10 * ρ x₀ ≤ ρ u₃ := by
    intro φ h1 h2 u₁ u₂ u₃ u₄ ⟨k1, k2, k3, k4⟩
    rw [abs_le] at k1 k2 k3 k4
    push_cast at k1 k2 k3 k4
    refine ⟨(hρ ?_).trans hznear, hρ ?_, hρ ?_, hx₀lo.trans (hρ ?_)⟩
    · rw [hz]; linarith
    · linarith
    · linarith
    · rw [hn]; linarith
  obtain ⟨u₁, u₂, u₃, u₄, hN, hg⟩ := neg_of_no_square hc hρ hpos hτ hK (a := 0) (c := 1) le_rfl
    (X := x₀ - 1/10) (Y := Y) (by linarith) hε0.le hflat hZ' (hnum 0 1 (by omega) (by omega)).1
    (hnum 0 1 (by omega) (by omega)).2
    (fun u₁ h1 u₂ h2 u₃ h3 u₄ h4 => hno u₁ ⟨by linarith [h1.1], h1.2⟩ u₂ ⟨by linarith [h2.1], h2.2⟩
        u₃ ⟨by linarith [h3.1], h3.2⟩ u₄ ⟨by linarith [h4.1], h4.2⟩)
    (by
      intro φ hφ u₁ u₂ u₃ u₄ hN hg
      rcases lt_or_ge (x₀ + 1/10) φ with h | h
      · exact hunc 0 1 (by omega) (by omega) le_rfl φ h hφ.2 _ _ _ _ hN
      · obtain ⟨s1, s2, s3, s4⟩ := hsmall φ hφ.1 h _ _ _ _ hN
        have p1 := hpos u₁
        unfold gap at hg
        have q2 : 9/10 * ρ u₁ ≤ ρ u₂ := by
          by_contra hcon
          have hcon' := (lt_of_not_ge hcon).le
          rw [max_eq_right hcon', max_eq_right (s3.trans hcon')] at hg
          linarith
        refine ⟨q2, ?_⟩
        by_contra hcon
        rw [max_eq_left q2, max_eq_right (lt_of_not_ge hcon).le] at hg
        linarith)
    (x₀ - 1/10) ⟨le_rfl, by linarith⟩
  obtain ⟨s1, s2, s3, s4⟩ := hsmall _ le_rfl (by linarith) _ _ _ _ hN
  have p1 : ρ x₀ ≤ ρ u₁ := hρ (by have := (abs_le.1 hN.1).2; linarith)
  unfold gap at hg
  have q3 := le_max_left (ρ u₃) (9/10 * ρ u₁)
  have q3' := le_max_right (ρ u₃) (9/10 * ρ u₁)
  rcases max_cases (ρ u₂) (9/10 * ρ u₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hg <;> linarith

/-- The infinite spiral as a special case. -/
theorem spiral_core (hc : Continuous ρ) (hρ : Antitone ρ) (hpos : ∀ u, 0 < ρ u)
    (hlim : Tendsto ρ atTop (𝓝 0)) (hτ : 2 ≤ τ) (hτ4 : τ ≤ 4)
    (hslow : ∀ N U : ℝ, ∃ Y ≥ U, 9/10 * ρ Y ≤ ρ (Y + N))
    {Sq : ℝ → ℝ → ℝ → ℝ → Prop} (hK : Continua ρ τ Sq) (U : ℝ) :
    ∃ u₁ u₂ u₃ u₄, U ≤ u₁ ∧ U ≤ u₂ ∧ U ≤ u₃ ∧ U ≤ u₄ ∧ Sq u₁ u₂ u₃ u₄ := by
  obtain ⟨V, hV⟩ : ∃ V, V = U + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk160, hkV⟩ : ∃ k : ℕ, 160 ≤ k ∧ ρ (V + 2*τ*(6*k+3)) < 9/10 * ρ V := by
    obtain ⟨u₀, hu₀⟩ := eventually_atTop.1
      ((tendsto_order.1 hlim).2 (9/10 * ρ V) (by linarith [hpos V]))
    refine ⟨max 160 ⌈u₀ - V⌉₊, le_max_left _ _, hu₀ _ ?_⟩
    have h1 : u₀ - V ≤ ((max 160 ⌈u₀ - V⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have h2 : (0:ℝ) ≤ ((max 160 ⌈u₀ - V⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨L, -, hL⟩ := coil_core hτ hτ4 hk160
  obtain ⟨Yl, hYlV, hYl⟩ := hslow L V
  obtain ⟨Z, hZ⟩ := ((tendsto_order.1 hlim).2 (17/20 * ρ Yl) (by linarith [hpos Yl])).exists
  obtain ⟨u₁, h1, u₂, h2, u₃, h3, u₄, h4, h⟩ := hL hc hρ hpos hK hkV hYlV hYl hZ.le
  exact ⟨u₁, u₂, u₃, u₄, by linarith [h1.1], by linarith [h2.1], by linarith [h3.1], by linarith [h4.1], h⟩

/-- **Leray--Schauder continuation** (Browder 1960), for maps bounded by `d`: the fixed points of a
continuous family `F(φ, ·)`, `X ≤ φ ≤ Z`, contain a connected set meeting both end slices.
Classical, but not in Mathlib; it is an explicit hypothesis below. -/
def LeraySchauder (d : ℝ) : Prop :=
  ∀ F : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ, Continuous F → (∀ p, ‖F p‖ ≤ d) → ∀ X Z : ℝ, X ≤ Z →
    ∃ K : Set (ℝ × (ℝ × ℝ × ℝ)), IsPreconnected K ∧ (∀ q ∈ K, q.1 ∈ Icc X Z ∧ F q = q.2) ∧
      (∃ q ∈ K, q.1 = X) ∧ ∃ q ∈ K, q.1 = Z

section Geometry
/-! Unit-normalised near-concentric square: given `|v₁|² = 1, |v₂|² = p, |v₃|² = q` with
`p, q ∈ [9/10, 11/10]`, vertices `v_j = i^(j-1) ζ_j` with `ζ_j` close to the positive real axis. -/

noncomputable def ga (q : ℝ) : ℝ := (1 - q)/4
noncomputable def gb (p q : ℝ) : ℝ := (2*p - 1 - q)/4
noncomputable def gS (q : ℝ) : ℝ := (1 + q)/2
noncomputable def gh (p q : ℝ) : ℝ := √((gS q + √(gS q ^ 2 - 4*(ga q ^ 2 + gb p q ^ 2)))/2)
noncomputable def gx (p q : ℝ) : ℝ := ga q / gh p q
noncomputable def gy (p q : ℝ) : ℝ := gb p q / gh p q
noncomputable def ζ₁ (p q : ℝ) : ℂ := ⟨gh p q + gx p q, gy p q⟩
noncomputable def ζ₂ (p q : ℝ) : ℂ := ⟨gh p q + gy p q, -gx p q⟩
noncomputable def ζ₃ (p q : ℝ) : ℂ := ⟨gh p q - gx p q, -gy p q⟩
noncomputable def ζ₄ (p q : ℝ) : ℂ := ⟨gh p q - gy p q, gx p q⟩

variable {p q : ℝ}

theorem geom_bounds (hp : p ∈ Icc (9/10:ℝ) (11/10)) (hq : q ∈ Icc (9/10:ℝ) (11/10)) :
    96/100 ≤ gh p q ∧ |gx p q| ≤ 79/1000 ∧ |gy p q| ≤ 79/1000 ∧
      gh p q ^ 2 + gx p q ^ 2 + gy p q ^ 2 = gS q ∧ gh p q * gx p q = ga q ∧
      gh p q * gy p q = gb p q := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  have ha : -(1/40) ≤ ga q ∧ ga q ≤ 1/40 := by unfold ga; constructor <;> linarith
  have hb : -(3/40) ≤ gb p q ∧ gb p q ≤ 3/40 := by unfold gb; constructor <;> linarith
  have hS : 95/100 ≤ gS q ∧ gS q ≤ 105/100 := by unfold gS; constructor <;> linarith
  have hK : ga q ^ 2 + gb p q ^ 2 ≤ 1/160 := by nlinarith
  have hK0 : 0 ≤ ga q ^ 2 + gb p q ^ 2 := by positivity
  obtain ⟨D, hD⟩ : ∃ D, D = gS q ^ 2 - 4*(ga q ^ 2 + gb p q ^ 2) := ⟨_, rfl⟩
  have hD1 : (93/100:ℝ)^2 ≤ D := by rw [hD]; nlinarith
  have hs : 93/100 ≤ √D := Real.le_sqrt_of_sq_le hD1
  have hsD : √D ^ 2 = D := Real.sq_sqrt (by linarith [sq_nonneg (93/100:ℝ)])
  have hh2 : gh p q ^ 2 = (gS q + √D)/2 := by
    unfold gh; rw [← hD]; exact Real.sq_sqrt (by linarith)
  have hh : 96/100 ≤ gh p q := by
    unfold gh; rw [← hD]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hh0 : 0 < gh p q := by linarith
  have hx : gh p q * gx p q = ga q := by unfold gx; field_simp
  have hy : gh p q * gy p q = gb p q := by unfold gy; field_simp
  refine ⟨hh, ?_, ?_, ?_, hx, hy⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · have h1 : gh p q ^ 2 * (gx p q ^ 2 + gy p q ^ 2) = ga q ^ 2 + gb p q ^ 2 := by
      rw [← hx, ← hy]; ring
    have h2 : gh p q ^ 2 * (gS q - gh p q ^ 2) = ga q ^ 2 + gb p q ^ 2 := by
      rw [hh2]; nlinarith
    have h3 : gh p q ^ 2 * (gx p q ^ 2 + gy p q ^ 2 - (gS q - gh p q ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (by positivity)
    · linarith

theorem arg_small {z : ℂ} (hre : 88/100 ≤ z.re) (him : |z.im| ≤ 79/1000) : |z.arg| ≤ 1/10 := by
  have hz : |z.arg| < Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by linarith))
  by_contra hcon
  have hcon := lt_of_not_ge hcon
  have h1 : Real.sin (1/10) < Real.sin |z.arg| :=
    Real.strictMonoOn_sin ⟨by linarith [Real.two_le_pi], by linarith⟩ ⟨by linarith, hz.le⟩ hcon
  have h2 : |Real.sin z.arg| = Real.sin |z.arg| := by
    rcases abs_cases z.arg with ⟨h, h0⟩ | ⟨h, h0⟩ <;> rw [h] at hz ⊢
    · exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
    · rw [Real.sin_neg]
      exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le (by linarith [Real.pi_pos]))
  have h3 := (abs_le.1 (Real.sin_bound (x := 1/10) (by rw [abs_of_pos] <;> norm_num))).1
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/10)] at h3
  have hn : 88/100 ≤ ‖z‖ := hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  rw [← h2, Complex.sin_arg, abs_div, abs_norm, lt_div_iff₀ (by linarith)] at h1
  nlinarith

theorem ζ_bounds (hp : p ∈ Icc (9/10:ℝ) (11/10)) (hq : q ∈ Icc (9/10:ℝ) (11/10)) :
    (88/100 ≤ (ζ₁ p q).re ∧ |(ζ₁ p q).im| ≤ 79/1000) ∧ (88/100 ≤ (ζ₂ p q).re ∧ |(ζ₂ p q).im| ≤ 79/1000) ∧
    (88/100 ≤ (ζ₃ p q).re ∧ |(ζ₃ p q).im| ≤ 79/1000) ∧ (88/100 ≤ (ζ₄ p q).re ∧ |(ζ₄ p q).im| ≤ 79/1000) := by
  obtain ⟨h, hx, hy, -⟩ := geom_bounds hp hq
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  simp only [ζ₁, ζ₂, ζ₃, ζ₄, abs_neg]
  refine ⟨⟨?_, hy⟩, ⟨?_, hx⟩, ⟨?_, hy⟩, ⟨?_, hx⟩⟩ <;> linarith

theorem ζ_norm (hp : p ∈ Icc (9/10:ℝ) (11/10)) (hq : q ∈ Icc (9/10:ℝ) (11/10)) :
    ‖ζ₁ p q‖^2 = 1 ∧ ‖ζ₂ p q‖^2 = p ∧ ‖ζ₃ p q‖^2 = q ∧ ‖ζ₄ p q‖^2 = 1 - p + q := by
  obtain ⟨h, -, -, h1, h2, h3⟩ := geom_bounds hp hq
  simp only [Complex.sq_norm, Complex.normSq_apply, ζ₁, ζ₂, ζ₃, ζ₄]
  unfold gS at h1; unfold ga at h2; unfold gb at h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Clamp to `[9/10, 11/10]`. -/
noncomputable def cl (t : ℝ) : ℝ := min (11/10) (max (9/10) t)
theorem cl_mem (t : ℝ) : cl t ∈ Icc (9/10:ℝ) (11/10) :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
theorem continuous_cl : Continuous cl := by unfold cl; fun_prop
theorem cl_eq {t : ℝ} (h1 : 9/10 ≤ t) (h2 : t ≤ 11/10) : cl t = t := by
  unfold cl; rw [max_eq_right h1, min_eq_right h2]

noncomputable def δ (ζ : ℝ → ℝ → ℂ) (s : ℝ × ℝ) : ℝ := (ζ (cl s.1) (cl s.2)).arg

theorem continuous_gh : Continuous fun s : ℝ × ℝ => gh (cl s.1) (cl s.2) := by
  have := continuous_cl
  unfold gh gS ga gb
  fun_prop

theorem gh_ne (s : ℝ × ℝ) : gh (cl s.1) (cl s.2) ≠ 0 := by
  have := (geom_bounds (cl_mem s.1) (cl_mem s.2)).1
  linarith

theorem continuous_gx : Continuous fun s : ℝ × ℝ => gx (cl s.1) (cl s.2) := by
  have := continuous_cl
  unfold gx
  have h : Continuous fun s : ℝ × ℝ => ga (cl s.2) := by unfold ga; fun_prop
  exact h.div continuous_gh gh_ne

theorem continuous_gy : Continuous fun s : ℝ × ℝ => gy (cl s.1) (cl s.2) := by
  have := continuous_cl
  unfold gy
  have h : Continuous fun s : ℝ × ℝ => gb (cl s.1) (cl s.2) := by unfold gb; fun_prop
  exact h.div continuous_gh gh_ne

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

theorem δ_cont_of {ζ : ℝ → ℝ → ℂ} (h1 : Continuous fun s : ℝ × ℝ => ζ (cl s.1) (cl s.2))
    (h2 : ∀ s : ℝ × ℝ, 88/100 ≤ (ζ (cl s.1) (cl s.2)).re) : Continuous (δ ζ) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact (Complex.continuousAt_arg (Or.inl (by linarith [h2 s]))).comp h1.continuousAt

theorem δ_cont : Continuous (δ ζ₁) ∧ Continuous (δ ζ₂) ∧ Continuous (δ ζ₃) ∧ Continuous (δ ζ₄) := by
  have hh := continuous_gh
  have hx := continuous_gx
  have hy := continuous_gy
  have hb := fun s : ℝ × ℝ => ζ_bounds (cl_mem s.1) (cl_mem s.2)
  exact ⟨δ_cont_of (continuous_mk (hh.add hx) hy) fun s => (hb s).1.1,
    δ_cont_of (continuous_mk (hh.add hy) hx.neg) fun s => (hb s).2.1.1,
    δ_cont_of (continuous_mk (hh.sub hx) hy.neg) fun s => (hb s).2.2.1.1,
    δ_cont_of (continuous_mk (hh.sub hy) hx) fun s => (hb s).2.2.2.1⟩

theorem δ_small (s : ℝ × ℝ) : |δ ζ₁ s| ≤ 1/10 ∧ |δ ζ₂ s| ≤ 1/10 ∧ |δ ζ₃ s| ≤ 1/10 ∧ |δ ζ₄ s| ≤ 1/10 := by
  obtain ⟨h1, h2, h3, h4⟩ := ζ_bounds (cl_mem s.1) (cl_mem s.2)
  exact ⟨arg_small h1.1 h1.2, arg_small h2.1 h2.2, arg_small h3.1 h3.2, arg_small h4.1 h4.2⟩
end Geometry

open Complex (I)

/-- The point with polar coordinates `(r, u)`. -/
noncomputable def polar (r u : ℝ) : Plane := (r * Real.cos u, r * Real.sin u)

theorem polar_eq (r u : ℝ) :
    polar r u = (((r:ℂ) * Complex.exp (u * I)).re, ((r:ℂ) * Complex.exp (u * I)).im) := by
  simp [polar, Complex.exp_re, Complex.exp_im]

theorem square_of_complex {A B C D w : ℂ} (hw : w ≠ 0) (hB : B = A + w) (hC : C = A + w + I * w)
    (hD : D = A + I * w) : IsSquare4 (A.re, A.im) (B.re, B.im) (C.re, C.im) (D.re, D.im) := by
  refine ⟨w.re, w.im, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hw (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  · simp [hB]
  · simp [hC]; ring
  · simp [hD]; ring

theorem exp2 (φ d : ℝ) (a : ℕ) :
    Complex.exp (((φ + (2*Real.pi*a + Real.pi/2) + d : ℝ) : ℂ) * I) = Complex.exp (φ*I) * I * Complex.exp (d*I) := by
  have : (((φ + (2*Real.pi*a + Real.pi/2) + d : ℝ) : ℂ) * I) =
      φ*I + a*(2*Real.pi*I) + Real.pi/2*I + d*I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I,
    Complex.exp_pi_div_two_mul_I, mul_one]

theorem exp3 (φ d : ℝ) (a c : ℕ) :
    Complex.exp (((φ + (2*Real.pi*(a+c) + Real.pi) + d : ℝ) : ℂ) * I) = -Complex.exp (φ*I) * Complex.exp (d*I) := by
  have : (((φ + (2*Real.pi*(a+c) + Real.pi) + d : ℝ) : ℂ) * I) =
      φ*I + ((a+c:ℕ):ℂ)*(2*Real.pi*I) + Real.pi*I + d*I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I]
  ring

theorem exp4 (φ d : ℝ) (c : ℕ) :
    Complex.exp (((φ + (2*Real.pi*c - Real.pi/2) + d : ℝ) : ℂ) * I) = -Complex.exp (φ*I) * I * Complex.exp (d*I) := by
  have : (((φ + (2*Real.pi*c - Real.pi/2) + d : ℝ) : ℂ) * I) =
      φ*I + (c:ℂ)*(2*Real.pi*I) + -Real.pi/2*I + d*I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I,
    Complex.exp_neg_pi_div_two_mul_I]
  ring

/-- Four points of a spiral whose angles and radii match a near-concentric square form a square. -/
theorem polar_square {φ p q r₁ r₂ r₃ r₄ d₁ d₂ d₃ d₄ : ℝ} {a c : ℕ}
    (hp : p ∈ Icc (9/10:ℝ) (11/10)) (hq : q ∈ Icc (9/10:ℝ) (11/10)) (h1 : 0 < r₁) (h2 : 0 < r₂) (h3 : 0 < r₃)
    (h4 : 0 < r₄) (e2 : r₂^2 = p * r₁^2) (e3 : r₃^2 = q * r₁^2) (e4 : r₄^2 = (1 - p + q) * r₁^2)
    (hd1 : d₁ = (ζ₁ p q).arg) (hd2 : d₂ = (ζ₂ p q).arg) (hd3 : d₃ = (ζ₃ p q).arg)
    (hd4 : d₄ = (ζ₄ p q).arg) :
    IsSquare4 (polar r₁ (φ + d₁)) (polar r₂ (φ + (2*Real.pi*a + Real.pi/2) + d₂))
      (polar r₃ (φ + (2*Real.pi*(a+c) + Real.pi) + d₃)) (polar r₄ (φ + (2*Real.pi*c - Real.pi/2) + d₄)) := by
  obtain ⟨n1, n2, n3, n4⟩ := ζ_norm hp hq
  have hh := (geom_bounds hp hq).1
  have key : ∀ (r : ℝ) (ζ : ℂ), 0 < r → r^2 = ‖ζ‖^2 * r₁^2 → (r:ℂ) * Complex.exp (ζ.arg * I) = r₁ * ζ := by
    intro r ζ hr he
    have : r = ‖ζ‖ * r₁ := by
      have : r^2 = (‖ζ‖ * r₁)^2 := by rw [he]; ring
      exact (pow_left_inj₀ hr.le (by positivity) two_ne_zero).1 this
    rw [this]
    push_cast
    calc (‖ζ‖:ℂ) * r₁ * Complex.exp (ζ.arg * I) = r₁ * (‖ζ‖ * Complex.exp (ζ.arg * I)) := by ring
      _ = r₁ * ζ := by rw [Complex.norm_mul_exp_arg_mul_I]
  have k1 := key r₁ (ζ₁ p q) h1 (by rw [n1]; ring)
  have k2 := key r₂ (ζ₂ p q) h2 (by rw [n2, e2])
  have k3 := key r₃ (ζ₃ p q) h3 (by rw [n3, e3])
  have k4 := key r₄ (ζ₄ p q) h4 (by rw [n4, e4])
  rw [← hd1] at k1; rw [← hd2] at k2; rw [← hd3] at k3; rw [← hd4] at k4
  rw [polar_eq, polar_eq, polar_eq, polar_eq, exp2, exp3, exp4]
  have hA : (r₁:ℂ) * Complex.exp (((φ + d₁ : ℝ):ℂ) * I) = Complex.exp (φ*I) * (r₁ * ζ₁ p q) := by
    rw [← k1]
    have : (((φ + d₁ : ℝ):ℂ) * I) = φ*I + d₁*I := by push_cast; ring
    rw [this, Complex.exp_add]; ring
  have hB : (r₂:ℂ) * (Complex.exp (φ*I) * I * Complex.exp (d₂*I)) = Complex.exp (φ*I) * (I * (r₁ * ζ₂ p q)) := by
    rw [← k2]; ring
  have hC : (r₃:ℂ) * (-Complex.exp (φ*I) * Complex.exp (d₃*I)) = Complex.exp (φ*I) * (-(r₁ * ζ₃ p q)) := by
    rw [← k3]; ring
  have hD : (r₄:ℂ) * (-Complex.exp (φ*I) * I * Complex.exp (d₄*I)) = Complex.exp (φ*I) * (-(I * (r₁ * ζ₄ p q))) := by
    rw [← k4]; ring
  rw [hA, hB, hC, hD]
  have hz1 : ζ₁ p q = gh p q + gx p q + gy p q * I := by
    apply Complex.ext <;> simp [ζ₁]
  have hz2 : ζ₂ p q = gh p q + gy p q - gx p q * I := by
    apply Complex.ext <;> simp [ζ₂]
  have hz3 : ζ₃ p q = gh p q - gx p q - gy p q * I := by
    apply Complex.ext <;> simp [ζ₃]
  have hz4 : ζ₄ p q = gh p q - gy p q + gx p q * I := by
    apply Complex.ext <;> simp [ζ₄]
  have hI := Complex.I_sq
  refine square_of_complex (w := Complex.exp (φ*I) * (r₁ * (gh p q * (I - 1)))) ?_ ?_ ?_ ?_
  · refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by exact_mod_cast h1.ne')
      (mul_ne_zero ?_ ?_))
    · have : gh p q ≠ 0 := by linarith
      exact_mod_cast this
    · intro h
      have := congrArg Complex.re h
      simp at this
  · rw [hz1, hz2]; linear_combination (-(Complex.exp (φ*I) * r₁ * gx p q)) * hI
  · rw [hz1, hz3]; linear_combination (-(Complex.exp (φ*I) * r₁ * gh p q)) * hI
  · rw [hz1, hz4]; linear_combination (-(Complex.exp (φ*I) * r₁ * (gh p q + gx p q))) * hI

/-- Leray--Schauder continuation produces the connected families needed by `spiral_core`. -/
theorem continua_of_leraySchauder (hLS : LeraySchauder (1/10)) {r : ℝ → ℝ} (hc : Continuous r)
    (hr : Antitone r) (hpos : ∀ u, 0 < r u) :
    Continua (fun u => r u ^ 2) Real.pi
      fun u₁ u₂ u₃ u₄ => IsSquare4 (polar (r u₁) u₁) (polar (r u₂) u₂) (polar (r u₃) u₃) (polar (r u₄) u₄) := by
  intro a c hac X Z hXZ
  have hac' : (a:ℝ) + 1 ≤ c := by exact_mod_cast hac
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hπ := Real.two_le_pi
  have hπa : 0 ≤ Real.pi * a := by positivity
  have hπc : Real.pi * a + Real.pi ≤ Real.pi * c := by nlinarith
  have hρa : ∀ x y, x ≤ y → r y ^ 2 ≤ r x ^ 2 := fun x y h =>
    pow_le_pow_left₀ (hpos y).le (hr h) 2
  let s : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ := fun x =>
    (r (x.1 + (2*Real.pi*a + Real.pi/2) + x.2.2.1) ^ 2 / r (x.1 + x.2.1) ^ 2,
      r (x.1 + (2*Real.pi*(a+c) + Real.pi) + x.2.2.2) ^ 2 / r (x.1 + x.2.1) ^ 2)
  have hq : ∀ f g : ℝ × (ℝ × ℝ × ℝ) → ℝ, Continuous f → Continuous g →
      Continuous fun x => r (f x) ^ 2 / r (g x) ^ 2 := fun f g hf hg =>
    ((hc.comp hf).pow 2).div ((hc.comp hg).pow 2) fun x => (pow_pos (hpos _) 2).ne'
  have hs : Continuous s := (hq _ _ (by fun_prop) (by fun_prop)).prodMk (hq _ _ (by fun_prop) (by fun_prop))
  obtain ⟨c1, c2, c3, c4⟩ := δ_cont
  let F : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun x => (δ ζ₁ (s x), δ ζ₂ (s x), δ ζ₃ (s x))
  have hF : Continuous F := (c1.comp hs).prodMk ((c2.comp hs).prodMk (c3.comp hs))
  have hFb : ∀ x, ‖F x‖ ≤ 1/10 := fun x => by
    obtain ⟨b1, b2, b3, -⟩ := δ_small (s x)
    exact max_le b1 (max_le b2 b3)
  obtain ⟨K, hK, hKF, ⟨x₀, hx₀, hx₀X⟩, ⟨x₁, hx₁, hx₁Z⟩⟩ := hLS F hF hFb X Z hXZ
  let g : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ × ℝ × ℝ := fun x =>
    (x.1, x.1 + x.2.1, x.1 + (2*Real.pi*a + Real.pi/2) + x.2.2.1,
      x.1 + (2*Real.pi*(a+c) + Real.pi) + x.2.2.2, x.1 + (2*Real.pi*c - Real.pi/2) + δ ζ₄ (s x))
  have hg : Continuous g := by
    have := c4.comp hs
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop)
      (Continuous.prodMk (by fun_prop) ?_)))
    exact (continuous_fst.add continuous_const).add this
  refine ⟨g '' K, hK.image g hg.continuousOn, ?_, ?_⟩
  · intro φ hφ
    have h1 := (hK.image Prod.fst continuous_fst.continuousOn).Icc_subset ⟨x₀, hx₀, hx₀X⟩ ⟨x₁, hx₁, hx₁Z⟩
    obtain ⟨x, hx, hxφ⟩ := h1 hφ
    exact ⟨g x, ⟨x, hx, rfl⟩, hxφ⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxI, hxF⟩ := hKF x hx
    have f1 : x.2.1 = δ ζ₁ (s x) := (congrArg Prod.fst hxF).symm
    have f2 : x.2.2.1 = δ ζ₂ (s x) := (congrArg (fun z => z.2.1) hxF).symm
    have f3 : x.2.2.2 = δ ζ₃ (s x) := (congrArg (fun z => z.2.2) hxF).symm
    obtain ⟨b1, b2, b3, b4⟩ := δ_small (s x)
    refine ⟨hxI, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [g, f1] using b1
    · have : x.1 + (2*Real.pi*a + Real.pi/2) + x.2.2.1 - x.1 - (2*Real.pi*a + Real.pi/2) = δ ζ₂ (s x) := by
        rw [f2]; ring
      simpa only [g, this] using b2
    · have : x.1 + (2*Real.pi*(a+c) + Real.pi) + x.2.2.2 - x.1 - (2*Real.pi*(a+c) + Real.pi) = δ ζ₃ (s x) := by
        rw [f3]; ring
      simpa only [g, this] using b3
    · have : x.1 + (2*Real.pi*c - Real.pi/2) + δ ζ₄ (s x) - x.1 - (2*Real.pi*c - Real.pi/2) = δ ζ₄ (s x) := by
        ring
      simpa only [g, this] using b4
    · intro h2 h3 h0
      simp only [g] at h2 h3 h0 ⊢
      have b1' := abs_le.1 b1
      have b2' := abs_le.1 b2
      have b3' := abs_le.1 b3
      have p1 := pow_pos (hpos (x.1 + x.2.1)) 2
      have m2 := hρa (x.1 + x.2.1) (x.1 + (2*Real.pi*a + Real.pi/2) + x.2.2.1) (by rw [f1, f2]; linarith)
      have m3 := hρa (x.1 + x.2.1) (x.1 + (2*Real.pi*(a+c) + Real.pi) + x.2.2.2) (by rw [f1, f3]; linarith)
      have q2 : cl (s x).1 = (s x).1 := cl_eq ((le_div_iff₀ p1).2 h2) (((div_le_one p1).2 m2).trans (by norm_num))
      have q3 : cl (s x).2 = (s x).2 := cl_eq ((le_div_iff₀ p1).2 h3) (((div_le_one p1).2 m3).trans (by norm_num))
      have r2 : (s x).1 * r (x.1 + x.2.1) ^ 2 = r (x.1 + (2*Real.pi*a + Real.pi/2) + x.2.2.1) ^ 2 :=
        div_mul_cancel₀ _ p1.ne'
      have r3 : (s x).2 * r (x.1 + x.2.1) ^ 2 = r (x.1 + (2*Real.pi*(a+c) + Real.pi) + x.2.2.2) ^ 2 :=
        div_mul_cancel₀ _ p1.ne'
      unfold gap at h0
      rw [max_eq_left h2, max_eq_left h3] at h0
      refine polar_square (φ := x.1) (a := a) (c := c) (cl_mem (s x).1) (cl_mem (s x).2) (hpos _) (hpos _)
        (hpos _) (hpos _) ?_ ?_ ?_ f1 f2 f3 rfl
      · rw [q2, r2]
      · rw [q3, r3]
      · rw [q2, q3]; linarith

/-- **Spiral theorem.**  Let `r : [u₀, ∞) → (0, ∞)` be continuous, nonincreasing and tend to `0`, and
suppose `r²` does not decay uniformly exponentially: for every length `N` there are arbitrarily
large `Y` with `r(Y+N)² ≥ 0.9 r(Y)²`.  Then the spiral arm `u ↦ r(u) e^{iu}` contains the vertices
of non-degenerate squares arbitrarily close to its centre. -/
theorem spiral_inscribes (hLS : LeraySchauder (1/10)) {r : ℝ → ℝ} {u₀ : ℝ}
    (hc : ContinuousOn r (Ici u₀)) (hr : AntitoneOn r (Ici u₀)) (hpos : ∀ u ≥ u₀, 0 < r u)
    (hlim : Tendsto r atTop (𝓝 0))
    (hslow : ∀ N U : ℝ, ∃ Y ≥ U, 9/10 * r Y ^ 2 ≤ r (Y + N) ^ 2) (U : ℝ) :
    ∃ u₁ u₂ u₃ u₄, U ≤ u₁ ∧ U ≤ u₂ ∧ U ≤ u₃ ∧ U ≤ u₄ ∧
      IsSquare4 (polar (r u₁) u₁) (polar (r u₂) u₂) (polar (r u₃) u₃) (polar (r u₄) u₄) := by
  let R : ℝ → ℝ := fun u => r (max u u₀)
  have hRr : ∀ u ≥ u₀, R u = r u := fun u hu => by simp only [R]; rw [max_eq_left hu]
  have hRc : Continuous R := hc.comp_continuous (by fun_prop) fun u => mem_Ici.2 (le_max_right _ _)
  have hRa : Antitone R := fun x y h => hr (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right _ h)
  have hRp : ∀ u, 0 < R u := fun u => hpos _ (le_max_right _ _)
  have hRl : Tendsto R atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop u₀] with u hu
    exact (hRr u hu).symm
  obtain ⟨u₁, u₂, u₃, u₄, h1, h2, h3, h4, hS⟩ := spiral_core (ρ := fun u => R u ^ 2) (τ := Real.pi)
    (hRc.pow 2) (fun x y h => pow_le_pow_left₀ (hRp y).le (hRa h) 2) (fun u => pow_pos (hRp u) 2)
    (by simpa using hRl.pow 2) Real.two_le_pi Real.pi_le_four
    (fun N V => by
      obtain ⟨Y, hY, h⟩ := hslow (max N 0) (max V u₀)
      have hY0 := (le_max_right V u₀).trans hY
      refine ⟨Y, (le_max_left _ _).trans hY, ?_⟩
      have e : R (Y + max N 0) ≤ R (Y + N) := hRa (by linarith [le_max_left N 0])
      have e' := pow_le_pow_left₀ (hRp _).le e 2
      rw [hRr (Y + max N 0) (by linarith [le_max_right N 0])] at e'
      rw [hRr Y hY0]
      exact h.trans e')
    (continua_of_leraySchauder hLS hRc hRa hRp) (max U u₀)
  have g : ∀ u, max U u₀ ≤ u → U ≤ u ∧ R u = r u := fun u hu =>
    ⟨(le_max_left _ _).trans hu, hRr u ((le_max_right _ _).trans hu)⟩
  rw [(g u₁ h1).2, (g u₂ h2).2, (g u₃ h3).2, (g u₄ h4).2] at hS
  exact ⟨u₁, u₂, u₃, u₄, (g u₁ h1).1, (g u₂ h2).1, (g u₃ h3).1, (g u₄ h4).1, hS⟩

/-- **Finite coils.**  For `k ≥ 160` there is `L` such that every monotone arm which first loses 10% of `r²`
within `6k+3` turns, later loses less than 10% over an angle `L`, and still later loses 15%, contains
the vertices of a square.  Each of the three conditions is needed. -/
theorem coil_inscribes (hLS : LeraySchauder (1/10)) {k : ℕ} (hk : 160 ≤ k) :
    ∃ L > 0, ∀ {r : ℝ → ℝ} {a b : ℝ}, a ≤ b → ContinuousOn r (Icc a b) → AntitoneOn r (Icc a b) →
      (∀ u ∈ Icc a b, 0 < r u) → ∀ {V Y Z : ℝ}, a ≤ V - 1 → V ≤ Y → Y + L ≤ b → Z + 1/5 ≤ b →
      V + 2*Real.pi*(6*k+3) ≤ b → a ≤ Z →
      r (V + 2*Real.pi*(6*k+3)) ^ 2 < 9/10 * r V ^ 2 → 9/10 * r Y ^ 2 ≤ r (Y + L) ^ 2 →
      r Z ^ 2 ≤ 17/20 * r Y ^ 2 →
      ∃ u₁ ∈ Icc a b, ∃ u₂ ∈ Icc a b, ∃ u₃ ∈ Icc a b, ∃ u₄ ∈ Icc a b,
        IsSquare4 (polar (r u₁) u₁) (polar (r u₂) u₂) (polar (r u₃) u₃) (polar (r u₄) u₄) := by
  obtain ⟨L, hL0, hL⟩ := coil_core Real.two_le_pi Real.pi_le_four hk
  refine ⟨L, hL0, ?_⟩
  intro r a b hab hc hr hpos V Y Z haV hVY hYb hZb hVb haZ h1 h2 h3
  let R : ℝ → ℝ := fun u => r (max a (min u b))
  have hmem : ∀ u, max a (min u b) ∈ Icc a b := fun u =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hRr : ∀ u ∈ Icc a b, R u = r u := fun u hu => by
    simp only [R]; rw [min_eq_left hu.2, max_eq_right hu.1]
  have hRc : Continuous R := hc.comp_continuous (by fun_prop) hmem
  have hRa : Antitone R := fun x y h =>
    hr (hmem _) (hmem _) (max_le_max_left _ (min_le_min_right _ h))
  have hRp : ∀ u, 0 < R u := fun u => hpos _ (hmem u)
  have hn0 : (0:ℝ) ≤ 2*Real.pi*(6*k+3) := by positivity
  obtain ⟨u₁, m1, u₂, m2, u₃, m3, u₄, m4, hS⟩ := hL (ρ := fun u => R u ^ 2) (hRc.pow 2)
    (fun x y h => pow_le_pow_left₀ (hRp y).le (hRa h) 2) (fun u => pow_pos (hRp u) 2)
    (continua_of_leraySchauder hLS hRc hRa hRp) (V := V) (Yl := Y) (Z := Z)
    (by
      show R _ ^ 2 < 9/10 * R _ ^ 2
      rw [hRr _ ⟨by linarith, hVb⟩, hRr V ⟨by linarith, by linarith⟩]; exact h1)
    hVY
    (by
      show 9/10 * R _ ^ 2 ≤ R _ ^ 2
      rw [hRr Y ⟨by linarith, by linarith⟩, hRr _ ⟨by linarith, hYb⟩]; exact h2)
    (by
      show R _ ^ 2 ≤ 17/20 * R _ ^ 2
      rw [hRr Y ⟨by linarith, by linarith⟩, hRr Z ⟨haZ, by linarith⟩]; exact h3)
  have g : ∀ u ∈ Icc (V - 1) (Z + 1/5), u ∈ Icc a b := fun u hu => ⟨haV.trans hu.1, hu.2.trans hZb⟩
  rw [hRr _ (g _ m1), hRr _ (g _ m2), hRr _ (g _ m3), hRr _ (g _ m4)] at hS
  exact ⟨u₁, g _ m1, u₂, g _ m2, u₃, g _ m3, u₄, g _ m4, hS⟩

/-- Any set, in particular the image of any Jordan curve, that contains such a spiral arm
(up to translation) inscribes a square. -/
theorem inscribes_of_spiral (hLS : LeraySchauder (1/10)) {S : Set Plane} {c : Plane} {r : ℝ → ℝ} {u₀ : ℝ}
    (hc : ContinuousOn r (Ici u₀)) (hr : AntitoneOn r (Ici u₀)) (hpos : ∀ u ≥ u₀, 0 < r u)
    (hlim : Tendsto r atTop (𝓝 0))
    (hslow : ∀ N U : ℝ, ∃ Y ≥ U, 9/10 * r Y ^ 2 ≤ r (Y + N) ^ 2)
    (hS : ∀ u ≥ u₀, c + polar (r u) u ∈ S) : InscribesSquare S := by
  obtain ⟨u₁, u₂, u₃, u₄, h1, h2, h3, h4, a, b, hab, hB, hC, hD⟩ :=
    spiral_inscribes hLS hc hr hpos hlim hslow u₀
  refine ⟨_, hS u₁ h1, _, hS u₂ h2, _, hS u₃ h3, _, hS u₄ h4, a, b, hab, ?_, ?_, ?_⟩
  · rw [hB]; ext <;> simp <;> ring
  · rw [hC]; ext <;> simp <;> ring
  · rw [hD]; ext <;> simp <;> ring

/-- **Dichotomy.**  A monotone spiral arm loses a fixed proportion of its radius over a fixed number
of turns, uniformly (so that it is rectifiable), or it inscribes squares arbitrarily close to its centre. -/
theorem spiral_dichotomy (hLS : LeraySchauder (1/10)) {r : ℝ → ℝ} {u₀ : ℝ}
    (hc : ContinuousOn r (Ici u₀)) (hr : AntitoneOn r (Ici u₀)) (hpos : ∀ u ≥ u₀, 0 < r u)
    (hlim : Tendsto r atTop (𝓝 0)) :
    (∃ N U : ℝ, ∀ Y ≥ U, r (Y + N) ^ 2 < 9/10 * r Y ^ 2) ∨
    ∀ U, ∃ u₁ u₂ u₃ u₄, U ≤ u₁ ∧ U ≤ u₂ ∧ U ≤ u₃ ∧ U ≤ u₄ ∧
      IsSquare4 (polar (r u₁) u₁) (polar (r u₂) u₂) (polar (r u₃) u₃) (polar (r u₄) u₄) := by
  by_cases h : ∃ N U : ℝ, ∀ Y ≥ U, r (Y + N) ^ 2 < 9/10 * r Y ^ 2
  · exact Or.inl h
  · push Not at h
    exact Or.inr (spiral_inscribes hLS hc hr hpos hlim h)

/-- For a square with centre `z` and half diagonal `m` the products of opposite vertices are `z² ∓ m²`.  If they are
real multiples of each other, then two opposite vertices have equal modulus. -/
theorem square_products {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ p q s t : ℝ} (hst : t + s ≠ 0 ∨ s - t ≠ 0)
    (b1 : x₂ = x₁ + p) (b2 : y₂ = y₁ + q) (c1 : x₃ = x₁ + p - q) (c2 : y₃ = y₁ + q + p)
    (d1 : x₄ = x₁ - q) (d2 : y₄ = y₁ + p)
    (hre : s * (x₁*x₃ - y₁*y₃) = t * (x₂*x₄ - y₂*y₄))
    (him : s * (x₁*y₃ + y₁*x₃) = t * (x₂*y₄ + y₂*x₄)) :
    x₁^2 + y₁^2 = x₃^2 + y₃^2 ∨ x₂^2 + y₂^2 = x₄^2 + y₄^2 := by
  obtain ⟨X, hX⟩ : ∃ X, X = x₁ + (p-q)/2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ X, X = y₁ + (p+q)/2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ X, X = -((p-q)/2) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ X, X = -((p+q)/2) := ⟨_, rfl⟩
  have a1 : x₁ = X + m := by rw [hX, hm]; ring
  have a2 : y₁ = Y + n := by rw [hY, hn]; ring
  have a3 : x₃ = X - m := by rw [c1, hX, hm]; ring
  have a4 : y₃ = Y - n := by rw [c2, hY, hn]; ring
  have a5 : x₂ = X - n := by rw [b1, hX, hn]; ring
  have a6 : y₂ = Y + m := by rw [b2, hY, hm]; ring
  have a7 : x₄ = X + n := by rw [d1, hX, hn]; ring
  have a8 : y₄ = Y - m := by rw [d2, hY, hm]; ring
  rw [a1, a2, a3, a4, a5, a6, a7, a8] at hre him
  have h : (X*m + Y*n) * (Y*m - X*n) = 0 := by
    rcases hst with h | h
    · refine (mul_eq_zero.1 (?_ : (t + s) * ((X*m + Y*n) * (Y*m - X*n)) = 0)).resolve_left h
      linear_combination (-(X*Y)) * hre + ((X^2-Y^2)/2) * him
    · refine (mul_eq_zero.1 (?_ : (s - t) * ((X*m + Y*n) * (Y*m - X*n)) = 0)).resolve_left h
      linear_combination (-(m*n)) * hre + ((m^2-n^2)/2) * him
  rw [a1, a2, a3, a4, a5, a6, a7, a8]
  rcases mul_eq_zero.1 h with h | h
  · left; linear_combination 4 * h
  · right; linear_combination 4 * h

/-- Algebraic core: four vertices of a square with `|v_j|² = c·u_j`, where equal parameters mean equal or opposite
points and the products of opposite vertices are real multiples of each other, cannot exist. -/
theorem fermat_algebra {c : ℝ} (hc : 0 < c) {u₁ u₂ u₃ u₄ x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ p q s t : ℝ}
    (hpq : 0 < p^2 + q^2) (hsum : u₁ + u₃ = u₂ + u₄) (hst : t + s ≠ 0 ∨ s - t ≠ 0)
    (n1 : x₁^2 + y₁^2 = c * u₁) (n2 : x₂^2 + y₂^2 = c * u₂) (n3 : x₃^2 + y₃^2 = c * u₃) (n4 : x₄^2 + y₄^2 = c * u₄)
    (b1 : x₂ = x₁ + p) (b2 : y₂ = y₁ + q) (c1 : x₃ = x₁ + p - q) (c2 : y₃ = y₁ + q + p)
    (d1 : x₄ = x₁ - q) (d2 : y₄ = y₁ + p)
    (hre : s * (x₁*x₃ - y₁*y₃) = t * (x₂*x₄ - y₂*y₄)) (him : s * (x₁*y₃ + y₁*x₃) = t * (x₂*y₄ + y₂*x₄))
    (o12 : u₁ = u₂ → (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = -x₂ ∧ y₁ = -y₂))
    (o34 : u₃ = u₄ → (x₃ = x₄ ∧ y₃ = y₄) ∨ (x₃ = -x₄ ∧ y₃ = -y₄))
    (o13 : u₁ = u₃ → (x₁ = x₃ ∧ y₁ = y₃) ∨ (x₁ = -x₃ ∧ y₁ = -y₃))
    (o24 : u₂ = u₄ → (x₂ = x₄ ∧ y₂ = y₄) ∨ (x₂ = -x₄ ∧ y₂ = -y₄)) : False := by
  have nz : p = 0 → q = 0 → False := fun h h' => by rw [h, h'] at hpq; norm_num at hpq
  -- adjacent vertices with equal parameters
  have adj : u₁ = u₂ → False := by
    intro h
    rcases o12 h with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact nz (by linarith) (by linarith)
    · rcases o34 (by linarith) with ⟨g3, g4⟩ | ⟨g3, g4⟩
      · exact nz (by linarith) (by linarith)
      · exact nz (by linarith) (by linarith)
  -- a square centred at the origin has equal parameters
  have cen : x₁ = (q - p)/2 → y₁ = -(p + q)/2 → False := by
    intro k1 k2
    refine adj (mul_left_cancel₀ hc.ne' (?_ : c * u₁ = c * u₂))
    rw [← n1, ← n2, b1, b2, k1, k2]; ring
  rcases square_products hst b1 b2 c1 c2 d1 d2 hre him with h | h
  · rcases o13 (mul_left_cancel₀ hc.ne' (by rw [← n1, ← n3, h])) with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact nz (by linarith) (by linarith)
    · exact cen (by linarith) (by linarith)
  · rcases o24 (mul_left_cancel₀ hc.ne' (by rw [← n2, ← n4, h])) with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact nz (by linarith) (by linarith)
    · exact cen (by linarith) (by linarith)

/-- **Fermat's spiral is square-free.**  The curve `z = ±√(c·u)·e^{iu}`, `u ≥ 0`, consists of two arms winding
arbitrarily often around the origin inside arbitrarily small discs.  It contains no four vertices of a square. -/
theorem fermat_spiral_no_square {c : ℝ} (hc : 0 < c) {e₁ e₂ e₃ e₄ u₁ u₂ u₃ u₄ : ℝ}
    (E₁ : e₁ = 1 ∨ e₁ = -1) (E₂ : e₂ = 1 ∨ e₂ = -1) (E₃ : e₃ = 1 ∨ e₃ = -1) (E₄ : e₄ = 1 ∨ e₄ = -1)
    (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) (h₃ : 0 ≤ u₃) (h₄ : 0 ≤ u₄) :
    ¬ IsSquare4 (polar (e₁ * √(c*u₁)) u₁) (polar (e₂ * √(c*u₂)) u₂) (polar (e₃ * √(c*u₃)) u₃)
      (polar (e₄ * √(c*u₄)) u₄) := by
  have sq : ∀ {e : ℝ}, e = 1 ∨ e = -1 → e^2 = 1 := by rintro e (rfl | rfl) <;> norm_num
  rintro ⟨p, q, hpq, hB, hC, hD⟩
  have norm : ∀ {e u : ℝ}, e = 1 ∨ e = -1 → 0 ≤ u →
      (e * √(c*u) * Real.cos u)^2 + (e * √(c*u) * Real.sin u)^2 = c*u := fun {e u} he hu => by
    have h := Real.sq_sqrt (mul_nonneg hc.le hu)
    linear_combination (e^2 * √(c*u)^2) * Real.sin_sq_add_cos_sq u + e^2 * h + c * u * sq he
  have hpq' : 0 < p^2 + q^2 := by
    by_contra h
    have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    exact hpq (by rw [hp, hq])
  simp only [polar, Prod.mk.injEq] at hB hC hD
  obtain ⟨b1, b2⟩ := hB; obtain ⟨c1, c2⟩ := hC; obtain ⟨d1, d2⟩ := hD
  have n1 := norm E₁ h₁; have n2 := norm E₂ h₂; have n3 := norm E₃ h₃; have n4 := norm E₄ h₄
  have hsum : u₁ + u₃ = u₂ + u₄ := by
    have : c * (u₁ + u₃) = c * (u₂ + u₄) := by
      rw [mul_add, mul_add, ← n1, ← n2, ← n3, ← n4, b1, b2, c1, c2, d1, d2]; ring
    exact mul_left_cancel₀ hc.ne' this
  -- two vertices with equal parameter are equal or opposite
  have opp : ∀ {e f u v : ℝ}, e = 1 ∨ e = -1 → f = 1 ∨ f = -1 → u = v →
      (e * √(c*u) * Real.cos u = f * √(c*v) * Real.cos v ∧ e * √(c*u) * Real.sin u = f * √(c*v) * Real.sin v) ∨
      (e * √(c*u) * Real.cos u = -(f * √(c*v) * Real.cos v) ∧ e * √(c*u) * Real.sin u = -(f * √(c*v) * Real.sin v)) := by
    rintro e f u v (rfl | rfl) (rfl | rfl) rfl <;> simp
  -- products of opposite vertices
  obtain ⟨s, hs⟩ : ∃ s, s = √(c*u₂) * √(c*u₄) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = √(c*u₁) * √(c*u₃) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ht0 : 0 ≤ t := ht ▸ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = e₁ * e₃ * (e₂ * e₄) := ⟨_, rfl⟩
  have hσ' : σ = 1 ∨ σ = -1 := by
    rw [hσ]
    rcases E₁ with rfl | rfl <;> rcases E₂ with rfl | rfl <;> rcases E₃ with rfl | rfl <;>
      rcases E₄ with rfl | rfl <;> norm_num
  have h24 : (e₂*e₄)^2 = 1 := by rw [mul_pow, sq E₂, sq E₄]; norm_num
  have hcos := congrArg Real.cos hsum
  have hsin := congrArg Real.sin hsum
  rw [Real.cos_add, Real.cos_add] at hcos
  rw [Real.sin_add, Real.sin_add] at hsin
  rcases (add_nonneg ht0 hs0).eq_or_lt with h0 | h0
  · -- two adjacent vertices at the centre
    have z13 := mul_eq_zero.1 (ht.symm.trans (by linarith : t = 0))
    have z24 := mul_eq_zero.1 (hs.symm.trans (by linarith : s = 0))
    clear hcos hsin n1 n2 n3 n4 opp norm
    rcases z13 with h | h <;> rcases z24 with h' | h' <;>
      simp only [h, h', mul_zero, zero_mul] at b1 b2 c1 c2 d1 d2 <;>
      (have hp : p = 0 := by linarith) <;> (have hq : q = 0 := by linarith) <;>
      rw [hp, hq] at hpq' <;> norm_num at hpq'
  · refine fermat_algebra hc hpq' hsum (s := s) (t := σ * t) ?_ n1 n2 n3 n4 b1 b2 c1 c2 d1 d2 ?_ ?_
      (opp E₁ E₂) (opp E₃ E₄) (opp E₁ E₃) (opp E₂ E₄)
    · rcases hσ' with h | h <;> rw [h]
      · left; linarith
      · right; linarith
    · rw [hs, ht, hσ]
      linear_combination (√(c*u₂)*√(c*u₄)*√(c*u₁)*√(c*u₃)*e₁*e₃) * hcos
        - (√(c*u₂)*√(c*u₄)*√(c*u₁)*√(c*u₃)*e₁*e₃*(Real.cos u₂*Real.cos u₄ - Real.sin u₂*Real.sin u₄)) * h24
    · rw [hs, ht, hσ]
      linear_combination (√(c*u₂)*√(c*u₄)*√(c*u₁)*√(c*u₃)*e₁*e₃) * hsin
        - (√(c*u₂)*√(c*u₄)*√(c*u₁)*√(c*u₃)*e₁*e₃*(Real.cos u₂*Real.sin u₄ + Real.sin u₂*Real.cos u₄)) * h24
end Spiral

end InscribedSquare
