module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import NonLiouville
public import RoughShapes
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Every continuous shape: Steps 1 to 5 of the proof of Theorem 20.50 (`thm:allcont`)

A packet is a family of curves `log r = H(θ) + c`, `0 < c < τ`, where `H` is continuous and `2π`-periodic. The main result says that a very rough shape `H`
has a *robust square*: there are four levels `c 0, ..., c 3` in `(0, τ)` and `ε > 0` such that any four continuous functions that are `ε`-close to
`log r - H(θ) - c k` have a non-degenerate square whose `k`-th vertex is a zero of the `k`-th function.

Main results
* `robust_square`: if `H` has, in each of `N` arcs of length `w = 2π / N` (`w ≤ 1/100`, `1200 w ≤ τ`, and `H` oscillates by at most `τ / 10` on intervals of
  length `3 w`), pairs of points of both directions that are steeper than every given slope (`Steep`), then `H` has a robust square between
  the leaves with the levels `0` and `τ`.
* `robust_square_all`: if this is so in every interval, then there is a robust square for every `τ > 0`.
* `RobustSquare.graphs`: the same for four continuous curves `r = e^{q_k(θ)}`.
* `robust_square_fractal`: the explicit shape `H = ∑ 2⁻ⁿ √|sin 3ⁿ θ|` satisfies all hypotheses of `robust_square_all`.
* `steep_or`: if `Steep` fails, `H` is monotone up to a linear function.

Single steps
* Step 1: `square_of_angles` (the square with three given angles), `fourth_angle` (linear approximation of the fourth angle), `lf_lip`, `kap_bounds`;
  also `hasDerivAt_turn`, `kappa_bounds` (the same with `T = tan β`).
* Step 2: `lam`, `lam_attained`, `shortest_pair`, `lam_small`.
* Step 3: `regular_height`: finitely many nondecreasing positive length functions that are small compared with the height have a height `δ` at which
  none of them drops by more than `ε Λ(δ)` if `δ` is lowered by `C Λ(δ)`.
* Step 4: `transfer`.
* Step 5: `displacement`, `new_pair_shorter`; Steps 4 and 5 together: `robust_left`, `robust_reflect`, `robust_short`.

Assumed: Brouwer's fixed point theorem for boxes in `ℝ⁴` (`BrouwerBox 4`, a typed hypothesis). The manuscript uses the mapping degree instead.

Not formalized: the propagation lemma `lem:propag` with Theorem 20.43 (if a square-free Jordan curve satisfies `eq:packet` for `g = e^H`
and `g` is not constant, `H` has no interval of bounded variation), which gives, with `steep_or`, the hypothesis `Steep`; and the remark on stable squares, that is, the step from a Jordan curve that satisfies `eq:packet` to four continuous functions
close to `log r - H(θ) - c k`. So the statement of Theorem 20.50 itself is not proved here.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Finset

namespace AllShapes

/-- **Regular height** (Step 3). `lam i δ` is the length of the shortest pair of kind `i` with height difference `δ`, and `L δ` is their maximum. -/
theorem regular_height {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ι → ℝ → ℝ} {δ₀ C ε : ℝ} (hδ : 0 < δ₀) (hC : 0 < C) (hε : 0 < ε)
    (hmono : ∀ i, ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, ∀ t ∈ Set.Icc (δ₀ / 2) δ₀, s ≤ t → lam i s ≤ lam i t)
    (hpos : ∀ i, ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, 0 < lam i s) {L : ℝ → ℝ}
    (hL : ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, (∀ i, lam i s ≤ L s) ∧ ∃ i, lam i s = L s)
    (hsmall : 2 * C * (Fintype.card ι) ^ 2 * L δ₀ ≤ ε * δ₀) (hε1 : ε ≤ 1) :
    ∃ δ ∈ Set.Icc (δ₀ / 2) δ₀, δ₀ / 2 ≤ δ - C * L δ ∧ ∀ i, lam i δ - ε * L δ ≤ lam i (δ - C * L δ) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set Sg : ℝ → ℝ := fun s => ∑ i, lam i s with hSg
  have top : δ₀ ∈ Set.Icc (δ₀ / 2) δ₀ := ⟨by linarith, le_rfl⟩
  have bot : δ₀ / 2 ∈ Set.Icc (δ₀ / 2) δ₀ := ⟨le_rfl, by linarith⟩
  have LleS : ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, L s ≤ Sg s := fun s hs => by
    obtain ⟨i, hi⟩ := (hL s hs).2
    rw [← hi]; exact single_le_sum (f := fun j => lam j s) (fun j _ => (hpos j s hs).le) (mem_univ i)
  have SleL : ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, Sg s ≤ N * L s := fun s hs => by
    calc Sg s ≤ ∑ _i : ι, L s := sum_le_sum fun i _ => (hL s hs).1 i
      _ = N * L s := by simp [hN]
  have Lpos : ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, 0 < L s := fun s hs => by
    obtain ⟨i, hi⟩ := (hL s hs).2; rw [← hi]; exact hpos i s hs
  have Spos : ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, 0 < Sg s := fun s hs => (Lpos s hs).trans_le (LleS s hs)
  by_contra hcon
  push Not at hcon
  set q : ℝ := 1 - ε / N with hq
  have hεN : 0 < ε / N := by positivity
  have hεN1 : ε / N ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  -- one step
  have step : ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, δ₀ / 2 ≤ s - C * L s → Sg (s - C * L s) ≤ q * Sg s := fun s hs h2 => by
    obtain ⟨i, hi⟩ := hcon s hs h2
    have hs' : s - C * L s ∈ Set.Icc (δ₀ / 2) δ₀ := ⟨h2, by nlinarith [hs.2, Lpos s hs]⟩
    have h3 : Sg (s - C * L s) ≤ Sg s - ε * L s := by
      have : ∑ j, (lam j s - lam j (s - C * L s)) ≥ lam i s - lam i (s - C * L s) :=
        single_le_sum (f := fun j => lam j s - lam j (s - C * L s))
          (fun j _ => sub_nonneg.2 (hmono j _ hs' _ hs (by nlinarith [Lpos s hs]))) (mem_univ i)
      rw [sum_sub_distrib] at this
      show ∑ j, lam j (s - C * L s) ≤ ∑ j, lam j s - ε * L s
      linarith
    have h4 : ε / N * Sg s ≤ ε * L s := by
      have := mul_le_mul_of_nonneg_left (SleL s hs) hεN.le
      calc _ ≤ ε / N * (N * L s) := this
        _ = ε * L s := by field_simp
    rw [hq]; linarith
  -- the iteration
  let d : ℕ → ℝ := fun n => Nat.rec δ₀ (fun _ s => s - C * L s) n
  have d0 : d 0 = δ₀ := rfl
  have ds : ∀ n, d (n + 1) = d n - C * L (d n) := fun n => rfl
  have key : ∀ n, d n ∈ Set.Icc (δ₀ / 2) δ₀ ∧ Sg (d n) ≤ q ^ n * Sg δ₀ ∧
      δ₀ - d n ≤ C * Sg δ₀ * ((1 - q ^ n) / (1 - q)) := by
    intro n
    have h1q : 1 - q = ε / N := by rw [hq]; ring
    have bound : C * Sg δ₀ / (1 - q) ≤ δ₀ / 2 := by
      rw [h1q, div_le_iff₀ hεN]
      have h5 := SleL δ₀ top
      have h6 : C * Sg δ₀ * N ≤ C * (N * L δ₀) * N := by gcongr
      have h7 : δ₀ / 2 * (ε / N) = ε * δ₀ / 2 / N := by ring
      rw [h7, le_div_iff₀ (by linarith)]
      nlinarith [hsmall]
    induction n with
    | zero => exact ⟨by rw [d0]; exact top, by simp [d0], by simp [d0]⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have h1q' : 0 < 1 - q := by rw [h1q]; exact hεN
      have hL' : C * L (d n) ≤ C * (q ^ n * Sg δ₀) := by
        have := (LleS _ h1).trans h2; gcongr
      have h8 : δ₀ - d (n + 1) ≤ C * Sg δ₀ * ((1 - q ^ (n + 1)) / (1 - q)) := by
        rw [ds]
        have : (1 - q ^ (n + 1)) / (1 - q) = (1 - q ^ n) / (1 - q) + q ^ n := by
          field_simp; ring
        rw [this]; nlinarith
      have h9 : δ₀ / 2 ≤ d (n + 1) := by
        have : C * Sg δ₀ * ((1 - q ^ (n + 1)) / (1 - q)) ≤ C * Sg δ₀ / (1 - q) := by
          rw [mul_div_assoc']
          have hS := (Spos δ₀ top).le
          have : 0 ≤ q ^ (n + 1) := by positivity
          have : C * Sg δ₀ * (1 - q ^ (n + 1)) ≤ C * Sg δ₀ := by nlinarith [mul_nonneg hC.le hS, mul_nonneg (mul_nonneg hC.le hS) this]
          gcongr
        linarith
      have h10 : d (n + 1) ≤ δ₀ := by rw [ds]; nlinarith [h1.2, Lpos _ h1]
      refine ⟨⟨h9, h10⟩, ?_, h8⟩
      have := step (d n) h1 (by rw [← ds]; exact h9)
      rw [ds, pow_succ]
      calc _ ≤ q * Sg (d n) := this
        _ ≤ q * (q ^ n * Sg δ₀) := by gcongr
        _ = _ := by ring
  have hq1 : q < 1 := by rw [hq]; linarith
  have lim : Filter.Tendsto (fun n => q ^ n * Sg δ₀) Filter.atTop (nhds (0 * Sg δ₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
  rw [zero_mul] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (Spos _ bot))).exists
  have h := (key n)
  have : Sg (δ₀ / 2) ≤ Sg (d n) := sum_le_sum fun i _ => hmono i _ bot _ h.1 h.1.1
  linarith [h.2.1]

/-- The angle of `1 - T + i T` with `T = tan β`, for `T < 1`. This is the angle between the fourth vertex and the ray of the first two. -/
noncomputable def turn (β : ℝ) : ℝ := Real.arctan (Real.tan β / (1 - Real.tan β))

theorem hasDerivAt_turn {β : ℝ} (hc : Real.cos β ≠ 0) (h1 : Real.tan β < 1) :
    HasDerivAt turn (1 - (1 - (1 + Real.tan β ^ 2) / (1 - 2 * Real.tan β + 2 * Real.tan β ^ 2))) β := by
  have h2 : (1 - Real.tan β) ≠ 0 := by linarith
  have ht := Real.hasDerivAt_tan hc
  have e : 1 / Real.cos β ^ 2 = 1 + Real.tan β ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp; linarith [Real.sin_sq_add_cos_sq β]
  rw [e] at ht
  have hd : HasDerivAt (fun x => 1 - Real.tan x) (-(1 + Real.tan β ^ 2)) β := by simpa using ht.const_sub 1
  have h := (ht.div hd h2).arctan
  have h5 : 0 < (1 - Real.tan β) ^ 2 + Real.tan β ^ 2 := by
    have : 0 < (1 - Real.tan β) ^ 2 := by positivity
    positivity
  have h6 : (1 : ℝ) - 2 * Real.tan β + 2 * Real.tan β ^ 2 = (1 - Real.tan β) ^ 2 + Real.tan β ^ 2 := by ring
  have h7 : 1 + (Real.tan β / (1 - Real.tan β)) ^ 2 = ((1 - Real.tan β) ^ 2 + Real.tan β ^ 2) / (1 - Real.tan β) ^ 2 := by field_simp
  refine h.congr_deriv ?_
  rw [h6, sub_sub_cancel]
  show 1 / (1 + (Real.tan β / (1 - Real.tan β)) ^ 2) *
    (((1 + Real.tan β ^ 2) * (1 - Real.tan β) - Real.tan β * -(1 + Real.tan β ^ 2)) / (1 - Real.tan β) ^ 2) = _
  rw [h7]
  generalize Real.tan β = T at *
  have h8 := h5.ne'
  field_simp
  ring

/-- `κ = 1 - U'(β)` for `β < 0`, with `T = |tan β|`. -/
theorem kappa_bounds {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ 1 / 2) :
    T ≤ 1 - (1 + (-T) ^ 2) / (1 - 2 * (-T) + 2 * (-T) ^ 2) ∧ 1 - (1 + (-T) ^ 2) / (1 - 2 * (-T) + 2 * (-T) ^ 2) ≤ 2 * T := by
  have hp : 0 < 1 - 2 * (-T) + 2 * (-T) ^ 2 := by nlinarith
  have e : 1 - (1 + (-T) ^ 2) / (1 - 2 * (-T) + 2 * (-T) ^ 2) = (2 * T + T ^ 2) / (1 - 2 * (-T) + 2 * (-T) ^ 2) := by
    rw [eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne']; ring
  rw [e]
  constructor
  · rw [le_div_iff₀ hp]; nlinarith [mul_nonneg h0 (mul_nonneg h0 (sub_nonneg.2 h1)), mul_nonneg h0 (sub_nonneg.2 h1)]
  · rw [div_le_iff₀ hp]; nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0)]

/-- **The new pair is shorter** (Step 5), for the direction `σ = 1`; `D k` are the displacements of the three angles, `p` is the first partial derivative
of the fourth angle and `R` the error of its linear approximation. -/
theorem new_pair_shorter {l κ ε C p R D₁ D₂ D₃ : ℝ} (hl : 0 < l) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hε : 0 ≤ ε) (hC : 1 ≤ C) (hp : |p| ≤ C)
    (hεC : 24 * C * ε ≤ κ) (hR : |R| ≤ 2 * C * l ^ 2) (hlC : 24 * C * l ≤ κ) (h12 : |D₁ - D₂| ≤ 4 * ε * l)
    (h2 : D₂ ≤ 2 * ε * l) (h2' : -l ≤ D₂) (h3 : (1 - ε) * l ≤ D₃) (h3' : D₃ ≤ l) :
    0 < p * (D₁ - D₂) + κ * D₂ + (1 - κ) * D₃ + R ∧ p * (D₁ - D₂) + κ * D₂ + (1 - κ) * D₃ + R ≤ (1 - κ / 2) * l := by
  have a1 : |p * (D₁ - D₂)| ≤ C * (4 * ε * l) := by rw [abs_mul]; exact mul_le_mul hp h12 (abs_nonneg _) (by linarith)
  have a2 : C * (4 * ε * l) ≤ κ * l / 6 := by nlinarith
  have a3 : 2 * C * l ^ 2 ≤ κ * l / 12 := by nlinarith
  have a4 : κ * D₂ ≤ κ * (2 * ε * l) := mul_le_mul_of_nonneg_left h2 hκ.le
  have a5 : ε ≤ κ / 24 := by nlinarith
  have a6 : κ * (2 * ε * l) ≤ κ * l / 12 := by nlinarith [mul_nonneg (mul_nonneg hκ.le hl.le) (sub_nonneg.2 a5), mul_pos hκ hl]
  have a7 : κ * (-l) ≤ κ * D₂ := mul_le_mul_of_nonneg_left h2' hκ.le
  have a8 : (1 - κ) * ((1 - ε) * l) ≤ (1 - κ) * D₃ := mul_le_mul_of_nonneg_left h3 (by linarith)
  have a9 : (1 - κ) * D₃ ≤ (1 - κ) * l := mul_le_mul_of_nonneg_left h3' (by linarith)
  have b1 := abs_le.1 (a1.trans a2); have b2 := abs_le.1 (hR.trans a3)
  have a10 : ε * l ≤ κ * l / 24 := by nlinarith
  have a11 : 0 < κ * l := mul_pos hκ hl
  have a12 : κ * l ≤ l / 4 := by nlinarith
  have a13 : 0 ≤ κ * (ε * l) := by positivity
  constructor
  · nlinarith
  · nlinarith

/-! ### Step 4: a square, or a new pair -/

section transfer

open Set InscribedSquare

/-- The box of the parameters `(s, ρ)`: `s k` is between `a k` and `b k`, and `-L ≤ ρ ≤ δ + L`. -/
def Box3 (a b : Fin 3 → ℝ) (δ L : ℝ) : Set ((Fin 3 → ℝ) × ℝ) :=
  {p | (∀ k, p.1 k ∈ uIcc (a k) (b k)) ∧ p.2 ∈ Icc (-L) (δ + L)}

theorem isCompact_Box3 (a b : Fin 3 → ℝ) (δ L : ℝ) : IsCompact (Box3 a b δ L) := by
  have : Box3 a b δ L = (Set.univ.pi fun k => uIcc (a k) (b k)) ×ˢ Icc (-L) (δ + L) := by
    ext p; simp only [Box3, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq]
  rw [this]
  exact (isCompact_univ_pi fun _ => isCompact_uIcc).prod isCompact_Icc

/-- Two compact sets of numbers, one below the other, are separated by a gap (one of them, or both, may be empty). -/
theorem gap_of_compact {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (h : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    ∃ c, ∃ ν > 0, (∀ x ∈ A, x < c - ν) ∧ ∀ y ∈ B, c + ν < y := by
  rcases A.eq_empty_or_nonempty with rfl | nA
  · rcases B.eq_empty_or_nonempty with rfl | nB
    · exact ⟨0, 1, one_pos, by simp, by simp⟩
    · obtain ⟨y, _, hy⟩ := hB.exists_isLeast nB
      exact ⟨y - 2, 1, one_pos, by simp, fun z hz => by linarith [hy hz]⟩
  · obtain ⟨x, hx, hx'⟩ := hA.exists_isGreatest nA
    rcases B.eq_empty_or_nonempty with rfl | nB
    · exact ⟨x + 2, 1, one_pos, fun z hz => by linarith [hx' hz], by simp⟩
    · obtain ⟨y, hy, hy'⟩ := hB.exists_isLeast nB
      have := h x hx y hy
      exact ⟨(x + y) / 2, (y - x) / 4, by linarith, fun z hz => by linarith [hx' hz], fun z hz => by linarith [hy' hz]⟩

/-- **Transfer** (Step 4), abstract form. The three functions `h k` go from `0` at `a k` to `δ` at `b k` with values in `[0, δ]` (`b k < a k` is allowed);
the errors satisfy `|e k| ≤ η` with `2 η < δ` and `η < L`. Assumed: Brouwer's theorem for boxes in `ℝ⁴`. Then one of the following holds.

* There are two common zeros `p`, `p'` of the three functions `ρ + e k s - h k (s k)` on the boundary (some `s k` is an end of its interval), a low one
  with `ρ ≤ η` and `h k (s k) ≤ 2 η`, and a high one with `ρ' ≥ δ - η` and `h k (s' k) ≥ δ - 2 η` for all `k`, such that `Q p' ≤ Q p`.
* There are `c₀` and `ε > 0` such that all continuous functions `G k`, `M` that are `ε`-close to `ρ + e k s - h k (s k)` and to `Q - c₀` on the box have a
  common zero in the open box.

The manuscript uses the mapping degree. Here the Poincaré--Miranda theorem is applied on a larger box, on which the fourth function is changed to
`ρ - δ / 2` near and outside of the boundary. -/
theorem transfer (hB : BrouwerBox 4) {a b : Fin 3 → ℝ} {δ η L : ℝ} (hη : 0 ≤ η) (hηL : η < L) (hηδ : 2 * η < δ)
    {h : Fin 3 → ℝ → ℝ} (ch : ∀ k, ContinuousOn (h k) (uIcc (a k) (b k)))
    (h01 : ∀ k, ∀ s ∈ uIcc (a k) (b k), h k s ∈ Icc 0 δ) (ha : ∀ k, h k (a k) = 0) (hb : ∀ k, h k (b k) = δ)
    {e : Fin 3 → (Fin 3 → ℝ) → ℝ} (ce : ∀ k, ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => e k p.1) (Box3 a b δ L))
    (he : ∀ k, ∀ p ∈ Box3 a b δ L, |e k p.1| ≤ η)
    {Q : (Fin 3 → ℝ) × ℝ → ℝ} (cQ : ContinuousOn Q (Box3 a b δ L)) :
    (∃ p ∈ Box3 a b δ L, ∃ p' ∈ Box3 a b δ L,
      (∃ k, p.1 k = a k ∨ p.1 k = b k) ∧ (∃ k, p'.1 k = a k ∨ p'.1 k = b k) ∧
      (∀ k, p.2 + e k p.1 = h k (p.1 k)) ∧ (∀ k, p'.2 + e k p'.1 = h k (p'.1 k)) ∧
      p.2 ≤ η ∧ δ - η ≤ p'.2 ∧ (∀ k, h k (p.1 k) ≤ 2 * η) ∧ (∀ k, δ - 2 * η ≤ h k (p'.1 k)) ∧ Q p' ≤ Q p) ∨
    ∃ c₀, ∃ ε > 0, ∀ (G : Fin 3 → (Fin 3 → ℝ) × ℝ → ℝ) (M : (Fin 3 → ℝ) × ℝ → ℝ),
      (∀ k, ContinuousOn (G k) (Box3 a b δ L)) → ContinuousOn M (Box3 a b δ L) →
      (∀ p ∈ Box3 a b δ L, ∀ k, |G k p - (p.2 + e k p.1 - h k (p.1 k))| ≤ ε) →
      (∀ p ∈ Box3 a b δ L, |M p - (Q p - c₀)| ≤ ε) →
      ∃ p ∈ Box3 a b δ L, (∀ k, p.1 k ≠ a k ∧ p.1 k ≠ b k) ∧ -L < p.2 ∧ p.2 < δ + L ∧ (∀ k, G k p = 0) ∧ M p = 0 := by
  set X := Box3 a b δ L with hX
  have cX : IsCompact X := isCompact_Box3 a b δ L
  have hδ : 0 < δ := by linarith
  have chk : ∀ k, ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => h k (p.1 k)) X := fun k =>
    (ch k).comp (by fun_prop) fun p hp => hp.1 k
  -- the exact functions and the distance from the boundary
  let g : Fin 3 → (Fin 3 → ℝ) × ℝ → ℝ := fun k p => p.2 + e k p.1 - h k (p.1 k)
  have cg : ∀ k, ContinuousOn (g k) X := fun k => (continuous_snd.continuousOn.add (ce k)).sub (chk k)
  let d : (Fin 3 → ℝ) × ℝ → ℝ := fun p => (∏ k, |p.1 k - a k| * |p.1 k - b k|) * ((p.2 + L) * (δ + L - p.2))
  have cd : Continuous d := by simp only [d]; fun_prop
  have d0 : ∀ p ∈ X, 0 ≤ d p := fun p hp =>
    mul_nonneg (Finset.prod_nonneg fun k _ => by positivity) (mul_nonneg (by linarith [hp.2.1]) (by linarith [hp.2.2]))
  have d1 : ∀ p, d p = 0 ↔ (∃ k, p.1 k = a k ∨ p.1 k = b k) ∨ p.2 = -L ∨ p.2 = δ + L := fun p => by
    simp only [d, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, abs_eq_zero, sub_eq_zero]
    refine or_congr Iff.rfl (or_congr ⟨fun h => by linarith, fun h => by linarith⟩ ⟨fun h => h.symm, fun h => h.symm⟩)
  let Y : Set ((Fin 3 → ℝ) × ℝ) := X ∩ {p | (∑ k, |g k p|) + d p = 0}
  have cS : ContinuousOn (fun p => (∑ k, |g k p|) + d p) X := (continuousOn_finsetSum _ fun k _ => (cg k).abs).add cd.continuousOn
  have cY : IsCompact Y := cS.preimage_isClosed_of_isClosed cX.isClosed isClosed_singleton |> cX.of_isClosed_subset <| inter_subset_left
  have Yg : ∀ p ∈ Y, (∀ k, g k p = 0) ∧ d p = 0 := fun p hp => by
    have h1 : 0 ≤ ∑ k, |g k p| := by positivity
    have h2 := d0 p hp.1
    have h3 : (∑ k, |g k p|) + d p = 0 := hp.2
    have h4 : ∑ k, |g k p| = 0 := by linarith
    exact ⟨fun k => abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg _).1 h4 k (Finset.mem_univ k)), by linarith⟩
  -- on `Y` the height is low or high
  have Yb : ∀ p ∈ Y, (∃ k, p.1 k = a k ∨ p.1 k = b k) ∧ (p.2 ≤ η ∨ δ - η ≤ p.2) := fun p hp => by
    obtain ⟨h1, h2⟩ := Yg p hp
    have h3 : ∀ k, p.2 + e k p.1 = h k (p.1 k) := fun k => by have := h1 k; simp only [g] at this; linarith
    have h4 := fun k => abs_le.1 (he k p hp.1)
    rcases (d1 p).1 h2 with ⟨k, hk⟩ | hk | hk
    · refine ⟨⟨k, hk⟩, ?_⟩
      have h5 := h3 k
      rcases hk with hk | hk
      · rw [hk, ha] at h5; left; linarith [(h4 k).1]
      · rw [hk, hb] at h5; right; linarith [(h4 k).2]
    · have := (h01 0 _ (hp.1.1 0)).1; linarith [h3 0, (h4 0).2]
    · have := (h01 0 _ (hp.1.1 0)).2; linarith [h3 0, (h4 0).1]
  by_cases hsep : ∀ x ∈ Q '' (Y ∩ {p | p.2 ≤ η}), ∀ y ∈ Q '' (Y ∩ {p | δ - η ≤ p.2}), x < y
  swap
  · left
    push Not at hsep
    obtain ⟨_, ⟨p, ⟨hp, hp2⟩, rfl⟩, _, ⟨p', ⟨hp', hp2'⟩, rfl⟩, hle⟩ := hsep
    have h3 : ∀ p ∈ Y, ∀ k, p.2 + e k p.1 = h k (p.1 k) := fun p hp k => by
      have := (Yg p hp).1 k; simp only [g] at this; linarith
    simp only [mem_ofPred_eq] at hp2 hp2'
    refine ⟨p, hp.1, p', hp'.1, (Yb p hp).1, (Yb p' hp').1, h3 p hp, h3 p' hp', hp2, hp2', fun k => ?_, fun k => ?_, hle⟩
    · rw [← h3 p hp]; linarith [(abs_le.1 (he k p hp.1)).2]
    · rw [← h3 p' hp']; linarith [(abs_le.1 (he k p' hp'.1)).1]
  right
  obtain ⟨c₀, ν, hν, lo, hi⟩ := gap_of_compact
    ((cY.inter_right (isClosed_le continuous_snd continuous_const)).image_of_continuousOn (cQ.mono (inter_subset_left.trans inter_subset_left)))
    ((cY.inter_right (isClosed_le continuous_const continuous_snd)).image_of_continuousOn (cQ.mono (inter_subset_left.trans inter_subset_left))) hsep
  -- near `Y` the functions `Q - c₀` and `ρ - δ / 2` have the same sign
  obtain ⟨m, hm, good⟩ : ∃ m > 0, ∀ p ∈ X, (∑ k, |g k p|) + d p < m →
      (Q p < c₀ - ν ∧ p.2 < δ / 2) ∨ (c₀ + ν < Q p ∧ δ / 2 < p.2) := by
    let W : Set ((Fin 3 → ℝ) × ℝ) := X ∩ {p | 0 ≤ max (Q p - (c₀ - ν)) (p.2 - δ / 2)} ∩ {p | 0 ≤ max (c₀ + ν - Q p) (δ / 2 - p.2)}
    have cW : IsCompact W := by
      have c1 : ContinuousOn (fun p => max (Q p - (c₀ - ν)) (p.2 - δ / 2)) X := (cQ.sub continuousOn_const).sup (by fun_prop)
      have c2 : ContinuousOn (fun p => max (c₀ + ν - Q p) (δ / 2 - p.2)) X := (continuousOn_const.sub cQ).sup (by fun_prop)
      have k1 := c1.preimage_isClosed_of_isClosed cX.isClosed isClosed_Ici (t := Ici 0)
      have k2 := (c2.mono (inter_subset_left (t := {p | 0 ≤ max (Q p - (c₀ - ν)) (p.2 - δ / 2)}))).preimage_isClosed_of_isClosed k1 isClosed_Ici (t := Ici 0)
      exact cX.of_isClosed_subset k2 (inter_subset_left.trans inter_subset_left)
    have out : ∀ p ∈ X, p ∉ W → (Q p < c₀ - ν ∧ p.2 < δ / 2) ∨ (c₀ + ν < Q p ∧ δ / 2 < p.2) := fun p hp hn => by
      by_contra hc
      refine hn ⟨⟨hp, ?_⟩, ?_⟩
      · by_contra h1
        simp only [mem_ofPred_eq, not_le, max_lt_iff] at h1
        exact hc (Or.inl ⟨by linarith, by linarith⟩)
      · by_contra h1
        simp only [mem_ofPred_eq, not_le, max_lt_iff] at h1
        exact hc (Or.inr ⟨by linarith, by linarith⟩)
    rcases W.eq_empty_or_nonempty with hW | hW
    · exact ⟨1, one_pos, fun p hp _ => out p hp (by simp [hW])⟩
    obtain ⟨p, hp, hmin⟩ := cW.exists_isMinOn hW (cS.mono (inter_subset_left.trans inter_subset_left))
    refine ⟨(∑ k, |g k p|) + d p, ?_, fun p' hp' hlt => out p' hp' fun hn => absurd (hmin hn) (not_le.2 hlt)⟩
    have pX := hp.1.1
    refine lt_of_le_of_ne (add_nonneg (by positivity) (d0 p pX)) fun h0 => ?_
    have pY : p ∈ Y := ⟨pX, h0.symm⟩
    have w1 : 0 ≤ max (Q p - (c₀ - ν)) (p.2 - δ / 2) := hp.1.2
    have w2 : 0 ≤ max (c₀ + ν - Q p) (δ / 2 - p.2) := hp.2
    rcases (Yb p pY).2 with h2 | h2
    · have := lo _ ⟨p, ⟨pY, h2⟩, rfl⟩
      exact absurd w1 (not_le.2 (max_lt (by linarith) (by linarith)))
    · have := hi _ ⟨p, ⟨pY, h2⟩, rfl⟩
      exact absurd w2 (not_le.2 (max_lt (by linarith) (by linarith)))
  have e0 : 0 < δ / 2 - η := by linarith
  refine ⟨c₀, min (min (m / 8) ν) (δ / 2 - η), by positivity, fun G M hG hM hGe hMe => ?_⟩
  have e1 : min (min (m / 8) ν) (δ / 2 - η) ≤ m / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : min (min (m / 8) ν) (δ / 2 - η) ≤ ν := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : min (min (m / 8) ν) (δ / 2 - η) ≤ δ / 2 - η := min_le_right _ _
  generalize min (min (m / 8) ν) (δ / 2 - η) = ε at *
  -- the parameters on the unit cube; the intervals are extended on both sides
  let x : ℝ → ℝ := fun r => max 0 (min 1 (3 * r - 1))
  have x01 : ∀ r, 0 ≤ x r ∧ x r ≤ 1 := fun r => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have cx : Continuous x := by simp only [x]; fun_prop
  have xlo : ∀ r, 3 * r - 1 - x r < 0 → x r = 0 := fun r hr => by
    simp only [x] at hr ⊢
    rcases le_total (3 * r - 1) 0 with h | h
    · exact max_eq_left ((min_le_right _ _).trans h)
    · have : max 0 (min 1 (3 * r - 1)) ≤ 3 * r - 1 := max_le h (min_le_right _ _)
      linarith
  have xhi : ∀ r, 0 < 3 * r - 1 - x r → x r = 1 := fun r hr => by
    simp only [x] at hr ⊢
    rcases le_total 1 (3 * r - 1) with h | h
    · rw [min_eq_left h]; norm_num
    · rw [min_eq_right h] at hr; linarith [le_max_right 0 (3 * r - 1)]
  let P : (Fin 4 → ℝ) → (Fin 3 → ℝ) × ℝ := fun u => (fun k => a k + x (u k.castSucc) * (b k - a k), -L + u (Fin.last 3) * (δ + 2 * L))
  have cP : Continuous P := by simp only [P]; fun_prop
  have hP : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, P u ∈ X := fun u hu => by
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨q0, q1⟩ := x01 (u k.castSucc)
      rcases le_total (a k) (b k) with h | h
      · rw [uIcc_of_le h]; constructor <;> simp only [P] <;> nlinarith
      · rw [uIcc_of_ge h]; constructor <;> simp only [P] <;> nlinarith
    · have q0 : 0 ≤ u (Fin.last 3) := hu.1 _
      have q1 : u (Fin.last 3) ≤ 1 := hu.2 _
      constructor <;> simp only [P] <;> nlinarith
  let t : (Fin 3 → ℝ) × ℝ → ℝ := fun p => max 0 (1 - d p / (m / 2))
  have ct : Continuous t := by simp only [t]; fun_prop
  have t0 : ∀ p, 0 ≤ t p := fun p => le_max_left _ _
  have t1 : ∀ p ∈ X, t p ≤ 1 := fun p hp => max_le zero_le_one (by have := d0 p hp; have : 0 ≤ d p / (m / 2) := by positivity
                                                                   linarith)
  have tb : ∀ p, d p = 0 → t p = 1 := fun p hp => by simp [t, hp]
  let F : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u => Fin.lastCases (motive := fun _ => ℝ)
    ((1 - t (P u)) * M (P u) + t (P u) * ((P u).2 - δ / 2))
    (fun k => -G k (P u) + (δ + 2 * L) * (3 * u k.castSucc - 1 - x (u k.castSucc)))
  have cGP : ∀ k, ContinuousOn (fun u => G k (P u)) (Icc 0 1) := fun k => (hG k).comp cP.continuousOn hP
  obtain ⟨u, hu, hz⟩ := Strip.poincare_miranda hB (F := F) (continuousOn_pi.2 fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp only [F, Fin.lastCases_last]
        have c1 : ContinuousOn (fun u => t (P u)) (Icc 0 1) := (ct.comp cP).continuousOn
        have c2 : ContinuousOn (fun u => M (P u)) (Icc 0 1) := hM.comp cP.continuousOn hP
        have c3 : ContinuousOn (fun u => (P u).2 - δ / 2) (Icc 0 1) := by simp only [P]; fun_prop
        exact ((continuousOn_const.sub c1).mul c2).add (c1.mul c3)
      · simp only [F, Fin.lastCases_castSucc]
        exact (cGP k).neg.add (Continuous.continuousOn (by fun_prop)))
    (fun u hu i => by
      refine Fin.lastCases (fun hi => ?_) (fun k hi => ?_) i
      · have e4 : (P u).2 = -L := by simp only [P, hi]; ring
        simp only [F, Fin.lastCases_last, tb _ ((d1 _).2 (Or.inr (Or.inl e4))), e4]
        linarith
      · have x0 : x 0 = 0 := by simp [x]
        have e4 : (P u).1 k = a k := by simp only [P, hi, x0]; ring
        have h1 := abs_le.1 (hGe _ (hP u hu) k)
        have h2 := abs_le.1 (he k _ (hP u hu))
        have h3 := (hP u hu).2
        rw [e4, ha] at h1
        simp only [F, Fin.lastCases_castSucc, hi, x0]
        linarith [h3.1])
    (fun u hu i => by
      refine Fin.lastCases (fun hi => ?_) (fun k hi => ?_) i
      · have e4 : (P u).2 = δ + L := by simp only [P, hi]; ring
        simp only [F, Fin.lastCases_last, tb _ ((d1 _).2 (Or.inr (Or.inr e4))), e4]
        linarith
      · have x0 : x 1 = 1 := by simp only [x]; norm_num
        have e4 : (P u).1 k = b k := by simp only [P, hi, x0]; ring
        have h1 := abs_le.1 (hGe _ (hP u hu) k)
        have h2 := abs_le.1 (he k _ (hP u hu))
        have h3 := (hP u hu).2
        rw [e4, hb] at h1
        simp only [F, Fin.lastCases_castSucc, hi, x0]
        linarith [h3.2])
  have z1 : ∀ k : Fin 3, -G k (P u) + (δ + 2 * L) * (3 * u k.castSucc - 1 - x (u k.castSucc)) = 0 := fun k => by
    have := congrFun hz k.castSucc
    simpa only [F, Fin.lastCases_castSucc, Pi.zero_apply] using this
  have z2 : (1 - t (P u)) * M (P u) + t (P u) * ((P u).2 - δ / 2) = 0 := by
    have := congrFun hz (Fin.last 3)
    simpa only [F, Fin.lastCases_last, Pi.zero_apply] using this
  have pX := hP u hu
  -- no `s k` is in the extended part
  have ins : ∀ k : Fin 3, 3 * u k.castSucc - 1 - x (u k.castSucc) = 0 := fun k => by
    have h1 := abs_le.1 (hGe _ pX k)
    have h2 := abs_le.1 (he k _ pX)
    have h4 : 0 < δ + 2 * L := by linarith
    have fin : (∃ k, (P u).1 k = a k ∨ (P u).1 k = b k) → (P u).2 = δ / 2 := fun hk => by
      rw [tb _ ((d1 _).2 (Or.inl hk))] at z2; linarith
    rcases lt_trichotomy (3 * u k.castSucc - 1 - x (u k.castSucc)) 0 with h | h | h
    · have e4 : (P u).1 k = a k := by simp only [P, xlo _ h]; ring
      have e5 := fin ⟨k, Or.inl e4⟩
      rw [e4, ha, e5] at h1
      have := mul_neg_of_pos_of_neg h4 h
      linarith [z1 k]
    · exact h
    · have e4 : (P u).1 k = b k := by simp only [P, xhi _ h]; ring
      have e5 := fin ⟨k, Or.inr e4⟩
      rw [e4, hb, e5] at h1
      have := mul_pos h4 h
      linarith [z1 k]
  have G0 : ∀ k, G k (P u) = 0 := fun k => by have := z1 k; rw [ins k] at this; linarith
  have dm : m / 2 ≤ d (P u) := by
    by_contra hc
    push Not at hc
    have tp : 0 < t (P u) := lt_max_of_lt_right (by rw [sub_pos, div_lt_one (by linarith)]; exact hc)
    have s1 : ∑ k, |g k (P u)| ≤ ∑ _k : Fin 3, ε := Finset.sum_le_sum fun k _ => by
      have := hGe _ pX k
      rwa [G0, zero_sub, abs_neg] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at s1
    have h1 := abs_le.1 (hMe _ pX)
    have h5 := t1 _ pX
    rcases good _ pX (by linarith) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h6 : M (P u) ≤ 0 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 h5) (neg_nonneg.2 h6), mul_pos tp (sub_pos.2 h3)]
    · have h6 : 0 ≤ M (P u) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 h5) h6, mul_pos tp (sub_pos.2 h3)]
  have tz : t (P u) = 0 := max_eq_left (by rw [sub_nonpos, one_le_div (by linarith)]; exact dm)
  have dne : ¬ d (P u) = 0 := by linarith
  rw [d1] at dne
  push Not at dne
  refine ⟨P u, pX, dne.1, lt_of_le_of_ne pX.2.1 (Ne.symm dne.2.1), lt_of_le_of_ne pX.2.2 dne.2.2, G0, ?_⟩
  rw [tz] at z2; linarith

/-! ### Step 1: squares with three given angles -/

/-- `|v₀|² cos² (α - β)` for the square with `v₂ = 1`, `arg v₁ = α`, `arg v₃ = β`. -/
noncomputable def Dn (α β : ℝ) : ℝ := (1 + Real.sin (2 * α)) * (1 - Real.sin (2 * β)) + Real.sin (α + β) ^ 2

/-- The angle of the fourth vertex `v₀` of the square with `v₂ = 1`, `arg v₁ = α`, `arg v₃ = β`. -/
noncomputable def Phi (α β : ℝ) : ℝ :=
  Real.arctan (Real.sin (α + β) / ((Real.cos α + Real.sin α) * (Real.cos β - Real.sin β)))

/-- The logarithms `f_k` of the distances of the vertices from `0`; `s 0, s 1, s 2` are the angles of `v₁, v₂, v₃`, and `|v₂| = 1`. -/
noncomputable def lf (k : Fin 4) (s : Fin 3 → ℝ) : ℝ :=
  ![Real.log (Dn (s 0 - s 1) (s 2 - s 1)) / 2 - Real.log (Real.cos (s 0 - s 2)),
    Real.log (Real.cos (s 2 - s 1) - Real.sin (s 2 - s 1)) - Real.log (Real.cos (s 0 - s 2)), 0,
    Real.log (Real.cos (s 0 - s 1) + Real.sin (s 0 - s 1)) - Real.log (Real.cos (s 0 - s 2))] k

/-- The angles of the four vertices; the first one is the function `A` of the manuscript. -/
noncomputable def ang (k : Fin 4) (s : Fin 3 → ℝ) : ℝ := ![s 1 + Phi (s 0 - s 1) (s 2 - s 1), s 0, s 1, s 2] k

theorem small_trig {x : ℝ} (h : |x| ≤ 1 / 20) : 99 / 100 ≤ Real.cos x ∧ |Real.sin x| ≤ 1 / 20 ∧ |Real.sin (2 * x)| ≤ 1 / 10 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : x ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have h3 := Real.abs_sin_le_abs (x := x)
  have h4 := Real.abs_sin_le_abs (x := 2 * x)
  rw [abs_mul, abs_two] at h4
  exact ⟨by linarith, by linarith, by linarith⟩

theorem two_angles {α β : ℝ} (hα : |α| ≤ 1 / 20) (hβ : |β| ≤ 1 / 20) :
    9 / 10 ≤ Real.cos α + Real.sin α ∧ 9 / 10 ≤ Real.cos β - Real.sin β ∧ 9 / 10 ≤ Real.cos (α - β) ∧ 4 / 5 ≤ Dn α β ∧
      Dn α β = ((Real.cos α + Real.sin α) * (Real.cos β - Real.sin β)) ^ 2 + Real.sin (α + β) ^ 2 := by
  obtain ⟨a1, a2, a3⟩ := small_trig hα
  obtain ⟨b1, b2, b3⟩ := small_trig hβ
  rw [abs_le] at *
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := α - β)
    have h2 : (α - β) ^ 2 ≤ (1 / 10) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  · unfold Dn
    nlinarith [sq_nonneg (Real.sin (α + β)), mul_nonneg (by linarith : 0 ≤ Real.sin (2 * α) + 1 / 10) (by linarith : 0 ≤ 1 / 10 - Real.sin (2 * β))]
  · unfold Dn
    rw [Real.sin_two_mul, Real.sin_two_mul]
    have e1 := Real.sin_sq_add_cos_sq α
    have e2 := Real.sin_sq_add_cos_sq β
    linear_combination (-(Real.cos β - Real.sin β) ^ 2) * e1 - (1 + 2 * Real.sin α * Real.cos α) * e2

/-- **Squares with three given angles** (Step 1): the four points with the angles `ang k s` and the distances `e^{ρ + lf k s}` from `0`
are the vertices of a non-degenerate square, for `|s₁ - s₂|, |s₃ - s₂| ≤ 1/20` and `s₃ ≠ s₂`. -/
theorem square_of_angles {s : Fin 3 → ℝ} (hα : |s 0 - s 1| ≤ 1 / 20) (hβ : |s 2 - s 1| ≤ 1 / 20) (hne : s 2 ≠ s 1) (ρ : ℝ) :
    IsSquare4 (Spiral.polar (Real.exp (ρ + lf 0 s)) (ang 0 s)) (Spiral.polar (Real.exp (ρ + lf 1 s)) (ang 1 s))
      (Spiral.polar (Real.exp (ρ + lf 2 s)) (ang 2 s)) (Spiral.polar (Real.exp (ρ + lf 3 s)) (ang 3 s)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := two_angles hα hβ
  have eα : s 0 = s 1 + (s 0 - s 1) := by ring
  have eβ : s 2 = s 1 + (s 2 - s 1) := by ring
  have hsb : Real.sin (s 2 - s 1) ≠ 0 := by
    have hpi := Real.pi_gt_three
    rw [abs_le] at hβ
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with h | h
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi h (by linarith)).ne'
  have eγ : s 0 - s 2 = (s 0 - s 1) - (s 2 - s 1) := by ring
  simp only [lf, ang, Matrix.cons_val, eγ]
  generalize s 0 - s 1 = α at *
  generalize s 2 - s 1 = β at *
  rw [eα, eβ]
  generalize s 1 = σ at *
  set m := (Real.cos α + Real.sin α) * (Real.cos β - Real.sin β) with hm
  set n := Real.sin (α + β) with hn
  have m0 : 0 < m := mul_pos (by linarith) (by linarith)
  have D0 : 0 < Dn α β := by linarith
  have c0 : 0 < Real.cos (α - β) := by linarith
  have q0 : 0 < √(Dn α β) := Real.sqrt_pos.2 D0
  have eq1 : √(1 + (n / m) ^ 2) = √(Dn α β) / m := by
    rw [h5, eq_div_iff m0.ne']
    nth_rewrite 2 [← Real.sqrt_sq m0.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have cP : √(Dn α β) * Real.cos (Phi α β) = m := by
    unfold Phi; rw [Real.cos_arctan, ← hm, ← hn, eq1]; field_simp
  have sP : √(Dn α β) * Real.sin (Phi α β) = n := by
    unfold Phi; rw [Real.sin_arctan, ← hm, ← hn, eq1]; field_simp
  have x0 : Real.exp (ρ + (Real.log (Dn α β) / 2 - Real.log (Real.cos (α - β)))) = Real.exp ρ / Real.cos (α - β) * √(Dn α β) := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log c0, ← Real.log_sqrt D0.le, Real.exp_log q0]; ring
  have x1 : Real.exp (ρ + (Real.log (Real.cos β - Real.sin β) - Real.log (Real.cos (α - β)))) =
      Real.exp ρ / Real.cos (α - β) * (Real.cos β - Real.sin β) := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log c0, Real.exp_log (by linarith)]; ring
  have x3 : Real.exp (ρ + (Real.log (Real.cos α + Real.sin α) - Real.log (Real.cos (α - β)))) =
      Real.exp ρ / Real.cos (α - β) * (Real.cos α + Real.sin α) := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log c0, Real.exp_log (by linarith)]; ring
  have x2 : Real.exp (ρ + 0) = Real.exp ρ / Real.cos (α - β) * Real.cos (α - β) := by rw [add_zero]; field_simp
  rw [x0, x1, x2, x3]
  have K0 : 0 < Real.exp ρ / Real.cos (α - β) := by positivity
  generalize Real.exp ρ / Real.cos (α - β) = K at *
  rw [Real.cos_sub]
  have hn' : n = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by rw [hn, Real.sin_add]
  have v0 : Spiral.polar (K * √(Dn α β)) (σ + Phi α β) = (K * (m * Real.cos σ - n * Real.sin σ), K * (m * Real.sin σ + n * Real.cos σ)) := by
    unfold Spiral.polar
    rw [Real.cos_add, Real.sin_add, ← cP, ← sP]
    ext <;> simp only <;> ring
  rw [v0, hn', hm]
  unfold Spiral.polar
  rw [Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add]
  refine ⟨K * (Real.sin σ * (Real.sin β * (Real.cos α + Real.sin α)) - Real.cos σ * (Real.sin α * (Real.cos β - Real.sin β))),
    -K * (Real.sin σ * (Real.sin α * (Real.cos β - Real.sin β)) + Real.cos σ * (Real.sin β * (Real.cos α + Real.sin α))),
    fun h => ?_, ?_, ?_, ?_⟩
  · have g1 := congrArg Prod.fst h
    have g2 := congrArg Prod.snd h
    simp only at g1 g2
    have g3 : K * (Real.sin β * (Real.cos α + Real.sin α)) = 0 := by
      linear_combination Real.sin σ * g1 - Real.cos σ * g2 - K * (Real.sin β * (Real.cos α + Real.sin α)) * Real.sin_sq_add_cos_sq σ
    rcases mul_eq_zero.1 g3 with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h | h
      · exact hsb h
      · linarith
  all_goals ext <;> simp only <;> ring

theorem hasDerivAt_Phi {α β : ℝ} (hα : |α| ≤ 1 / 20) (hβ : |β| ≤ 1 / 20) :
    HasDerivAt (fun x => Phi x β) ((1 - Real.sin (2 * β)) / Dn α β) α ∧ HasDerivAt (fun y => Phi α y) ((1 + Real.sin (2 * α)) / Dn α β) β := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := two_angles hα hβ
  have m0 : 0 < (Real.cos α + Real.sin α) * (Real.cos β - Real.sin β) := mul_pos (by linarith) (by linarith)
  have e1 := Real.sin_sq_add_cos_sq α
  have e2 := Real.sin_sq_add_cos_sq β
  have key : ∀ n m n' : ℝ, m ≠ 0 → 1 / (1 + (n / m) ^ 2) * (n' / m ^ 2) = n' / (m ^ 2 + n ^ 2) := fun n m n' hm => by
    have : m ^ 2 + n ^ 2 ≠ 0 := by positivity
    field_simp
  constructor
  · have d1 : HasDerivAt (fun x => Real.sin (x + β)) (Real.cos (α + β)) α := by
      simpa using ((hasDerivAt_id α).add_const β).sin
    have d2 := ((Real.hasDerivAt_cos α).add (Real.hasDerivAt_sin α)).mul_const (Real.cos β - Real.sin β)
    refine ((d1.div d2 m0.ne').arctan).congr_deriv ?_
    refine (key _ _ _ m0.ne').trans ?_
    rw [← h5]
    congr 1
    simp only [Pi.add_apply]
    rw [Real.cos_add, Real.sin_add, Real.sin_two_mul]
    linear_combination (Real.cos β - Real.sin β) ^ 2 * e1 + e2
  · have d1 : HasDerivAt (fun x => Real.sin (α + x)) (Real.cos (α + β)) β := by
      simpa using ((hasDerivAt_id β).const_add α).sin
    have d2 := ((Real.hasDerivAt_cos β).sub (Real.hasDerivAt_sin β)).const_mul (Real.cos α + Real.sin α)
    refine ((d1.div d2 m0.ne').arctan).congr_deriv ?_
    refine (key _ _ _ m0.ne').trans ?_
    rw [← h5]
    congr 1
    simp only [Pi.sub_apply]
    rw [Real.cos_add, Real.sin_add, Real.sin_two_mul]
    linear_combination (Real.cos α + Real.sin α) ^ 2 * e2 + e1

theorem sin_lip (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y

theorem cos_lip (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y

theorem log_lip {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) : |Real.log x - Real.log y| ≤ |x - y| / m := by
  have key : ∀ {x y : ℝ}, m ≤ x → m ≤ y → Real.log x - Real.log y ≤ |x - y| / m := fun {x y} hx hy => by
    have x0 : 0 < x := by linarith
    have y0 : 0 < y := by linarith
    rw [← Real.log_div x0.ne' y0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    calc x / y - 1 = (x - y) / y := by field_simp
      _ ≤ |x - y| / y := by gcongr; exact le_abs_self _
      _ ≤ |x - y| / m := by gcongr
  rw [abs_le]
  constructor
  · have := key hy hx; rw [abs_sub_comm] at this; linarith
  · exact key hx hy

theorem Dn_lip {α β α' β' : ℝ} (hα : |α| ≤ 1 / 20) (hβ : |β| ≤ 1 / 20) (hα' : |α'| ≤ 1 / 20) (hβ' : |β'| ≤ 1 / 20) :
    |Dn α β - Dn α' β'| ≤ 3 * (|α - α'| + |β - β'|) := by
  obtain ⟨-, -, a3⟩ := small_trig hα
  obtain ⟨-, -, b3⟩ := small_trig hβ'
  have h1 := sin_lip (2 * α) (2 * α')
  have h2 := sin_lip (2 * β) (2 * β')
  have h3 := sin_lip (α + β) (α' + β')
  rw [← mul_sub, abs_mul, abs_two] at h1 h2
  have h4 : |α + β - (α' + β')| ≤ |α - α'| + |β - β'| := by
    have : α + β - (α' + β') = (α - α') + (β - β') := by ring
    rw [this]; exact abs_add_le _ _
  have h5 : |Real.sin (α + β) + Real.sin (α' + β')| ≤ 1 / 5 := by
    have k1 := (Real.abs_sin_le_abs (x := α + β)).trans (abs_add_le _ _)
    have k2 := (Real.abs_sin_le_abs (x := α' + β')).trans (abs_add_le _ _)
    exact (abs_add_le _ _).trans (by linarith)
  have e : Dn α β - Dn α' β' = (Real.sin (2 * α) - Real.sin (2 * α')) * (1 - Real.sin (2 * β')) -
      (1 + Real.sin (2 * α)) * (Real.sin (2 * β) - Real.sin (2 * β')) +
      (Real.sin (α + β) - Real.sin (α' + β')) * (Real.sin (α + β) + Real.sin (α' + β')) := by unfold Dn; ring
  have u1 : |1 - Real.sin (2 * β')| ≤ 11 / 10 := by rw [abs_le] at *; constructor <;> linarith
  have u2 : |1 + Real.sin (2 * α)| ≤ 11 / 10 := by rw [abs_le] at *; constructor <;> linarith
  have p : 0 ≤ |α - α'| := abs_nonneg _
  have q : 0 ≤ |β - β'| := abs_nonneg _
  calc _ ≤ 2 * |α - α'| * (11 / 10) + 11 / 10 * (2 * |β - β'|) + (|α - α'| + |β - β'|) * (1 / 5) := by
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_) <;> rw [abs_mul]
        · exact mul_le_mul h1 u1 (abs_nonneg _) (by linarith)
        · exact mul_le_mul u2 h2 (abs_nonneg _) (by linarith)
        · exact mul_le_mul (h3.trans h4) h5 (abs_nonneg _) (by linarith)
    _ ≤ _ := by linarith

/-- The functions `lf k` change by at most `40 l` if all angles change by at most `l`. -/
theorem lf_lip (k : Fin 4) {s s' : Fin 3 → ℝ} {l : ℝ} (h : ∀ j, |s j - s' j| ≤ l) (hα : |s 0 - s 1| ≤ 1 / 20) (hβ : |s 2 - s 1| ≤ 1 / 20)
    (hα' : |s' 0 - s' 1| ≤ 1 / 20) (hβ' : |s' 2 - s' 1| ≤ 1 / 20) : |lf k s - lf k s'| ≤ 40 * l := by
  have l0 : 0 ≤ l := (abs_nonneg _).trans (h 0)
  have h0 := abs_le.1 (h 0); have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2)
  have dα : |(s 0 - s 1) - (s' 0 - s' 1)| ≤ 2 * l := abs_le.2 ⟨by linarith, by linarith⟩
  have dβ : |(s 2 - s 1) - (s' 2 - s' 1)| ≤ 2 * l := abs_le.2 ⟨by linarith, by linarith⟩
  have dγ : |(s 0 - s 2) - (s' 0 - s' 2)| ≤ 2 * l := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨a1, a2, a3, a4, -⟩ := two_angles hα hβ
  obtain ⟨b1, b2, b3, b4, -⟩ := two_angles hα' hβ'
  have eγ : ∀ s : Fin 3 → ℝ, s 0 - s 1 - (s 2 - s 1) = s 0 - s 2 := fun s => by ring
  rw [eγ] at a3 b3
  have g3 := log_lip (by norm_num) a3 b3
  have c3 := (cos_lip (s 0 - s 2) (s' 0 - s' 2)).trans dγ
  have g3' : |Real.log (Real.cos (s 0 - s 2)) - Real.log (Real.cos (s' 0 - s' 2))| ≤ 3 * l :=
    g3.trans (by rw [div_le_iff₀ (by norm_num)]; linarith)
  have split : ∀ {x y z w A B : ℝ}, |x - z| ≤ A → |y - w| ≤ B → |(x - y) - (z - w)| ≤ A + B := fun {x y z w A B} h h' => by
    rw [abs_le] at *; constructor <;> linarith
  fin_cases k
  · have g := (log_lip (by norm_num) a4 b4)
    have g' : |Real.log (Dn (s 0 - s 1) (s 2 - s 1)) / 2 - Real.log (Dn (s' 0 - s' 1) (s' 2 - s' 1)) / 2| ≤ 10 * l := by
      have k1 := Dn_lip hα hβ hα' hβ'
      rw [← sub_div, abs_div, abs_two, div_le_iff₀ (by norm_num)]
      refine g.trans ?_
      rw [div_le_iff₀ (by norm_num)]; linarith
    exact (split g' g3').trans (by linarith)
  · have g := (log_lip (by norm_num) a2 b2)
    have k1 := (cos_lip (s 2 - s 1) (s' 2 - s' 1)).trans dβ
    have k2 := (sin_lip (s 2 - s 1) (s' 2 - s' 1)).trans dβ
    have g' : _ ≤ 10 * l := g.trans (by rw [div_le_iff₀ (by norm_num)]; exact (split k1 k2).trans (by linarith))
    exact (split g' g3').trans (by linarith)
  · simp only [lf, Fin.reduceFinMk, Matrix.cons_val, sub_self, abs_zero]; positivity
  · have g := (log_lip (by norm_num) a1 b1)
    have k1 := (cos_lip (s 0 - s 1) (s' 0 - s' 1)).trans dα
    have k2 := (sin_lip (s 0 - s 1) (s' 0 - s' 1)).trans dα
    have g' : _ ≤ 10 * l := g.trans (by
      rw [div_le_iff₀ (by norm_num)]
      have : |Real.cos (s 0 - s 1) + Real.sin (s 0 - s 1) - (Real.cos (s' 0 - s' 1) + Real.sin (s' 0 - s' 1))| ≤ 4 * l := by
        rw [abs_le] at k1 k2 ⊢; constructor <;> linarith
      linarith)
    exact (split g' g3').trans (by linarith)

/-- `κ = 1 - ∂₃ A` at `s₁ = s₂`, as a function of `β = s₃ - s₂`. -/
noncomputable def kap (β : ℝ) : ℝ := 1 - 1 / Dn 0 β

/-- The linear approximation of the fourth angle (Step 1), in the form that is used in Step 5. All six angles are in intervals of length `l` that have
`s' 0 = s' 1` and `s' 2` as an end. -/
theorem fourth_angle {s t s' : Fin 3 → ℝ} {l : ℝ} (hl : l ≤ 1 / 400) (hs' : s' 0 = s' 1) (hβ : |s' 2 - s' 1| ≤ 1 / 25)
    (hs : ∀ j, |s j - s' j| ≤ l) (ht : ∀ j, |t j - s' j| ≤ l) (hst : ∀ j, |t j - s j| ≤ l) :
    ∃ p R, |p| ≤ 40 ∧ |R| ≤ 2 * 40 * l ^ 2 ∧ ang 0 t - ang 0 s = p * ((t 0 - s 0) - (t 1 - s 1)) +
      kap (s' 2 - s' 1) * (t 1 - s 1) + (1 - kap (s' 2 - s' 1)) * (t 2 - s 2) + R := by
  have l0 : 0 ≤ l := (abs_nonneg _).trans (hs 0)
  set β₀ := s' 2 - s' 1 with hβ₀
  have rng : ∀ {r : Fin 3 → ℝ}, (∀ j, |r j - s' j| ≤ l) → |r 0 - r 1| ≤ 2 * l ∧ |(r 2 - r 1) - β₀| ≤ 2 * l := fun {r} h => by
    have h0 := abs_le.1 (h 0); have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨a1, a2⟩ := rng hs
  obtain ⟨b1, b2⟩ := rng ht
  have small : ∀ {β : ℝ}, |β - β₀| ≤ 2 * l → |β| ≤ 1 / 20 := fun {β} h => by rw [abs_le] at *; constructor <;> linarith
  have Lp : ∀ r : Fin 3 → ℝ, ang 0 r = r 1 + Phi (r 0 - r 1) (r 2 - r 1) := fun r => rfl
  set α := s 0 - s 1 with hα
  set β := s 2 - s 1 with hβs
  set α' := t 0 - t 1 with hα'
  set β' := t 2 - t 1 with hβ'
  have Dp : ∀ {x y : ℝ}, |x| ≤ 1 / 20 → |y| ≤ 1 / 20 → |(1 - Real.sin (2 * y)) / Dn x y| ≤ 40 := fun {x y} hx hy => by
    have h4 := (two_angles hx hy).2.2.2.1
    have h5 := abs_le.1 (small_trig hy).2.2
    rw [abs_div, abs_of_pos (by linarith : 0 < Dn x y), div_le_iff₀ (by linarith), abs_le]
    constructor <;> linarith
  -- the first variable
  have m1 : |Phi α' β' - Phi α β'| ≤ 40 * |α' - α| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => Phi x β') (f' := fun x => (1 - Real.sin (2 * β')) / Dn x β') (C := 40)
      (s := Set.Icc (-(1 / 20)) (1 / 20)) (x := α) (y := α')
      (fun x hx => (hasDerivAt_Phi (abs_le.2 hx) (small b2)).1.hasDerivWithinAt) (fun x hx => Dp (abs_le.2 hx) (small b2)) (convex_Icc _ _)
      (abs_le.1 (a1.trans (by linarith))) (abs_le.1 (b1.trans (by linarith)))
    simpa [Real.norm_eq_abs] using this
  -- the second variable
  have m2 : |(Phi α β' - (1 - kap β₀) * β') - (Phi α β - (1 - kap β₀) * β)| ≤ 40 * l * |β' - β| := by
    have hα20 : |α| ≤ 1 / 20 := a1.trans (by linarith)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => Phi α y - (1 - kap β₀) * y)
      (f' := fun y => (1 + Real.sin (2 * α)) / Dn α y - (1 - kap β₀)) (C := 40 * l) (s := Set.Icc (β₀ - 2 * l) (β₀ + 2 * l)) (x := β) (y := β')
      (fun y hy => by
        have hy' : |y - β₀| ≤ 2 * l := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have := ((hasDerivAt_Phi hα20 (small hy')).2.sub ((hasDerivAt_id y).const_mul (1 - kap β₀))).hasDerivWithinAt (s := Set.Icc (β₀ - 2 * l) (β₀ + 2 * l))
        exact this.congr_deriv (by simp))
      (fun y hy => by
        have hy' : |y - β₀| ≤ 2 * l := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have z : |(0:ℝ)| ≤ 1 / 20 := by norm_num
        have hβ20 : |β₀| ≤ 1 / 20 := by linarith
        have k1 := Dn_lip hα20 (small hy') z hβ20
        rw [sub_zero] at k1
        have k2 := (two_angles hα20 (small hy')).2.2.2.1
        have k3 := (two_angles z hβ20).2.2.2.1
        have k4 : |Real.sin (2 * α)| ≤ 4 * l := by
          refine Real.abs_sin_le_abs.trans ?_
          rw [abs_mul, abs_two]; linarith
        have k5 : Dn 0 β₀ ≤ 5 / 4 := by
          have k6 := abs_le.1 (small_trig hβ20).2.2
          have k7 := abs_le.1 (small_trig hβ20).2.1
          unfold Dn; rw [mul_zero, Real.sin_zero, zero_add]; nlinarith
        have e : (1 + Real.sin (2 * α)) / Dn α y - (1 - kap β₀) = (Real.sin (2 * α) * Dn 0 β₀ - (Dn α y - Dn 0 β₀)) / (Dn α y * Dn 0 β₀) := by
          have : Dn α y ≠ 0 := by linarith
          have : Dn 0 β₀ ≠ 0 := by linarith
          unfold kap; field_simp; ring
        have P : 16 / 25 ≤ Dn α y * Dn 0 β₀ := by nlinarith
        rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by linarith : 0 < Dn α y * Dn 0 β₀), div_le_iff₀ (by linarith)]
        have k8 : |Real.sin (2 * α) * Dn 0 β₀| ≤ 4 * l * (5 / 4) := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < Dn 0 β₀)]
          exact mul_le_mul k4 k5 (by linarith) (by linarith)
        have k9 := (abs_sub (Real.sin (2 * α) * Dn 0 β₀) (Dn α y - Dn 0 β₀))
        nlinarith)
      (convex_Icc _ _) (by have := abs_le.1 a2; exact ⟨by linarith, by linarith⟩) (by have := abs_le.1 b2; exact ⟨by linarith, by linarith⟩)
    simpa [Real.norm_eq_abs] using this
  have dβ : |β' - β| ≤ 2 * l := by
    have h1 := abs_le.1 (hst 1); have h2 := abs_le.1 (hst 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have m3 : 40 * l * |β' - β| ≤ 2 * 40 * l ^ 2 := by nlinarith
  obtain ⟨p, hp, hpe⟩ : ∃ p, |p| ≤ 40 ∧ Phi α' β' - Phi α β' = p * (α' - α) := by
    rcases eq_or_ne α' α with h | h
    · exact ⟨0, by norm_num, by rw [h]; ring⟩
    · have h' : 0 < |α' - α| := abs_pos.2 (sub_ne_zero.2 h)
      refine ⟨(Phi α' β' - Phi α β') / (α' - α), ?_, by field_simp [sub_ne_zero.2 h]⟩
      rw [abs_div, div_le_iff₀ h']; exact m1
  refine ⟨p, _, hp, m2.trans m3, ?_⟩
  rw [Lp, Lp]
  have : t 0 - s 0 - (t 1 - s 1) = α' - α := by ring
  rw [this, ← hpe]
  simp only [← hα, ← hβs, ← hα', ← hβ']
  have e2 : t 2 - s 2 = (β' - β) + (t 1 - s 1) := by ring
  rw [e2]; ring

/-- Bounds for `κ`, and for the correction to the linear rule `s₀ = s₁ - s₂ + s₃` at `s₁ = s₂` (formula (kappa) of Step 1). -/
theorem kap_bounds {β w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 100) (h1 : -(3 * w) ≤ β) (h2 : β ≤ -w) :
    w ≤ kap β ∧ kap β ≤ 1 / 4 ∧ w ^ 2 / 2 ≤ Phi 0 β - β ∧ Phi 0 β - β ≤ w / 4 := by
  have K : ∀ x ∈ Set.Icc (-(3 / 100) : ℝ) 0, -x ≤ kap x ∧ kap x ≤ -(4 * x) := fun x hx => by
    have hx20 : |x| ≤ 1 / 20 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have z : |(0:ℝ)| ≤ 1 / 20 := by norm_num
    have k3 := (two_angles z hx20).2.2.2.1
    have hs := Real.abs_sin_le_abs (x := x)
    rw [abs_of_nonpos hx.2] at hs
    have hs := abs_le.1 hs
    have e : Dn 0 x = 1 - Real.sin (2 * x) + Real.sin x ^ 2 := by unfold Dn; simp
    have s1 : -(2 * x) - (-(2 * x)) ^ 3 / 4 ≤ -Real.sin (2 * x) := by
      rcases eq_or_lt_of_le hx.2 with h | h
      · rw [h]; simp
      · have := Real.sin_gt_sub_cube (x := -(2 * x)) (by linarith)
        rw [Real.sin_neg] at this
        have : 0 ≤ (-(2 * x)) ^ 3 := pow_nonneg (by linarith) 3
        linarith
    have s2 : -Real.sin (2 * x) ≤ -(2 * x) := by
      have := Real.abs_sin_le_abs (x := 2 * x)
      rw [abs_of_nonpos (by linarith [hx.2] : 2 * x ≤ 0)] at this
      linarith [(abs_le.1 this).1]
    have s3 : Real.sin x ^ 2 ≤ x ^ 2 := by
      rw [← neg_sq x]; exact sq_le_sq' (by linarith) (by linarith)
    have s4 : 0 ≤ Real.sin x ^ 2 := sq_nonneg _
    have hx1 := hx.1; have hx2 := hx.2
    have k : kap x = (Real.sin x ^ 2 - Real.sin (2 * x)) / Dn 0 x := by
      have : Dn 0 x ≠ 0 := by linarith
      unfold kap; field_simp; rw [e]; ring
    rw [k, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith), e]
    generalize Real.sin (2 * x) = S at *
    generalize Real.sin x ^ 2 = R at *
    have x2 : x ^ 2 ≤ -x * (3 / 100) := by nlinarith
    have x3 : (-(2 * x)) ^ 3 ≤ -x * (1 / 100) := by
      have : (-(2 * x)) ^ 3 = 8 * (-x) * x ^ 2 := by ring
      nlinarith
    constructor <;> nlinarith
  have D : ∀ x ∈ Set.Icc (-(3 / 100) : ℝ) 0, HasDerivAt (fun y => Phi 0 y) (1 - kap x) x := fun x hx => by
    have hx20 : |x| ≤ 1 / 20 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := (hasDerivAt_Phi (by norm_num : |(0:ℝ)| ≤ 1 / 20) hx20).2
    simpa [kap] using this
  have P0 : Phi 0 0 = 0 := by simp [Phi]
  have mem : β ∈ Set.Icc (-(3 / 100) : ℝ) 0 := ⟨by linarith, by linarith⟩
  have mem0 : (0:ℝ) ∈ Set.Icc (-(3 / 100) : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have A : ∀ c : ℝ, (∀ x ∈ Set.Icc (-(3 / 100) : ℝ) 0, -kap x ≤ 2 * c * x) → c * β ^ 2 ≤ Phi 0 β - β := fun c hc => by
    have d : ∀ x ∈ Set.Icc (-(3 / 100) : ℝ) 0, HasDerivAt (fun y => Phi 0 y - y - c * y ^ 2) (1 - kap x - 1 - c * (2 * x)) x := fun x hx => by
      have := ((D x hx).sub (hasDerivAt_id x)).sub ((hasDerivAt_pow 2 x).const_mul c)
      exact this.congr_deriv (by simp)
    have := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(d x (interior_subset hx)).deriv]; linarith [hc x (interior_subset hx)]) mem mem0 mem.2
    simp only [P0] at this; linarith
  have B : Phi 0 β - β ≤ 2 * β ^ 2 := by
    have d : ∀ x ∈ Set.Icc (-(3 / 100) : ℝ) 0, HasDerivAt (fun y => Phi 0 y - y - 2 * y ^ 2) (1 - kap x - 1 - 2 * (2 * x)) x := fun x hx => by
      have := ((D x hx).sub (hasDerivAt_id x)).sub ((hasDerivAt_pow 2 x).const_mul 2)
      exact this.congr_deriv (by simp)
    have := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(d x (interior_subset hx)).deriv]; linarith [(K x (interior_subset hx)).2]) mem mem0 mem.2
    simp only [P0] at this; linarith
  obtain ⟨k1, k2⟩ := K β mem
  have A' := A (1 / 2) fun x hx => by linarith [(K x hx).1]
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-! ### Steps 4 and 5 for one shape: a robust square -/

/-- The part over the angles in `[u, v]` of the closed region between the leaves with the levels `0` and `τ`, in the coordinates `(log r, θ)`. -/
def Sector (H : ℝ → ℝ) (u v τ : ℝ) : Set (ℝ × ℝ) := {p | p.2 ∈ Icc u v ∧ p.1 - H p.2 ∈ Icc 0 τ}

/-- **Robust square.** There are four levels `c k ∈ (0, τ)` and `ε > 0` such that any four continuous functions `F k` on the sector that are `ε`-close to
`log r - H(θ) - c k` have a non-degenerate square whose `k`-th vertex is a zero of `F k` in the sector. -/
def RobustSquare (H : ℝ → ℝ) (u v τ : ℝ) : Prop :=
  ∃ c : Fin 4 → ℝ, (∀ k, c k ∈ Ioo 0 τ) ∧ ∃ ε > 0, ∀ F : Fin 4 → ℝ × ℝ → ℝ, (∀ k, ContinuousOn (F k) (Sector H u v τ)) →
    (∀ k, ∀ p ∈ Sector H u v τ, |F k p - (p.1 - H p.2 - c k)| ≤ ε) →
    ∃ z : Fin 4 → ℝ × ℝ, (∀ k, z k ∈ Sector H u v τ ∧ F k (z k) = 0) ∧
      IsSquare4 (Spiral.polar (Real.exp (z 0).1) (z 0).2) (Spiral.polar (Real.exp (z 1).1) (z 1).2)
        (Spiral.polar (Real.exp (z 2).1) (z 2).2) (Spiral.polar (Real.exp (z 3).1) (z 3).2)

theorem continuousOn_lf (k : Fin 4) {X : Set ((Fin 3 → ℝ) × ℝ)} (hX : ∀ p ∈ X, |p.1 0 - p.1 1| ≤ 1 / 20 ∧ |p.1 2 - p.1 1| ≤ 1 / 20) :
    ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => lf k p.1) X := by
  have T := fun p hp => two_angles (hX p hp).1 (hX p hp).2
  have c3 : ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => Real.log (Real.cos (p.1 0 - p.1 2))) X :=
    ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun p hp => by
      have := (T p hp).2.2.1
      rw [show p.1 0 - p.1 1 - (p.1 2 - p.1 1) = p.1 0 - p.1 2 by ring] at this
      linarith
  fin_cases k
  · refine ContinuousOn.sub (ContinuousOn.div_const (ContinuousOn.log (Continuous.continuousOn (by unfold Dn; fun_prop)) fun p hp => ?_) _) c3
    have := (T p hp).2.2.2.1; linarith
  · refine ContinuousOn.sub (ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun p hp => ?_) c3
    have := (T p hp).2.1; linarith
  · exact continuousOn_const
  · refine ContinuousOn.sub (ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun p hp => ?_) c3
    have := (T p hp).1; linarith

theorem continuousOn_ang {X : Set ((Fin 3 → ℝ) × ℝ)} (hX : ∀ p ∈ X, |p.1 0 - p.1 1| ≤ 1 / 20 ∧ |p.1 2 - p.1 1| ≤ 1 / 20) :
    ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => ang 0 p.1) X := by
  have T := fun p hp => two_angles (hX p hp).1 (hX p hp).2
  show ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => p.1 1 + Phi (p.1 0 - p.1 1) (p.1 2 - p.1 1)) X
  unfold Phi
  refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) (Real.continuous_arctan.comp_continuousOn
    (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) fun p hp => ?_))
  have h1 := (T p hp).1; have h2 := (T p hp).2.1
  exact (mul_pos (by linarith) (by linarith)).ne'

theorem all3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ k, P k := fun k => by fin_cases k; exacts [h0, h1, h2]

/-- The displacement between two points of `[x]` with almost the full height difference (Step 5). `(a, b)` is a shortest pair of the direction `μ`. -/
theorem displacement {h : ℝ → ℝ} {a b μ l' l ε m s t : ℝ} (hμ : μ = 1 ∨ μ = -1) (hab : μ * (b - a) = l') (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b)
    (hl' : 0 < l') (reg : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, 0 ≤ μ * (t - s) → m ≤ h t - h s → l' - ε * l ≤ μ * (t - s))
    (h1 : m ≤ h t - h s) (h2 : m ≤ h t - h a) (h3 : m ≤ h b - h s) :
    |t - s| ≤ l' ∧ (l' - ε * l ≤ μ * (t - s) ∨ l' ≤ 2 * ε * l) := by
  have key : ∀ s ∈ uIcc a b, 0 ≤ μ * (s - a) ∧ μ * (s - a) ≤ l' := fun s hs => by
    rcases hμ with rfl | rfl
    · rw [Set.uIcc_of_le (by linarith)] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [Set.uIcc_of_ge (by linarith)] at hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨s1, s2⟩ := key s hs
  obtain ⟨t1, t2⟩ := key t ht
  have e : |t - s| = |μ * (t - s)| := by rcases hμ with rfl | rfl <;> simp [abs_sub_comm]
  refine ⟨by rw [e, abs_le]; constructor <;> linarith, ?_⟩
  rcases le_or_gt 0 (μ * (t - s)) with h | h
  · exact Or.inl (reg s hs t ht h h1)
  · right
    have r1 := reg a left_mem_uIcc t ht t1 h2
    have r2 := reg s hs b right_mem_uIcc (by linarith) h3
    linarith

set_option maxHeartbeats 1000000 in
/-- **Steps 4 and 5** if the first point `a'` of the longer pair is in the left half of its arc `[p, p + w]`. -/
theorem robust_left (hB : BrouwerBox 4) {H : ℝ → ℝ} (cH : Continuous H) {w τ p σ l l' δ a b a' b' : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 100)
    (hσ : σ = 1 ∨ σ = -1) (osc : ∀ s ∈ Icc p (p + 3 * w), |H s - H p| ≤ τ / 10) (hτ : 1200 * w ≤ τ) (hδτ : δ ≤ τ / 10)
    (hl : 0 < l) (hlw : 40 * l ≤ w ^ 2 / 8) (hlδ : 160 * l ≤ δ)
    (ha' : a' ∈ Icc p (p + w / 2)) (hb' : b' ∈ Icc p (p + w)) (hy : σ * (b' - a') = l) (hy1 : H b' - H a' = δ)
    (hy2 : ∀ s ∈ uIcc a' b', H s - H a' ∈ Icc 0 δ)
    (ha : a ∈ Icc (p + 2 * w) (p + 3 * w)) (hb : b ∈ Icc (p + 2 * w) (p + 3 * w)) (hx : -σ * (b - a) = l') (hl' : 0 < l') (hll : l' ≤ l)
    (hx1 : H b - H a = δ) (hx2 : ∀ s ∈ uIcc a b, H s - H a ∈ Icc 0 δ)
    (ry : ∀ s ∈ Icc p (p + w), ∀ t ∈ Icc p (p + w), 0 ≤ σ * (t - s) → δ - 160 * l ≤ H t - H s → l - w / 960 * l ≤ σ * (t - s))
    (rx : ∀ s ∈ Icc (p + 2 * w) (p + 3 * w), ∀ t ∈ Icc (p + 2 * w) (p + 3 * w), 0 ≤ -σ * (t - s) → δ - 160 * l ≤ H t - H s →
      l' - w / 960 * l ≤ -σ * (t - s)) : RobustSquare H p (p + 3 * w) τ := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with h | h <;> simp [h]
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  let A : Fin 3 → ℝ := ![a, a, a']
  let B : Fin 3 → ℝ := ![b, b, b']
  have subx : uIcc a b ⊆ Icc (p + 2 * w) (p + 3 * w) := (uIcc_subset_Icc ha hb)
  have suby : uIcc a' b' ⊆ Icc p (p + w) := uIcc_subset_Icc ⟨ha'.1, by linarith [ha'.2]⟩ hb'
  have lenx : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, |t - s| ≤ l := fun s hs t ht => by
    refine (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hs ht)).trans ?_
    have : |b - a| = |-σ * (b - a)| := by rw [abs_mul, abs_neg, hσa, one_mul]
    rw [this, hx, abs_of_pos hl']; exact hll
  have leny : ∀ s ∈ uIcc a' b', ∀ t ∈ uIcc a' b', |t - s| ≤ l := fun s hs t ht => by
    refine (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hs ht)).trans ?_
    have : |b' - a'| = |σ * (b' - a')| := by rw [abs_mul, hσa, one_mul]
    rw [this, hy, abs_of_pos hl]
  have lenA : ∀ k, ∀ s ∈ uIcc (A k) (B k), ∀ t ∈ uIcc (A k) (B k), |t - s| ≤ l := fun k => by
    fin_cases k; exacts [lenx, lenx, leny]
  set X := Box3 A B δ (80 * l) with hX
  -- where the angles are
  have loc : ∀ r : Fin 3 → ℝ, (∀ k, r k ∈ uIcc (A k) (B k)) → |r 0 - r 1| ≤ 1 / 20 ∧ |r 2 - r 1| ≤ 1 / 20 ∧ r 2 ≠ r 1 ∧
      (∀ k, r k ∈ Icc p (p + 3 * w)) := fun r hr => by
    have h0 := subx (hr 0); have h1 := subx (hr 1); have h2 := suby (hr 2)
    refine ⟨abs_le.2 ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩, abs_le.2 ⟨by linarith [h2.1, h1.2], by linarith [h2.2, h1.1]⟩,
      fun h => by linarith [h2.2, h1.1],
      all3 ⟨by linarith [h0.1], h0.2⟩ ⟨by linarith [h1.1], h1.2⟩ ⟨h2.1, by linarith [h2.2]⟩⟩
  have memA : ∀ k, A k ∈ uIcc (A k) (B k) := fun k => left_mem_uIcc
  have dA : ∀ r : Fin 3 → ℝ, (∀ k, r k ∈ uIcc (A k) (B k)) → ∀ j, |r j - A j| ≤ l := fun r hr j => lenA j _ (memA j) _ (hr j)
  have l400 : l ≤ 1 / 400 := by nlinarith
  have w2 : w ^ 2 ≤ w / 100 := by nlinarith
  have hβ₀1 : -(3 * w) ≤ a' - a := by linarith [ha'.1, ha.2]
  have hβ₀2 : a' - a ≤ -w := by linarith [ha'.2, ha.1]
  obtain ⟨k1, k2, k3, k4⟩ := kap_bounds hw hw1 hβ₀1 hβ₀2
  have hβ25 : |A 2 - A 1| ≤ 1 / 25 := abs_le.2 ⟨by show -(1 / 25) ≤ a' - a; linarith, by show a' - a ≤ 1 / 25; linarith⟩
  have angA : ang 0 A = a' + (Phi 0 (a' - a) - (a' - a)) := by
    show a + Phi (a - a) (a' - a) = _
    rw [sub_self]; ring
  have angloc : ∀ r : Fin 3 → ℝ, (∀ k, r k ∈ uIcc (A k) (B k)) → ang 0 r ∈ Icc p (p + w) := fun r hr => by
    obtain ⟨P, R, hP, hR, e⟩ := fourth_angle (s := A) (t := r) (s' := A) l400 rfl hβ25 (fun j => by simpa using hl.le) (dA r hr) (dA r hr)
    have d0 := abs_le.1 (dA r hr 0); have d1 := abs_le.1 (dA r hr 1); have d2 := abs_le.1 (dA r hr 2)
    have q1 : |P * ((r 0 - A 0) - (r 1 - A 1))| ≤ 40 * (2 * l) := by
      rw [abs_mul]; exact mul_le_mul hP (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
    have q1 := abs_le.1 q1; have hR := abs_le.1 hR
    have e2 : A 2 - A 1 = a' - a := rfl
    rw [e2] at e
    have q2 : 2 * 40 * l ^ 2 ≤ l := by nlinarith
    have q3 : |kap (a' - a) * (r 1 - A 1) + (1 - kap (a' - a)) * (r 2 - A 2)| ≤ l := by
      rw [abs_le]; constructor <;> nlinarith
    have q3 := abs_le.1 q3
    rw [angA] at e
    have h1 := ha'.1; have h2 := ha'.2
    constructor <;> nlinarith
  have hX20 : ∀ p ∈ X, |p.1 0 - p.1 1| ≤ 1 / 20 ∧ |p.1 2 - p.1 1| ≤ 1 / 20 := fun q hq => ⟨(loc _ hq.1).1, (loc _ hq.1).2.1⟩
  have lfb : ∀ k, ∀ r : Fin 3 → ℝ, (∀ k, r k ∈ uIcc (A k) (B k)) → |lf k r| ≤ τ / 10 := fun k r hr => by
    obtain ⟨h1, h2, -, h3⟩ := loc r hr
    have := lf_lip k (s := r) (s' := fun _ => r 1) (l := 3 * w) (fun j => by
      have h4 := h3 j; have h5 := h3 1
      exact abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩) h1 h2 (by simp) (by simp)
    have z : lf k (fun _ => r 1) = 0 := by fin_cases k <;> simp [lf, Dn]
    rw [z, sub_zero] at this
    linarith
  -- the transfer
  have T := transfer hB (a := A) (b := B) (δ := δ) (η := 40 * l) (L := 80 * l) (by linarith) (by linarith) (by linarith)
    (h := fun k s => H s - H (A k)) (fun k => Continuous.continuousOn (by fun_prop))
    (fun k => by fin_cases k; exacts [hx2, hx2, hy2]) (fun k => sub_self _) (fun k => by fin_cases k; exacts [hx1, hx1, hy1])
    (e := fun k r => lf k.succ r - lf k.succ A) (fun k => (continuousOn_lf _ hX20).sub continuousOn_const)
    (fun k q hq => lf_lip _ (dA _ hq.1) (hX20 q hq).1 (hX20 q hq).2 (loc A memA).1 (loc A memA).2.1)
    (Q := fun q => q.2 + lf 0 q.1 - H (ang 0 q.1))
    ((continuous_snd.continuousOn.add (continuousOn_lf 0 hX20)).sub (cH.comp_continuousOn (continuousOn_ang hX20)))
  rcases T with ⟨q, hq, q', hq', -, -, -, -, h1, h2, h3, h4, h5⟩ | ⟨c₀, ε, hε, T⟩
  · -- a new pair that is too short
    exfalso
    have Δ := fun j => lenA j _ (hq.1 j) _ (hq'.1 j)
    obtain ⟨P, R, hP, hR, e⟩ := fourth_angle (s := q.1) (t := q'.1) (s' := A) l400 rfl hβ25 (dA _ hq.1) (dA _ hq'.1) Δ
    have f0 := abs_le.1 (lf_lip 0 Δ (hX20 q' hq').1 (hX20 q' hq').2 (hX20 q hq).1 (hX20 q hq).2)
    have new : δ - 160 * l ≤ H (ang 0 q'.1) - H (ang 0 q.1) := by linarith
    have dx : ∀ j : Fin 3, j = 0 ∨ j = 1 → |q'.1 j - q.1 j| ≤ l' ∧ (l' - w / 960 * l ≤ -σ * (q'.1 j - q.1 j) ∨ l' ≤ 2 * (w / 960) * l) := fun j hj => by
      have eA : A j = a := by rcases hj with rfl | rfl <;> rfl
      have eB : B j = b := by rcases hj with rfl | rfl <;> rfl
      have u1 := h3 j; have u2 := h4 j; have u3 := hq.1 j; have u4 := hq'.1 j
      rw [eA] at u1 u2
      rw [eA, eB] at u3 u4
      exact displacement (h := H) (m := δ - 160 * l) hσ' hx u3 u4 hl' (fun s hs t ht => rx s (subx hs) t (subx ht))
        (by linarith) (by linarith) (by linarith)
    have dy : |q'.1 2 - q.1 2| ≤ l ∧ (l - w / 960 * l ≤ σ * (q'.1 2 - q.1 2) ∨ l ≤ 2 * (w / 960) * l) := by
      have u1 : H (q.1 2) - H a' ≤ 2 * (40 * l) := h3 2
      have u2 : δ - 2 * (40 * l) ≤ H (q'.1 2) - H a' := h4 2
      exact displacement (h := H) (m := δ - 160 * l) hσ hy (hq.1 2) (hq'.1 2) hl (fun s hs t ht => ry s (suby hs) t (suby ht))
        (by linarith) (by linarith) (by linarith)
    obtain ⟨x0, x0'⟩ := dx 0 (Or.inl rfl)
    obtain ⟨x1, x1'⟩ := dx 1 (Or.inr rfl)
    obtain ⟨y0, y0'⟩ := dy
    have wl : 0 < w / 960 * l := by positivity
    have wl2 : 2 * (w / 960) * l < l := by nlinarith
    have y1 : l - w / 960 * l ≤ σ * (q'.1 2 - q.1 2) := y0'.resolve_right (by linarith)
    have e2 : A 2 - A 1 = a' - a := rfl
    rw [e2] at e
    have sg : ∀ x : ℝ, |σ * x| = |x| := fun x => by rw [abs_mul, hσa, one_mul]
    have np := new_pair_shorter (l := l) (κ := kap (a' - a)) (ε := w / 960) (C := 40) (p := P) (R := σ * R) (D₁ := σ * (q'.1 0 - q.1 0))
      (D₂ := σ * (q'.1 1 - q.1 1)) (D₃ := σ * (q'.1 2 - q.1 2)) hl (by linarith) k2 (by positivity) (by norm_num) hP (by linarith)
      (by rw [sg]; exact hR) (by nlinarith)
      (by
        rw [← sg] at x0 x1
        rw [abs_le] at x0 x1 ⊢
        rcases x0' with x0' | x0' <;> rcases x1' with x1' | x1' <;> constructor <;> linarith)
      (by
        rw [← sg, abs_le] at x1
        rcases x1' with x1' | x1' <;> linarith)
      (by rw [← sg, abs_le] at x1; linarith) (by linarith) (by rw [← sg, abs_le] at y0; linarith)
    have e3 : P * (σ * (q'.1 0 - q.1 0) - σ * (q'.1 1 - q.1 1)) + kap (a' - a) * (σ * (q'.1 1 - q.1 1)) +
        (1 - kap (a' - a)) * (σ * (q'.1 2 - q.1 2)) + σ * R = σ * (ang 0 q'.1 - ang 0 q.1) := by rw [e]; ring
    rw [e3] at np
    have := ry _ (angloc _ hq.1) _ (angloc _ hq'.1) np.1.le new
    nlinarith [np.2, mul_pos hw hl, mul_le_mul_of_nonneg_right k1 hl.le]
  · -- the square
    have oscI : ∀ k, ∀ r : Fin 3 → ℝ, (∀ k, r k ∈ uIcc (A k) (B k)) → ang k r ∈ Icc p (p + 3 * w) := fun k r hr => by
      have h := (loc r hr).2.2.2
      fin_cases k
      · exact ⟨(angloc r hr).1, (angloc r hr).2.trans (by linarith)⟩
      · exact h 0
      · exact h 1
      · exact h 2
    have ρb : ∀ q ∈ X, |q.2| ≤ τ / 5 := fun q hq => by
      have := hq.2; exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    let S : ℝ := H p + τ / 2
    have asucc : ∀ (k : Fin 3) (r : Fin 3 → ℝ), ang k.succ r = r k := fun k r => by fin_cases k <;> rfl
    have insec : ∀ k, ∀ q ∈ X, (q.2 + S + lf k q.1, ang k q.1) ∈ Sector H p (p + 3 * w) τ := fun k q hq => by
      have h1 := oscI k _ hq.1
      have h2 := abs_le.1 (osc _ h1); have h3 := abs_le.1 (lfb k _ hq.1); have h4 := abs_le.1 (ρb q hq)
      exact ⟨h1, by simp only [S]; linarith, by simp only [S]; linarith⟩
    obtain ⟨q₀, hq₀, -, -, -, -, hz₀⟩ := T (fun k q => q.2 + (lf k.succ q.1 - lf k.succ A) - (H (q.1 k) - H (A k)))
      (fun q => q.2 + lf 0 q.1 - H (ang 0 q.1) - c₀)
      (fun k => (continuous_snd.continuousOn.add ((continuousOn_lf _ hX20).sub continuousOn_const)).sub (Continuous.continuousOn (by fun_prop)))
      (((continuous_snd.continuousOn.add (continuousOn_lf 0 hX20)).sub (cH.comp_continuousOn (continuousOn_ang hX20))).sub continuousOn_const)
      (fun q _ k => by simpa using hε.le) (fun q _ => by simpa using hε.le)
    refine ⟨Fin.cons (S + c₀) (fun k => S + lf k.succ A - H (A k)), fun k => ?_, ε, hε, fun F cF hF => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · have := insec 0 q₀ hq₀
        have h2 := abs_le.1 (osc _ this.1); have h3 := abs_le.1 (lfb 0 _ hq₀.1); have h4 := abs_le.1 (ρb q₀ hq₀)
        simp only at h2 hz₀
        rw [Fin.cons_zero]
        constructor <;> simp only [S] <;> linarith
      · have h2 := abs_le.1 (osc _ ((loc A memA).2.2.2 k)); have h3 := abs_le.1 (lfb k.succ _ memA)
        rw [Fin.cons_succ]
        constructor <;> simp only [S] <;> linarith
    · have cang : ∀ k, ContinuousOn (fun q : (Fin 3 → ℝ) × ℝ => ang k q.1) X := fun k => by
        refine Fin.cases (continuousOn_ang hX20) (fun k => ?_) k
        simp only [asucc]; fun_prop
      have cz : ∀ k, ContinuousOn (fun q : (Fin 3 → ℝ) × ℝ => (q.2 + S + lf k q.1, ang k q.1)) X := fun k =>
        ContinuousOn.prodMk ((Continuous.continuousOn (by fun_prop)).add (continuousOn_lf k hX20)) (cang k)
      obtain ⟨q, hq, -, -, -, z1, z2⟩ := T (fun k q => F k.succ (q.2 + S + lf k.succ q.1, ang k.succ q.1))
        (fun q => F 0 (q.2 + S + lf 0 q.1, ang 0 q.1)) (fun k => (cF _).comp (cz _) (insec _)) ((cF _).comp (cz _) (insec _))
        (fun q hq k => by
          have := hF k.succ _ (insec k.succ q hq)
          simp only [Fin.cons_succ, asucc] at this ⊢
          convert this using 2; ring)
        (fun q hq => by
          have := hF 0 _ (insec 0 q hq)
          simp only [Fin.cons_zero] at this
          convert this using 2; ring)
      refine ⟨fun k => (q.2 + S + lf k q.1, ang k q.1), fun k => ⟨insec k q hq, Fin.cases z2 z1 k⟩, ?_⟩
      exact square_of_angles (hX20 q hq).1 (hX20 q hq).2 (loc _ hq.1).2.2.1 _

/-! ### Step 2: shortest pairs -/

/-- The pairs `(a, b)` of points of `[u, v]` of the direction `σ = ±1` with `H b - H a ≥ δ`. -/
def Pairs (H : ℝ → ℝ) (u v σ δ : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc u v ∧ q.2 ∈ Icc u v ∧ 0 ≤ σ * (q.2 - q.1) ∧ δ ≤ H q.2 - H q.1}

/-- The length `λ(δ)` of the shortest pair of the direction `σ` in `[u, v]` with the height difference at least `δ`
(`0` if there is no such pair; it is only used if there is one). -/
noncomputable def lam (H : ℝ → ℝ) (u v σ δ : ℝ) : ℝ := sInf ((fun q : ℝ × ℝ => σ * (q.2 - q.1)) '' Pairs H u v σ δ)

theorem lam_le {H : ℝ → ℝ} {u v σ δ : ℝ} {q : ℝ × ℝ} (hq : q ∈ Pairs H u v σ δ) : lam H u v σ δ ≤ σ * (q.2 - q.1) :=
  csInf_le ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact hr.2.2.1⟩ ⟨q, hq, rfl⟩

theorem lam_attained {H : ℝ → ℝ} (cH : Continuous H) {u v σ δ : ℝ} (hne : (Pairs H u v σ δ).Nonempty) :
    ∃ q ∈ Pairs H u v σ δ, σ * (q.2 - q.1) = lam H u v σ δ := by
  have c : IsCompact (Pairs H u v σ δ) := by
    have e : Pairs H u v σ δ = (Icc u v ×ˢ Icc u v) ∩ {q | 0 ≤ σ * (q.2 - q.1) ∧ δ ≤ H q.2 - H q.1} := by
      ext q; simp only [Pairs, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod]; tauto
    rw [e]
    have c1 : IsClosed {q : ℝ × ℝ | 0 ≤ σ * (q.2 - q.1)} := isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {q : ℝ × ℝ | δ ≤ H q.2 - H q.1} := isClosed_le (by fun_prop) (by fun_prop)
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (c1.inter c2)
  obtain ⟨q, hq, e⟩ := (c.image (f := fun q : ℝ × ℝ => σ * (q.2 - q.1)) (by fun_prop)).sInf_mem (hne.image _)
  exact ⟨q, hq, e⟩

theorem uIcc_dir {a b s σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 ≤ σ * (b - a)) (hs : s ∈ uIcc a b) :
    0 ≤ σ * (s - a) ∧ 0 ≤ σ * (b - s) := by
  rcases hσ with rfl | rfl
  · rw [Set.uIcc_of_le (by linarith)] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [Set.uIcc_of_ge (by linarith)] at hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- A shortest pair has the height difference exactly `δ`, and all heights in between are in `[0, δ]`. -/
theorem shortest_pair {H : ℝ → ℝ} (cH : Continuous H) {u v σ δ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) {q : ℝ × ℝ} (hq : q ∈ Pairs H u v σ δ)
    (hmin : ∀ r ∈ Pairs H u v σ δ, σ * (q.2 - q.1) ≤ σ * (r.2 - r.1)) :
    0 < σ * (q.2 - q.1) ∧ H q.2 - H q.1 = δ ∧ ∀ s ∈ uIcc q.1 q.2, H s - H q.1 ∈ Icc 0 δ := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ha, hb, hd, hh⟩ := hq
  simp only at *
  have sub : uIcc a b ⊆ Icc u v := uIcc_subset_Icc ha hb
  have can : ∀ x : ℝ, σ * x = 0 → x = 0 := fun x hx => by rcases hσ with rfl | rfl <;> linarith
  have k1 : ∀ s ∈ uIcc a b, δ ≤ H s - H a → s = b := fun s hs h => by
    have d := uIcc_dir hσ hd hs
    have := hmin (a, s) ⟨ha, sub hs, d.1, h⟩
    simp only at this
    linarith [can (b - s) (by linarith)]
  have k2 : ∀ s ∈ uIcc a b, δ ≤ H b - H s → s = a := fun s hs h => by
    have d := uIcc_dir hσ hd hs
    have := hmin (s, b) ⟨sub hs, hb, d.2, h⟩
    simp only at this
    linarith [can (s - a) (by linarith)]
  have eq : H b - H a = δ := by
    have mem : H a + δ ∈ uIcc (H a) (H b) := by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, e⟩ := intermediate_value_uIcc (cH.continuousOn (s := uIcc a b)) mem
    rw [k1 s hs (by linarith)] at e; linarith
  refine ⟨lt_of_le_of_ne hd fun h => ?_, eq, fun s hs => ⟨?_, ?_⟩⟩
  · have : b = a := by linarith [can (b - a) h.symm]
    rw [this] at eq; linarith
  · by_contra hc
    push Not at hc
    rw [k2 s hs (by linarith)] at hc; linarith
  · by_contra hc
    push Not at hc
    rw [k1 s hs (by linarith)] at hc; linarith

/-- `H` has pairs of the direction `σ` in `[u, v]` that are steeper than every given slope. -/
def Steep (H : ℝ → ℝ) (u v σ : ℝ) : Prop :=
  ∀ S : ℝ, ∃ a ∈ Icc u v, ∃ b ∈ Icc u v, 0 < σ * (b - a) ∧ S * (σ * (b - a)) < H b - H a

theorem halving {H : ℝ → ℝ} {u v σ δ S : ℝ} (hS : 0 < S) (n : ℕ) :
    ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, 0 ≤ σ * (b - a) → S * (σ * (b - a)) ≤ H b - H a → δ ≤ H b - H a →
      σ * (b - a) ≤ 2 ^ n * (2 * δ / S) → ∃ q ∈ Pairs H u v σ δ, σ * (q.2 - q.1) ≤ 2 * δ / S := by
  induction n with
  | zero => exact fun a ha b hb h1 _ h3 h4 => ⟨(a, b), ⟨ha, hb, h1, h3⟩, by simpa using h4⟩
  | succ n ih =>
    intro a ha b hb h1 h2 h3 h4
    by_cases h5 : σ * (b - a) ≤ 2 * δ / S
    · exact ⟨(a, b), ⟨ha, hb, h1, h3⟩, h5⟩
    push Not at h5
    rw [div_lt_iff₀ hS] at h5
    have hm : (a + b) / 2 ∈ Icc u v := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
    have e1 : σ * ((a + b) / 2 - a) = σ * (b - a) / 2 := by ring
    have e2 : σ * (b - (a + b) / 2) = σ * (b - a) / 2 := by ring
    have h6 : σ * (b - a) / 2 ≤ 2 ^ n * (2 * δ / S) := by rw [pow_succ] at h4; linarith
    rcases le_total (S * (σ * (b - a) / 2)) (H ((a + b) / 2) - H a) with h | h
    · exact ih a ha _ hm (by rw [e1]; linarith) (by rw [e1]; exact h) (by linarith) (by rw [e1]; exact h6)
    · exact ih _ hm b hb (by rw [e2]; linarith) (by rw [e2]; linarith) (by linarith) (by rw [e2]; exact h6)

/-- `λ(δ) / δ → 0` if there are pairs steeper than every given slope. -/
theorem lam_small {H : ℝ → ℝ} {u v σ ζ : ℝ} (hs : Steep H u v σ) (hζ : 0 < ζ) :
    ∃ d > 0, ∀ δ, 0 < δ → δ ≤ d → (Pairs H u v σ δ).Nonempty ∧ lam H u v σ δ ≤ ζ * δ := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hs (2 / ζ)
  have hS : 0 < 2 / ζ := by positivity
  refine ⟨H b - H a, (by positivity : 0 < 2 / ζ * (σ * (b - a))).trans h2, fun δ h0 h3 => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (σ * (b - a) / (2 * δ / (2 / ζ))) (one_lt_two : (1:ℝ) < 2)
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨q, hq, hq'⟩ := halving hS n a ha b hb h1.le h2.le h3 hn.le
  refine ⟨⟨q, hq⟩, (lam_le hq).trans (hq'.trans (le_of_eq ?_))⟩
  field_simp

/-! ### The reflection -/

theorem robust_reflect {H : ℝ → ℝ} {u v τ : ℝ} (h : RobustSquare (fun x => H (-x)) u v τ) : RobustSquare H (-v) (-u) τ := by
  obtain ⟨c, hc, ε, hε, h⟩ := h
  let π : Fin 4 → Fin 4 := ![0, 3, 2, 1]
  have ππ : ∀ k, π (π k) = k := fun k => by fin_cases k <;> rfl
  have sec : ∀ p ∈ Sector (fun x => H (-x)) u v τ, (p.1, -p.2) ∈ Sector H (-v) (-u) τ := fun p hp =>
    ⟨⟨neg_le_neg hp.1.2, neg_le_neg hp.1.1⟩, hp.2⟩
  refine ⟨fun k => c (π k), fun k => hc _, ε, hε, fun F cF hF => ?_⟩
  obtain ⟨z, hz, u, v, hne, e1, e2, e3⟩ := h (fun k p => F (π k) (p.1, -p.2)) (fun k => (cF _).comp (by fun_prop) sec) (fun k p hp => by
    have := hF (π k) _ (sec p hp)
    simpa only [ππ] using this)
  refine ⟨fun k => ((z (π k)).1, -(z (π k)).2), fun k => ⟨sec _ (hz (π k)).1, ?_⟩, -v, -u, ?_, ?_, ?_, ?_⟩
  · have := (hz (π k)).2; simpa only [ππ] using this
  · intro h0
    simp only [Prod.mk.injEq, neg_eq_zero] at h0
    exact hne (by rw [h0.1, h0.2])
  all_goals
    simp only [Spiral.polar, Prod.mk.injEq] at e1 e2 e3
    show Spiral.polar _ _ = _
    simp only [Spiral.polar, Real.cos_neg, Real.sin_neg, Prod.mk.injEq]
  · show Real.exp (z 3).1 * Real.cos (z 3).2 = Real.exp (z 0).1 * Real.cos (z 0).2 + -v ∧
      Real.exp (z 3).1 * -Real.sin (z 3).2 = Real.exp (z 0).1 * -Real.sin (z 0).2 + -u
    constructor <;> linarith [e3.1, e3.2]
  · show Real.exp (z 2).1 * Real.cos (z 2).2 = Real.exp (z 0).1 * Real.cos (z 0).2 + -v - -u ∧
      Real.exp (z 2).1 * -Real.sin (z 2).2 = Real.exp (z 0).1 * -Real.sin (z 0).2 + -u + -v
    constructor <;> linarith [e2.1, e2.2]
  · show Real.exp (z 1).1 * Real.cos (z 1).2 = Real.exp (z 0).1 * Real.cos (z 0).2 - -u ∧
      Real.exp (z 1).1 * -Real.sin (z 1).2 = Real.exp (z 0).1 * -Real.sin (z 0).2 + -v
    constructor <;> linarith [e1.1, e1.2]

/-! ### All steps together -/

/-- `q` is a shortest pair of the height `δ`, of length `l`, and no pair of the smaller height `m` is shorter by more than `e`. -/
structure Short (H : ℝ → ℝ) (u v σ δ m e l : ℝ) (q : ℝ × ℝ) : Prop where
  mem : q ∈ Pairs H u v σ δ
  len : σ * (q.2 - q.1) = l
  min : ∀ r ∈ Pairs H u v σ δ, l ≤ σ * (r.2 - r.1)
  reg : ∀ r ∈ Pairs H u v σ m, l - e ≤ σ * (r.2 - r.1)

theorem pairs_neg {H : ℝ → ℝ} {u v σ δ : ℝ} {q : ℝ × ℝ} (h : q ∈ Pairs H u v σ δ) :
    (-q.1, -q.2) ∈ Pairs (fun x => H (-x)) (-v) (-u) (-σ) δ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨neg_le_neg h1.2, neg_le_neg h1.1⟩, ⟨neg_le_neg h2.2, neg_le_neg h2.1⟩, ?_, ?_⟩
  · simp only; linarith
  · simpa only [neg_neg] using h4

theorem Short.neg {H : ℝ → ℝ} {u v σ δ m e l : ℝ} {q : ℝ × ℝ} (h : Short H u v σ δ m e l q) :
    Short (fun x => H (-x)) (-v) (-u) (-σ) δ m e l (-q.1, -q.2) := by
  have back : ∀ {d : ℝ} {r : ℝ × ℝ}, r ∈ Pairs (fun x => H (-x)) (-v) (-u) (-σ) d → (-r.1, -r.2) ∈ Pairs H u v σ d := fun {d r} hr => by
    have := pairs_neg hr; simpa only [neg_neg] using this
  refine ⟨pairs_neg h.mem, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have := h.len; simp only; linarith
  · have := h.min _ (back hr); simp only at this; linarith
  · have := h.reg _ (back hr); simp only at this; linarith

/-- `robust_left` for shortest pairs. -/
theorem robust_short (hB : BrouwerBox 4) {H : ℝ → ℝ} (cH : Continuous H) {w τ p σ l l' δ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 100)
    (hσ : σ = 1 ∨ σ = -1) (osc : ∀ s t, |s - t| ≤ 3 * w → |H s - H t| ≤ τ / 10) (hτ : 1200 * w ≤ τ) (hδτ : δ ≤ τ / 10)
    (hlw : 40 * l ≤ w ^ 2 / 8) (hlδ : 160 * l ≤ δ) (hδ : 0 < δ) (hll : l' ≤ l) {y x : ℝ × ℝ}
    (hy : Short H p (p + w) σ δ (δ - 160 * l) (w / 960 * l) l y) (hx : Short H (p + 2 * w) (p + 3 * w) (-σ) δ (δ - 160 * l) (w / 960 * l) l' x)
    (left : y.1 ≤ p + w / 2) : RobustSquare H p (p + 3 * w) τ := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨y0, y1, y2⟩ := shortest_pair cH hσ hδ hy.mem (by rw [hy.len]; exact hy.min)
  obtain ⟨x0, x1, x2⟩ := shortest_pair cH hσ' hδ hx.mem (by rw [hx.len]; exact hx.min)
  rw [hy.len] at y0; rw [hx.len] at x0
  exact robust_left hB cH hw hw1 hσ (fun s hs => osc s p (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)) hτ hδτ y0 hlw hlδ
    ⟨hy.mem.1.1, left⟩ hy.mem.2.1 hy.len y1 y2 hx.mem.1 hx.mem.2.1 hx.len x0 hll x1 x2
    (fun s hs t ht h1 h2 => hy.reg (s, t) ⟨hs, ht, h1, h2⟩) (fun s hs t ht h1 h2 => hx.reg (s, t) ⟨hs, ht, h1, h2⟩)

/-- **Steps 1 to 5** for a shape `H` that has, in each of the `N` arcs `[i w, (i + 1) w]`, `w = 2π / N`, pairs of both directions that
are steeper than every given slope. -/
theorem robust_square (hB : BrouwerBox 4) {H : ℝ → ℝ} (cH : Continuous H) (pH : Function.Periodic H (2 * Real.pi)) {N : ℕ} {w τ : ℝ}
    (hw : 0 < w) (hNw : N * w = 2 * Real.pi) (hw1 : w ≤ 1 / 100) (hτ : 1200 * w ≤ τ)
    (osc : ∀ s t, |s - t| ≤ 3 * w → |H s - H t| ≤ τ / 10)
    (steep : ∀ i : ℕ, i < N → Steep H (i * w) (i * w + w) 1 ∧ Steep H (i * w) (i * w + w) (-1)) :
    ∃ u, RobustSquare H u (u + 3 * w) τ := by
  have N0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hNw; have := Real.pi_pos; simp at hNw
    · exact h
  have : NeZero N := ⟨N0.ne'⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast N0
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  have hsg : ∀ b, sg b = 1 ∨ sg b = -1 := fun b => by cases b <;> simp [sg]
  have sgn : ∀ b, sg (!b) = -sg b := fun b => by cases b <;> simp [sg]
  let Λ : Fin N × Bool → ℝ → ℝ := fun i δ => lam H ((i.1 : ℕ) * w) ((i.1 : ℕ) * w + w) (sg i.2) δ
  set ε := w / 960 with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := by rw [hε]; linarith
  set ζ := ε / (2 * 160 * (N * 2) ^ 2) with hζ
  have ζ0 : 0 < ζ := by positivity
  have ζ1 : ζ ≤ 1 / 320 := by
    rw [hζ, div_le_iff₀ (by positivity)]
    have : (1:ℝ) ≤ (N * 2) ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have st : ∀ i : Fin N × Bool, Steep H ((i.1 : ℕ) * w) ((i.1 : ℕ) * w + w) (sg i.2) := fun i => by
    obtain ⟨h1, h2⟩ := steep i.1 i.1.2
    rcases i with ⟨i, _ | _⟩
    · exact h2
    · exact h1
  choose d d0 hd using fun i : Fin N × Bool => lam_small (st i) ζ0
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min d
  set δ₀ := min (d i₀) (min (τ / 10) (w ^ 2)) with hδ₀
  have τ0 : 0 < τ := by linarith
  have δ0 : 0 < δ₀ := lt_min (d0 _) (by positivity)
  have δ1 : ∀ i, δ₀ ≤ d i := fun i => (min_le_left _ _).trans (hi₀ i)
  have δ2 : δ₀ ≤ τ / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ₀ ≤ w ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ne : ∀ i : Fin N × Bool, ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, (Pairs H ((i.1 : ℕ) * w) ((i.1 : ℕ) * w + w) (sg i.2) s).Nonempty := fun i s hs =>
    (hd i s (by linarith [hs.1]) (hs.2.trans (δ1 i))).1
  choose mx hmx using fun δ : ℝ => Finite.exists_max fun i : Fin N × Bool => Λ i δ
  have mono : ∀ i, ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, ∀ t ∈ Set.Icc (δ₀ / 2) δ₀, s ≤ t → Λ i s ≤ Λ i t := fun i s _ t ht hst => by
    obtain ⟨q, hq, e⟩ := lam_attained cH (ne i t ht)
    show lam _ _ _ _ _ ≤ lam _ _ _ _ _
    rw [← e]; exact lam_le ⟨hq.1, hq.2.1, hq.2.2.1, hst.trans hq.2.2.2⟩
  have pos : ∀ i, ∀ s ∈ Set.Icc (δ₀ / 2) δ₀, 0 < Λ i s := fun i s hs => by
    obtain ⟨q, hq, e⟩ := lam_attained cH (ne i s hs)
    show 0 < lam _ _ _ _ _
    have s0 : 0 < s := by linarith [hs.1]
    have := (shortest_pair cH (hsg i.2) s0 hq (fun r hr => by rw [e]; exact lam_le hr)).1
    rwa [e] at this
  have top : δ₀ ∈ Set.Icc (δ₀ / 2) δ₀ := ⟨by linarith, le_rfl⟩
  have Ltop : Λ (mx δ₀) δ₀ ≤ ζ * δ₀ := (hd _ δ₀ δ0 (δ1 _)).2
  obtain ⟨δ, hδ, -, reg⟩ := regular_height (lam := Λ) (δ₀ := δ₀) (C := 160) (ε := ε) δ0 (by norm_num) ε0 mono pos (L := fun δ => Λ (mx δ) δ)
    (fun s _ => ⟨hmx s, mx s, rfl⟩) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      calc _ ≤ 2 * 160 * ((N:ℝ) * 2) ^ 2 * (ζ * δ₀) := by gcongr
        _ = ε * δ₀ := by rw [hζ]; field_simp) ε1
  set l := Λ (mx δ) δ with hl
  have lδ₀ : l ≤ ζ * δ₀ := (mono _ δ hδ δ₀ top hδ.2).trans ((hmx δ₀ _).trans Ltop)
  have δpos : 0 < δ := by linarith [hδ.1]
  have l1 : 160 * l ≤ δ := by nlinarith [hδ.1]
  have l2 : 40 * l ≤ w ^ 2 / 8 := by nlinarith
  -- shortest pairs in all arcs, also outside of `[0, 2π]`
  have arc : ∀ (i : ℤ) (b : Bool), ∃ q l', l' ≤ l ∧ Short H (i * w) (i * w + w) (sg b) δ (δ - 160 * l) (ε * l) l' q := fun i b => by
    have hNz : (0:ℤ) < N := by exact_mod_cast N0
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i hNz.ne')
    have hjN : j < N := by have := Int.emod_lt_of_pos i hNz; rw [hj] at this; exact_mod_cast this
    have ei : (i:ℝ) * w = j * w + (i / (N:ℤ) : ℤ) * (2 * Real.pi) := by
      have h1 : (i:ℝ) = (N:ℝ) * ((i / (N:ℤ) : ℤ) : ℝ) + j := by
        have := Int.mul_ediv_add_emod i N
        rw [hj] at this; exact_mod_cast this.symm
      rw [← hNw]; nth_rewrite 1 [h1]; ring
    generalize (i / (N:ℤ) : ℤ) = k at ei
    have per : ∀ x, H (x + k * (2 * Real.pi)) = H x := pH.int_mul k
    have per' : ∀ x, H (x - k * (2 * Real.pi)) = H x := fun x => by have := per (x - k * (2 * Real.pi)); rw [sub_add_cancel] at this; exact this.symm
    have back : ∀ {e : ℝ} {r : ℝ × ℝ}, r ∈ Pairs H (i * w) (i * w + w) (sg b) e →
        (r.1 - k * (2 * Real.pi), r.2 - k * (2 * Real.pi)) ∈ Pairs H (j * w) (j * w + w) (sg b) e := fun {e r} hr => by
      obtain ⟨h1, h2, h3, h4⟩ := hr
      rw [ei] at h1 h2
      refine ⟨⟨by simp only; linarith [h1.1], by simp only; linarith [h1.2]⟩, ⟨by simp only; linarith [h2.1], by simp only; linarith [h2.2]⟩, ?_, ?_⟩
      · simpa only [sub_sub_sub_cancel_right] using h3
      · simpa only [per'] using h4
    let J : Fin N × Bool := (⟨j, hjN⟩, b)
    obtain ⟨q, hq, e⟩ := lam_attained cH (ne J δ hδ)
    have hq : q ∈ Pairs H (j * w) (j * w + w) (sg b) δ := hq
    refine ⟨(q.1 + k * (2 * Real.pi), q.2 + k * (2 * Real.pi)), Λ J δ, hmx δ J, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hq
      rw [ei]
      refine ⟨⟨by simp only; linarith [h1.1], by simp only; linarith [h1.2]⟩, ⟨by simp only; linarith [h2.1], by simp only; linarith [h2.2]⟩, ?_, ?_⟩
      · simpa only [add_sub_add_right_eq_sub] using h3
      · simpa only [per] using h4
    · simpa only [add_sub_add_right_eq_sub] using e
    · have := lam_le (back hr)
      simpa only [sub_sub_sub_cancel_right] using this
    · have := (reg J).trans (lam_le (back hr))
      simpa only [sub_sub_sub_cancel_right] using this
  -- the longest one of the shortest pairs
  obtain ⟨⟨i, b⟩, hib⟩ : ∃ j, mx δ = j := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, Short H (((i:ℕ):ℤ) * w) (((i:ℕ):ℤ) * w + w) (sg b) δ (δ - 160 * l) (ε * l) l y := by
    obtain ⟨y, hy, e⟩ := lam_attained cH (ne (i, b) δ hδ)
    have el : lam H ((i:ℕ) * w) ((i:ℕ) * w + w) (sg b) δ = l := by rw [hl, hib]
    have reg' : lam H ((i:ℕ) * w) ((i:ℕ) * w + w) (sg b) δ - ε * l ≤ lam H ((i:ℕ) * w) ((i:ℕ) * w + w) (sg b) (δ - 160 * l) := reg (i, b)
    rw [el] at e reg'
    refine ⟨y, ?_⟩
    push_cast
    exact ⟨hy, e, fun r hr => by rw [← el]; exact lam_le hr, fun r hr => reg'.trans (lam_le hr)⟩
  generalize ((i:ℕ):ℤ) = I at hy
  rcases le_total y.1 (I * w + w / 2) with h | h
  · obtain ⟨x, l', hl', hx⟩ := arc (I + 2) (!b)
    rw [sgn] at hx
    push_cast at hx
    rw [show ((I:ℝ) + 2) * w = I * w + 2 * w by ring, show (I:ℝ) * w + 2 * w + w = I * w + 3 * w by ring] at hx
    exact ⟨_, robust_short hB cH hw hw1 (hsg b) osc hτ (hδ.2.trans δ2) l2 l1 δpos hl' hy hx h⟩
  · obtain ⟨x, l', hl', hx⟩ := arc (I - 2) (!b)
    rw [sgn] at hx
    push_cast at hx
    have hy' := hy.neg
    have hx' := hx.neg
    set P : ℝ := -(I * w + w) with hP
    rw [show -((I:ℝ) * w) = P + w by rw [hP]; ring] at hy'
    rw [show -(((I:ℝ) - 2) * w + w) = P + 2 * w by rw [hP]; ring, show -(((I:ℝ) - 2) * w) = P + 3 * w by rw [hP]; ring] at hx'
    have hσ' : -sg b = 1 ∨ -sg b = -1 := by rcases hsg b with h | h <;> simp [h]
    have := robust_short hB (cH.comp continuous_neg) hw hw1 hσ' (fun s t hst => osc _ _ (by
      rw [show -s - -t = -(s - t) by ring, abs_neg]; exact hst)) hτ (hδ.2.trans δ2) l2 l1 δpos hl' hy' hx' (by simp only [hP]; linarith)
    refine ⟨-(P + 3 * w), ?_⟩
    have h2 := robust_reflect this
    rwa [show -P = -(P + 3 * w) + 3 * w by ring] at h2

/-- **All shapes with arbitrarily steep pairs in every interval.** Let `H` be continuous and `2π`-periodic, and suppose that every interval contains, for both
directions and every slope, a steeper pair (in the manuscript this follows from the propagation
lemma `lem:propag` if a square-free Jordan curve satisfies `eq:packet` for `e^H` and `H` is not constant). Then for every `τ > 0`
there is a robust square in a sector of an angle at most `1` between the leaves with the levels `0` and `τ`. -/
theorem robust_square_all (hB : BrouwerBox 4) {H : ℝ → ℝ} (cH : Continuous H) (pH : Function.Periodic H (2 * Real.pi))
    (steep : ∀ u v, u < v → Steep H u v 1 ∧ Steep H u v (-1)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ u v, u < v ∧ v ≤ u + 1 ∧ RobustSquare H u v τ := by
  have hpi := Real.pi_pos
  -- uniform continuity
  obtain ⟨r, hr, hu⟩ : ∃ r > 0, ∀ s t, |s - t| < r → |H s - H t| < τ / 10 := by
    have uc := isCompact_Icc.uniformContinuousOn_of_continuous (cH.continuousOn (s := Icc (-1) (2 * Real.pi + 1)))
    obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.1 uc (τ / 10) (by positivity)
    refine ⟨min r 1, by positivity, fun s t hst => ?_⟩
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (a := 2 * Real.pi) (by positivity) s 0
    rw [zsmul_eq_mul, zero_add] at hn
    have h1 := abs_lt.1 (hst.trans_le (min_le_right _ _))
    have := hu (s + n * (2 * Real.pi)) ⟨by linarith [hn.1], by linarith [hn.2]⟩ (t + n * (2 * Real.pi)) ⟨by linarith [hn.1], by linarith [hn.2]⟩
      (by rw [Real.dist_eq, add_sub_add_right_eq_sub]; exact hst.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, pH.int_mul n s, pH.int_mul n t] at this
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / min (min (1 / 100) (τ / 1200)) (r / 4))
  have m0 : 0 < min (min (1 / 100) (τ / 1200)) (r / 4) := by positivity
  have N0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set w := 2 * Real.pi / N with hw
  have w0 : 0 < w := by positivity
  have wm : w ≤ min (min (1 / 100) (τ / 1200)) (r / 4) := by
    rw [hw, div_le_iff₀ N0]; rw [div_lt_iff₀ m0] at hN; linarith
  have w1 : w ≤ 1 / 100 := wm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have w2 : w ≤ τ / 1200 := wm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have w3 : w ≤ r / 4 := wm.trans (min_le_right _ _)
  obtain ⟨u, h⟩ := robust_square hB cH pH w0 (by rw [hw]; field_simp) w1 (by linarith) (fun s t hst => (hu s t (by linarith)).le)
    (fun i _ => steep _ _ (by linarith))
  exact ⟨u, u + 3 * w, by linarith, by linarith, h⟩

/-- A robust square for four continuous curves `r = e^{q_k(θ)}` that are close to the leaves with the levels `c k`. -/
theorem RobustSquare.graphs {H : ℝ → ℝ} {u v τ : ℝ} (h : RobustSquare H u v τ) :
    ∃ c : Fin 4 → ℝ, (∀ k, c k ∈ Ioo 0 τ) ∧ ∃ ε > 0, ∀ q : Fin 4 → ℝ → ℝ, (∀ k, ContinuousOn (q k) (Icc u v)) →
      (∀ k, ∀ t ∈ Icc u v, |q k t - H t - c k| ≤ ε) → ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc u v) ∧
        IsSquare4 (Spiral.polar (Real.exp (q 0 (t 0))) (t 0)) (Spiral.polar (Real.exp (q 1 (t 1))) (t 1))
          (Spiral.polar (Real.exp (q 2 (t 2))) (t 2)) (Spiral.polar (Real.exp (q 3 (t 3))) (t 3)) := by
  obtain ⟨c, hc, ε, hε, h⟩ := h
  refine ⟨c, hc, ε, hε, fun q cq hq => ?_⟩
  obtain ⟨z, hz, sq⟩ := h (fun k p => p.1 - q k p.2) (fun k => continuous_fst.continuousOn.sub ((cq k).comp continuous_snd.continuousOn fun p hp => hp.1))
    (fun k p hp => by
      have := hq k p.2 hp.1
      rw [abs_sub_comm] at this
      convert this using 2; ring)
  have e : ∀ k, q k (z k).2 = (z k).1 := fun k => (sub_eq_zero.1 (hz k).2).symm
  exact ⟨fun k => (z k).2, fun k => (hz k).1.1, by simp only [e]; exact sq⟩

/-! ### Shapes that satisfy the hypotheses -/

/-- A function that grows at `x₀` like `c √x` on one side has steep pairs of this direction. -/
theorem steep_of_sqrt {H : ℝ → ℝ} {u v σ x₀ c K r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) (hr : 0 < r) (h0 : x₀ ∈ Icc u v)
    (hin : ∀ x, 0 < x → x ≤ r → x₀ + σ * x ∈ Icc u v) (h : ∀ x, 0 < x → x ≤ r → c * √x - K * x ≤ H (x₀ + σ * x) - H x₀) : Steep H u v σ := by
  intro S
  set M := |S| + |K| + 1 with hM
  have M0 : 0 < M := by positivity
  set x := min r ((c / (2 * M)) ^ 2) with hx
  have x0 : 0 < x := by positivity
  have xr : x ≤ r := min_le_left _ _
  have q0 : 0 < √x := Real.sqrt_pos.2 x0
  have q1 : √x ≤ c / (2 * M) := by rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
  have q2 : √x * √x = x := Real.mul_self_sqrt x0.le
  have σσ : σ * (x₀ + σ * x - x₀) = x := by rcases hσ with rfl | rfl <;> ring
  refine ⟨x₀, h0, x₀ + σ * x, hin x x0 xr, by rw [σσ]; exact x0, ?_⟩
  rw [σσ]
  refine lt_of_lt_of_le ?_ (h x x0 xr)
  have h1 : (S + K) * √x ≤ M * √x := by
    have : S + K ≤ M := by rw [hM]; linarith [le_abs_self S, le_abs_self K]
    gcongr
  have h2 : M * √x ≤ c / 2 := by
    calc _ ≤ M * (c / (2 * M)) := by gcongr
      _ = c / 2 := by field_simp
  nlinarith

/-- One term of the fractal shape below. -/
noncomputable def bump (n : ℕ) (θ : ℝ) : ℝ := (1 / 2) ^ n * √|Real.sin (3 ^ n * θ)|

theorem bump_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ bump n θ := by unfold bump; positivity

theorem bump_le (n : ℕ) (θ : ℝ) : bump n θ ≤ (1 / 2) ^ n := by
  unfold bump
  have : √|Real.sin (3 ^ n * θ)| ≤ 1 := Real.sqrt_le_one.2 (Real.abs_sin_le_one _)
  exact mul_le_of_le_one_right (by positivity) this

theorem continuous_bump (n : ℕ) : Continuous (bump n) := by unfold bump; fun_prop

/-- At a zero of `sin (ω θ)` the function `√|sin (ω θ)|` grows like a square root. -/
theorem root_grow {ω x₀ y x : ℝ} (hω : 1 ≤ ω) (h0 : ∃ m : ℤ, ω * x₀ = m * Real.pi) (hy : |y| = x) (hx : 0 < x) (hx1 : ω * x ≤ 1) :
    √|Real.sin (ω * x₀)| = 0 ∧ 1 / 2 * √x ≤ √|Real.sin (ω * (x₀ + y))| := by
  obtain ⟨m, hm⟩ := h0
  have ω0 : 0 < ω := by linarith
  constructor
  · rw [hm, Real.sin_int_mul_pi]; simp
  · have e : |Real.sin (ω * (x₀ + y))| = |Real.sin (ω * y)| := by
      rw [mul_add, hm, add_comm, Real.sin_add_int_mul_pi, abs_mul]
      simp
    have z0 : 0 < ω * x := by positivity
    have e2 : |Real.sin (ω * y)| = Real.sin (ω * x) := by
      have pos : 0 ≤ Real.sin (ω * x) := Real.sin_nonneg_of_nonneg_of_le_pi z0.le (by linarith [Real.pi_gt_three])
      rcases abs_eq hx.le |>.1 hy with rfl | rfl
      · exact abs_of_nonneg pos
      · rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg pos]
    rw [e, e2]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hx.le]
    have h2 := Real.sin_gt_sub_cube z0
    have h3 : x ≤ ω * x := le_mul_of_one_le_left hx.le hω
    generalize ω * x = z at *
    have h4 : z ^ 3 ≤ z := by nlinarith [mul_nonneg z0.le (sub_nonneg.2 hx1), mul_nonneg (mul_nonneg z0.le z0.le) (sub_nonneg.2 hx1)]
    linarith

/-- `robust_square` applies to a shape with finitely many root singularities: `H = √|sin 500 θ|`, `N = 1000`, `τ = 12`. -/
example (hB : BrouwerBox 4) : ∃ u, RobustSquare (fun θ => √|Real.sin (500 * θ)|) u (u + 3 * (2 * Real.pi / 1000)) 12 := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have b : ∀ x : ℝ, 0 ≤ √|Real.sin x| ∧ √|Real.sin x| ≤ 1 := fun x => ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (Real.abs_sin_le_one _)⟩
  refine robust_square hB (N := 1000) (by fun_prop) (fun θ => ?_) (by positivity) (by push_cast; ring) (by linarith) (by linarith)
    (fun s t _ => ?_) (fun i _ => ⟨?_, ?_⟩)
  · have : 500 * (θ + 2 * Real.pi) = 500 * θ + (500 : ℕ) * (2 * Real.pi) := by push_cast; ring
    simp only [this, Real.sin_add_nat_mul_two_pi]
  · have h1 := b (500 * s); have h2 := b (500 * t)
    rw [abs_le]; constructor <;> linarith
  · refine steep_of_sqrt (x₀ := i * (2 * Real.pi / 1000)) (c := 1 / 2) (K := 0) (r := 1 / 500) (Or.inl rfl) (by norm_num) (by norm_num)
      ⟨le_rfl, by linarith⟩ (fun x h1 h2 => ⟨by linarith, by linarith⟩) fun x h1 h2 => ?_
    have g := root_grow (ω := 500) (x₀ := i * (2 * Real.pi / 1000)) (y := 1 * x) (by norm_num) ⟨i, by push_cast; ring⟩
      (by rw [one_mul, abs_of_pos h1]) h1 (by linarith)
    rw [g.1]; linarith [g.2]
  · refine steep_of_sqrt (x₀ := i * (2 * Real.pi / 1000) + 2 * Real.pi / 1000) (c := 1 / 2) (K := 0) (r := 1 / 500) (Or.inr rfl) (by norm_num)
      (by norm_num) ⟨by linarith, le_rfl⟩ (fun x h1 h2 => ⟨by linarith, by linarith⟩) fun x h1 h2 => ?_
    have g := root_grow (ω := 500) (x₀ := i * (2 * Real.pi / 1000) + 2 * Real.pi / 1000) (y := -1 * x) (by norm_num) ⟨i + 1, by push_cast; ring⟩
      (by rw [neg_one_mul, abs_neg, abs_of_pos h1]) h1 (by linarith)
    rw [g.1]; linarith [g.2]

/-- The shape `∑ 2⁻ⁿ √|sin 3ⁿ θ|`. It is continuous, `2π`-periodic, and `Steep` in every interval and both directions (`steep_fractal`). It has unbounded
variation on every interval; this is not proved here. -/
noncomputable def fractal (θ : ℝ) : ℝ := ∑' n, bump n θ

theorem summable_bump (θ : ℝ) : Summable fun n => bump n θ :=
  Summable.of_nonneg_of_le (fun n => bump_nonneg n θ) (fun n => bump_le n θ) summable_geometric_two

theorem continuous_fractal : Continuous fractal :=
  continuous_tsum continuous_bump summable_geometric_two fun n θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (bump_nonneg n θ)]; exact bump_le n θ

theorem periodic_fractal : Function.Periodic fractal (2 * Real.pi) := fun θ => by
  refine tsum_congr fun n => ?_
  unfold bump
  have : (3:ℝ) ^ n * (θ + 2 * Real.pi) = 3 ^ n * θ + (3 ^ n : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [this, Real.sin_add_nat_mul_two_pi]

theorem bump_lower (n : ℕ) (x₀ y : ℝ) : bump n x₀ - (1 / 2) ^ n * (3 ^ n / √|Real.sin (3 ^ n * x₀)|) * |y| ≤ bump n (x₀ + y) := by
  unfold bump
  have h1 : |Real.sin (3 ^ n * x₀)| - 3 ^ n * |y| ≤ |Real.sin (3 ^ n * (x₀ + y))| := by
    have h2 := sin_lip (3 ^ n * x₀) (3 ^ n * (x₀ + y))
    rw [show (3:ℝ) ^ n * x₀ - 3 ^ n * (x₀ + y) = -(3 ^ n * y) by ring, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3 ^ n)] at h2
    have h3 := abs_sub_abs_le_abs_sub (Real.sin (3 ^ n * x₀)) (Real.sin (3 ^ n * (x₀ + y)))
    linarith
  generalize |Real.sin (3 ^ n * (x₀ + y))| = A at *
  have B0 := abs_nonneg (Real.sin (3 ^ n * x₀))
  generalize |Real.sin (3 ^ n * x₀)| = B at *
  have key : √B - 3 ^ n / √B * |y| ≤ √A := by
    rcases eq_or_lt_of_le B0 with h | h
    · rw [← h]; simp
    · have q := Real.sqrt_pos.2 h
      have q2 := Real.mul_self_sqrt h.le
      have e : √B - 3 ^ n / √B * |y| = (B - 3 ^ n * |y|) / √B := by field_simp; nlinarith
      rw [e, div_le_iff₀ q]
      rcases le_total A 0 with hA | hA
      · rw [Real.sqrt_eq_zero_of_nonpos hA]; linarith
      · have q3 := Real.mul_self_sqrt hA
        have q4 := Real.sqrt_nonneg A
        have h6 : 0 ≤ 3 ^ n * |y| := by positivity
        rcases le_total (√A) (√B) with h5 | h5
        · linarith [mul_le_mul_of_nonneg_left h5 q4]
        · linarith [mul_le_mul_of_nonneg_right h5 q.le]
  calc _ = (1 / 2) ^ n * (√B - 3 ^ n / √B * |y|) := by ring
    _ ≤ _ := by gcongr

theorem steep_fractal {u v σ : ℝ} (huv : u < v) (hσ : σ = 1 ∨ σ = -1) : Steep fractal u v σ := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * Real.pi / (v - u)) (by norm_num : (1:ℝ) < 3)
  have p0 : (0:ℝ) < 3 ^ k := by positivity
  rw [div_lt_iff₀ (by linarith)] at hk
  set m : ℤ := ⌊3 ^ k * u / Real.pi⌋ + 1 with hm
  set x₀ : ℝ := m * Real.pi / 3 ^ k with hx₀
  have f1 : 3 ^ k * u < m * Real.pi := by
    have := Int.lt_floor_add_one (3 ^ k * u / Real.pi)
    rw [div_lt_iff₀ hpi] at this; rw [hm]; push_cast; exact this
  have f2 : m * Real.pi ≤ 3 ^ k * u + Real.pi := by
    have := Int.floor_le (3 ^ k * u / Real.pi)
    rw [le_div_iff₀ hpi] at this; rw [hm]; push_cast; linarith
  have x1 : u < x₀ := by rw [hx₀, lt_div_iff₀ p0]; linarith
  have x2 : x₀ < v := by rw [hx₀, div_lt_iff₀ p0]; nlinarith
  have zero : ∀ n, k ≤ n → ∃ m' : ℤ, 3 ^ n * x₀ = m' * Real.pi := fun n hn => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨3 ^ j * m, ?_⟩
    rw [hx₀, pow_add]; push_cast; field_simp
  set r := min (min (x₀ - u) (v - x₀)) (1 / 3 ^ k) with hr
  have r1 : r ≤ x₀ - u := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ v - x₀ := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r ≤ 1 / 3 ^ k := min_le_right _ _
  have r0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  refine steep_of_sqrt (x₀ := x₀) (c := (1 / 2) ^ k * (1 / 2)) (K := ∑ n ∈ Finset.range k, (1 / 2) ^ n * (3 ^ n / √|Real.sin (3 ^ n * x₀)|)) (r := r) hσ
    (by positivity) r0 ⟨x1.le, x2.le⟩ (fun x hx hxr => ?_) (fun x hx hxr => ?_)
  · rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hy : |σ * x| = x := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hx]
  have hx1 : 3 ^ k * x ≤ 1 := by
    have := hxr.trans r3; rw [le_div_iff₀ p0] at this; linarith
  have g := mul_le_mul_of_nonneg_left (root_grow (one_le_pow₀ (by norm_num)) (zero k le_rfl) hy hx hx1).2
    (by positivity : (0:ℝ) ≤ (1 / 2) ^ k)
  change _ ≤ bump k (x₀ + σ * x) at g
  have low : ∑ n ∈ Finset.range (k + 1), bump n (x₀ + σ * x) ≤ fractal (x₀ + σ * x) :=
    (summable_bump _).sum_le_tsum _ fun n _ => bump_nonneg n _
  have eq0 : fractal x₀ = ∑ n ∈ Finset.range k, bump n x₀ := tsum_eq_sum fun n hn => by
    obtain ⟨m', hm'⟩ := zero n (by simpa using hn)
    unfold bump; rw [hm', Real.sin_int_mul_pi]; simp
  have sm : ∑ n ∈ Finset.range k, bump n x₀ - (∑ n ∈ Finset.range k, (1 / 2) ^ n * (3 ^ n / √|Real.sin (3 ^ n * x₀)|)) * x ≤
      ∑ n ∈ Finset.range k, bump n (x₀ + σ * x) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun n _ => by have := bump_lower n x₀ (σ * x); rwa [hy] at this
  rw [Finset.sum_range_succ] at low
  rw [eq0]
  linarith

/-- **The hypotheses of `robust_square_all` can be satisfied**: every packet of the shape `fractal` has a robust square. -/
theorem robust_square_fractal (hB : BrouwerBox 4) {τ : ℝ} (hτ : 0 < τ) : ∃ u v, u < v ∧ v ≤ u + 1 ∧ RobustSquare fractal u v τ :=
  robust_square_all hB continuous_fractal periodic_fractal (fun _ _ h => ⟨steep_fractal h (Or.inl rfl), steep_fractal h (Or.inr rfl)⟩) hτ

/-- If one of the two hypotheses `Steep` fails, `H` is a monotone function plus a linear one on `[u, v]`; so it has bounded variation there (this last
remark is not proved here). This is the link to the propagation lemma `lem:propag`, which is not formalized: if a square-free Jordan curve satisfies
`eq:packet` for `g = e^H` and `g` is not constant, then `Steep` holds for every interval and both directions. -/
theorem steep_or {H : ℝ → ℝ} {u v : ℝ} :
    (Steep H u v 1 ∨ ∃ S, AntitoneOn (fun θ => H θ - S * θ) (Icc u v)) ∧ (Steep H u v (-1) ∨ ∃ S, MonotoneOn (fun θ => H θ + S * θ) (Icc u v)) := by
  constructor
  · by_cases h : Steep H u v 1
    · exact Or.inl h
    right
    unfold Steep at h
    push Not at h
    obtain ⟨S, h⟩ := h
    refine ⟨S, fun a ha b hb hab => ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    · have := h a ha b hb (by linarith)
      simp only; linarith
  · by_cases h : Steep H u v (-1)
    · exact Or.inl h
    right
    unfold Steep at h
    push Not at h
    obtain ⟨S, h⟩ := h
    refine ⟨S, fun a ha b hb hab => ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    · have := h b hb a ha (by linarith)
      simp only; linarith

/-! ### Examples for the single steps -/

/-- `transfer` with `h k s = s` on `[0, 1]`, `e = 0` and `Q = ρ`: here the first alternative is false, and the theorem gives the robust zero. -/
example (hB : BrouwerBox 4) : ∃ c₀, ∃ ε > 0, ∀ (G : Fin 3 → (Fin 3 → ℝ) × ℝ → ℝ) (M : (Fin 3 → ℝ) × ℝ → ℝ),
    (∀ k, ContinuousOn (G k) (Box3 (fun _ => 0) (fun _ => 1) 1 1)) → ContinuousOn M (Box3 (fun _ => 0) (fun _ => 1) 1 1) →
    (∀ p ∈ Box3 (fun _ => 0) (fun _ => 1) 1 1, ∀ k, |G k p - (p.2 + 0 - p.1 k)| ≤ ε) →
    (∀ p ∈ Box3 (fun _ => 0) (fun _ => 1) 1 1, |M p - (p.2 - c₀)| ≤ ε) →
    ∃ p ∈ Box3 (fun _ => 0) (fun _ => 1) 1 1, (∀ k, p.1 k ≠ 0 ∧ p.1 k ≠ 1) ∧ -1 < p.2 ∧ p.2 < 1 + 1 ∧ (∀ k, G k p = 0) ∧ M p = 0 := by
  rcases transfer hB (a := fun _ => 0) (b := fun _ => 1) (δ := 1) (η := 0) (L := 1) le_rfl one_pos (by norm_num) (h := fun _ s => s)
    (fun _ => continuousOn_id) (fun _ s hs => by rwa [Set.uIcc_of_le zero_le_one] at hs) (fun _ => rfl) (fun _ => rfl) (e := fun _ _ => 0)
    (fun _ => continuousOn_const) (fun _ _ _ => by simp) (Q := fun p => p.2) continuous_snd.continuousOn with
    ⟨p, _, p', _, _, _, _, _, h1, h2, _, _, h3⟩ | h
  · exfalso; linarith
  · exact h

/-- The square with the angles `1/50, 1/50, 0` of `v₁, v₂, v₃`, for `|v₂| = 1`. -/
example : IsSquare4 (Spiral.polar (Real.exp (0 + lf 0 ![1 / 50, 1 / 50, 0])) (ang 0 ![1 / 50, 1 / 50, 0]))
    (Spiral.polar (Real.exp (0 + lf 1 ![1 / 50, 1 / 50, 0])) (1 / 50)) (Spiral.polar (Real.exp (0 + 0)) (1 / 50))
    (Spiral.polar (Real.exp (0 + lf 3 ![1 / 50, 1 / 50, 0])) 0) :=
  square_of_angles (s := ![1 / 50, 1 / 50, 0]) (by simp) (by simp; norm_num) (by simp) 0

/-- `kap_bounds` for the arcs of length `1 / 100`. -/
example : 1 / 100 ≤ kap (-(1 / 50)) ∧ kap (-(1 / 50)) ≤ 1 / 4 :=
  have h := kap_bounds (β := -(1 / 50)) (w := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨h.1, h.2.1⟩

/-- `fourth_angle` for a displacement of all three angles. -/
example : ∃ p R, |p| ≤ 40 ∧ |R| ≤ 2 * 40 * (1 / 1000 : ℝ) ^ 2 ∧
    ang 0 ![1 / 50, 1 / 50 + 1 / 1000, 1 / 1000] - ang 0 ![1 / 50, 1 / 50, 0] = p * (0 - 1 / 1000) + kap (0 - 1 / 50) * (1 / 1000) +
      (1 - kap (0 - 1 / 50)) * (1 / 1000) + R := by
  obtain ⟨p, R, h1, h2, h3⟩ := fourth_angle (s := ![1 / 50, 1 / 50, 0]) (t := ![1 / 50, 1 / 50 + 1 / 1000, 1 / 1000]) (s' := ![1 / 50, 1 / 50, 0])
    (l := 1 / 1000) (by norm_num) rfl (by simp; norm_num) (all3 (by norm_num) (by norm_num) (by norm_num))
    (all3 (by norm_num) (by norm_num [abs_le]) (by norm_num [abs_le])) (all3 (by norm_num) (by norm_num [abs_le]) (by norm_num [abs_le]))
  refine ⟨p, R, h1, h2, h3.trans ?_⟩
  simp only [Matrix.cons_val]
  ring

end transfer

/-! ### Non-vacuity -/

/-- `regular_height` applies to the lengths `δ ^ 2`, `2 δ ^ 2` (a function with the exponent `1 / 2`). -/
example : ∃ δ ∈ Set.Icc ((1 / 1000 : ℝ) / 2) (1 / 1000), (1 / 1000 : ℝ) / 2 ≤ δ - 1 * (2 * δ ^ 2) ∧
    ∀ i : Fin 2, ((i : ℝ) + 1) * δ ^ 2 - 1 / 10 * (2 * δ ^ 2) ≤ ((i : ℝ) + 1) * (δ - 1 * (2 * δ ^ 2)) ^ 2 := by
  refine regular_height (lam := fun (i : Fin 2) δ => ((i : ℝ) + 1) * δ ^ 2) (L := fun δ => 2 * δ ^ 2) (by norm_num) one_pos (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num)
  · rintro i s ⟨h1, _⟩ t ⟨_, _⟩ h
    have : 0 ≤ s := by linarith
    gcongr
  · rintro i s ⟨h1, _⟩
    have : 0 < s := by linarith
    positivity
  · rintro s ⟨h1, _⟩
    refine ⟨fun i => ?_, 1, by norm_num⟩
    have : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    nlinarith [sq_nonneg s]

/-- `new_pair_shorter` with explicit numbers: `x` and `y` of the same length and opposite directions. -/
example : 0 < (1 : ℝ) * (-(1 / 1000) - -(1 / 1000)) + 1 / 10 * -(1 / 1000) + (1 - 1 / 10) * (1 / 1000) + 0 ∧
    (1 : ℝ) * (-(1 / 1000) - -(1 / 1000)) + 1 / 10 * -(1 / 1000) + (1 - 1 / 10) * (1 / 1000) + 0 ≤ (1 - 1 / 10 / 2) * (1 / 1000) :=
  new_pair_shorter (ε := 0) (C := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `hasDerivAt_turn` at `β = 0`, and `kappa_bounds` for `T = 1/4`. -/
example : HasDerivAt turn 1 0 := by simpa using hasDerivAt_turn (β := 0) (by simp) (by simp)

example : (1 / 4 : ℝ) ≤ 1 - (1 + (-(1 / 4)) ^ 2) / (1 - 2 * (-(1 / 4)) + 2 * (-(1 / 4)) ^ 2) :=
  (kappa_bounds (by norm_num) (by norm_num)).1

/-- `displacement` for `h x = x` on `[0, 1]`. -/
example : |(1:ℝ) - 0| ≤ 1 ∧ ((1:ℝ) - 0 * 1 ≤ 1 * (1 - 0) ∨ (1:ℝ) ≤ 2 * 0 * 1) :=
  displacement (h := fun x => x) (a := 0) (b := 1) (μ := 1) (l' := 1) (l := 1) (ε := 0) (m := 1) (s := 0) (t := 1) (Or.inl rfl) (by norm_num)
    (by simp) (by simp) one_pos (fun s _ t _ _ h => by have h' : (1:ℝ) ≤ t - s := h; linarith) (by norm_num) (by norm_num) (by norm_num)

open InscribedSquare in
/-- `RobustSquare.graphs` applies to `fractal`: the leaves with the levels `c k` themselves are such curves, so they have a square. -/
example (hB : BrouwerBox 4) : ∃ c : Fin 4 → ℝ, (∀ k, c k ∈ Set.Ioo 0 1) ∧ ∃ t : Fin 4 → ℝ,
    IsSquare4 (Spiral.polar (Real.exp (fractal (t 0) + c 0)) (t 0)) (Spiral.polar (Real.exp (fractal (t 1) + c 1)) (t 1))
      (Spiral.polar (Real.exp (fractal (t 2) + c 2)) (t 2)) (Spiral.polar (Real.exp (fractal (t 3) + c 3)) (t 3)) := by
  obtain ⟨u, v, -, -, h⟩ := robust_square_fractal hB one_pos
  obtain ⟨c, hc, ε, hε, h⟩ := h.graphs
  obtain ⟨t, -, sq⟩ := h (fun k θ => fractal θ + c k) (fun k => (continuous_fractal.add continuous_const).continuousOn)
    (fun k θ _ => by simpa using hε.le)
  exact ⟨c, hc, t, sq⟩

end AllShapes

#print axioms AllShapes.regular_height
#print axioms AllShapes.hasDerivAt_turn
#print axioms AllShapes.kappa_bounds
#print axioms AllShapes.new_pair_shorter

#print axioms AllShapes.transfer
#print axioms AllShapes.square_of_angles
#print axioms AllShapes.hasDerivAt_Phi
#print axioms AllShapes.lf_lip
#print axioms AllShapes.fourth_angle
#print axioms AllShapes.kap_bounds
#print axioms AllShapes.displacement
#print axioms AllShapes.robust_left
#print axioms AllShapes.shortest_pair
#print axioms AllShapes.lam_small
#print axioms AllShapes.robust_reflect
#print axioms AllShapes.robust_short
#print axioms AllShapes.robust_square
#print axioms AllShapes.robust_square_all
#print axioms AllShapes.RobustSquare.graphs
#print axioms AllShapes.steep_or
#print axioms AllShapes.steep_fractal
#print axioms AllShapes.robust_square_fractal
