module

public import OuterExit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Slow growth of ordered paths, and packets of comparable pitch

Lemmas `lem:tr-sign`, `lem:tr-growth`, Definition `def:tr-mon`, Theorem `thm:tr-A`, Corollary `cor:tr-packet` and Corollary `cor:tr-J1` (1) of the
manuscript. A level of a path in `ℂ \ {0}` is a continuous argument (`OuterExit.IsLevel`).

* `one_sign'`, `one_sign`: Lemma `lem:tr-sign` (1), (2). In (2) the point `s₀` is the first and `s` the last parameter of `Λ 0`; as the parameter intervals are
  arbitrary and may be reversed, this is the general case. `exists_over`: over every parameter there is a point of `Z`.
* `growth`: Lemma `lem:tr-growth`.
* `Increasing`, `Fm`: `ω`-increasing paths (Definition `def:tr-mon`) and the function `F(u) = max {|Λ(t)|² : θ(t) ≤ u}`. `increasing_graph`: a graph
  `|z|² = P(θ)`, `P > 0` continuous and nondecreasing, is `0`-increasing.
* `slow_growth`: Theorem `thm:tr-A` (1), (2), (3), for every `ω ≥ 0`.
* `Packet`, `Hc`, `packet_slow`: Corollary `cor:tr-packet`. `last_doubling`: its last step.
* `few_pieces`, `few_turns`: the counting argument of Lemma `lem:tr-few`.
* `jordan_packet`: Corollary `cor:tr-J1` (1), in the form "`γ` has an inscribed square or `N` is bounded". `jordan_packet_uniform`: one bound `N₀` for all
  packets with bounded `K`, `C`, `N p / F(lam)`, about all points `x`, if `γ` has no inscribed square.

Witnesses, all with `ω = 0` (`K = 0`): arcs `√u e^{iu}` of Fermat's spiral (`farc`), with `F(u) = u`, no four vertices of a square, and `C = 1`, `p = 2 π`. `witness_slow_growth`,
`witness_packet`, `witness_jordan` (with the explicit Jordan curve `witCurve2`) show that all hypotheses of `slow_growth`, `packet_slow` and `jordan_packet` hold.
In the first one `u_s = u₀`; the second alternative of (c) has no separate witness. In `witness_jordan` the packet has two turns, so the bound itself says
nothing there. For `jordan_packet_uniform` there is no witness: whether a Jordan curve without inscribed squares exists is the open problem.

Differences from the text.
* The text uses the mapping degree for `lem:tr-sign`. Here it is derived from the four paths lemma.
* The hypothesis `l' > 0` of the text follows from the others (`B ≥ A`, `L₁ > 0`, `η ≤ 1/40`). In `lem:tr-growth` `L₂ ≥ 0` is enough in place of `L₂ ≥ L₁`.
* In `cor:tr-packet` the number `H = C (1 + ln C + N p / F(lam))` is replaced by the smaller number `C (1 + N p / F(lam))`.
* In `cor:tr-J1` (1) the number `n` depends on `γ` and `X` only, but it is not identified with the number `n(γ, √(2X))` of the text.

Assumed: Brouwer's fixed point theorem for boxes in `ℝ⁴` (`BrouwerBox 4`, a typed hypothesis).

Not formalized: the function `f` and `ω`-decreasing paths, Corollaries `cor:tr-ring` and `cor:tr-packetin`, Theorems `thm:tr-in`, `thm:tr-C`, `thm:tr-B`, `thm:tr-D`,
Corollary `cor:tr-J1` (2) and its last statement about sequences `x_k`, `R_k`, and the later corollaries about Jordan curves.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set
open Complex (I)

namespace InscribedSquare.SlowGrowth

open Nonround (SqC)
open OuterExit

/-! ### Lemma `lem:tr-sign` -/

/-- Over every parameter `s` of `Λ 0` there is a point of `Z` (from condition (i) of the four paths lemma only). -/
theorem exists_over (hB : BrouwerBox 4) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : Fin 4 → ℝ → ℂ} {θ : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ}
    {n : Fin 4 → ℤ} (hΛ : ∀ k, IsLevel (Λ k) (θ k) (uIcc (a k) (b k))) (hn : n 0 = 0)
    (lo : ∀ k ≠ 0, ∀ s ∈ uIcc (a 0) (b 0), θ k (a k) + 2 * Real.pi * n k < θ 0 s - beta κ)
    (hi : ∀ k ≠ 0, ∀ s ∈ uIcc (a 0) (b 0), θ 0 s + beta κ < θ k (b k) + 2 * Real.pi * n k) {s : ℝ} (hs : s ∈ uIcc (a 0) (b 0)) :
    ∃ t ∈ ZSet κ Λ θ a b n, t 0 = s := by
  by_contra hcon
  push Not at hcon
  let a' : Fin 4 → ℝ := Function.update a 0 s
  let b' : Fin 4 → ℝ := Function.update b 0 s
  have a0 : a' 0 = s := Function.update_self ..
  have b0 : b' 0 = s := Function.update_self ..
  have ak : ∀ k ≠ 0, a' k = a k := fun k hk => Function.update_of_ne hk ..
  have bk : ∀ k ≠ 0, b' k = b k := fun k hk => Function.update_of_ne hk ..
  have sub : ∀ k, uIcc (a' k) (b' k) ⊆ uIcc (a k) (b k) := fun k => by
    by_cases hk : k = 0
    · rw [hk, a0, b0, uIcc_self]; exact singleton_subset_iff.2 hs
    · rw [ak k hk, bk k hk]
  have e : ∀ t, t ∉ ZSet κ Λ θ a' b' n := fun t ht => by
    refine hcon t ⟨fun k => sub k (ht.1 k), ht.2⟩ ?_
    have := ht.1 0
    rw [a0, b0, uIcc_self] at this; exact this
  obtain ⟨t, ht, -⟩ := four_paths hB hκ hκ1 (a := a') (b := b') (n := n) (fun k => (hΛ k).mono (sub k)) hn
    (fun k hk r hr => by rw [ak k hk]; exact lo k hk r (sub 0 hr)) (fun k hk r hr => by rw [bk k hk]; exact hi k hk r (sub 0 hr))
    (fun t ht => absurd ht (e t)) (Or.inl ⟨fun t ht => absurd ht (e t), fun t ht => absurd ht (e t)⟩)
  exact e t ht

/-- **One sign** (Lemma `lem:tr-sign` (2)). Assume condition (i) of the four paths lemma, and `E ≠ 0` on `Z`. If `E < 0` at all points of `Z` over the
first parameter `a 0`, then over the parameter `b 0` there is a point of `Z` with `E < 0`; the same for `E > 0`. (The two ends stand for any two
parameters, since `Λ 0` can be restricted.) -/
theorem one_sign (hB : BrouwerBox 4) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : Fin 4 → ℝ → ℂ} {θ : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ}
    {n : Fin 4 → ℤ} (hΛ : ∀ k, IsLevel (Λ k) (θ k) (uIcc (a k) (b k))) (hn : n 0 = 0)
    (lo : ∀ k ≠ 0, ∀ s ∈ uIcc (a 0) (b 0), θ k (a k) + 2 * Real.pi * n k < θ 0 s - beta κ)
    (hi : ∀ k ≠ 0, ∀ s ∈ uIcc (a 0) (b 0), θ 0 s + beta κ < θ k (b k) + 2 * Real.pi * n k)
    (h0 : ∀ t ∈ ZSet κ Λ θ a b n, flag Λ t ≠ 0) :
    ((∀ t ∈ ZSet κ Λ θ a b n, t 0 = a 0 → flag Λ t < 0) → ∃ t ∈ ZSet κ Λ θ a b n, t 0 = b 0 ∧ flag Λ t < 0) ∧
    ((∀ t ∈ ZSet κ Λ θ a b n, t 0 = a 0 → 0 < flag Λ t) → ∃ t ∈ ZSet κ Λ θ a b n, t 0 = b 0 ∧ 0 < flag Λ t) := by
  constructor <;> intro h1 <;> by_contra hcon <;> push Not at hcon
  · obtain ⟨t, ht, e, -⟩ := four_paths hB hκ hκ1 hΛ hn lo hi (fun t ht e => absurd e (h0 t ht))
      (Or.inl ⟨h1, fun t ht e => lt_of_le_of_ne (hcon t ht e) (h0 t ht).symm⟩)
    exact h0 t ht e
  · obtain ⟨t, ht, e, -⟩ := four_paths hB hκ hκ1 hΛ hn lo hi (fun t ht e => absurd e (h0 t ht))
      (Or.inr ⟨h1, fun t ht e => lt_of_le_of_ne (hcon t ht e) (h0 t ht)⟩)
    exact h0 t ht e

/-- Lemma `lem:tr-sign` (1): if `E ≠ 0` on `Z`, then either over every parameter there is a point of `Z` with `E > 0`, or over every parameter there is
one with `E < 0`. -/
theorem one_sign' (hB : BrouwerBox 4) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : Fin 4 → ℝ → ℂ} {θ : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ}
    {n : Fin 4 → ℤ} (hΛ : ∀ k, IsLevel (Λ k) (θ k) (uIcc (a k) (b k))) (hn : n 0 = 0)
    (lo : ∀ k ≠ 0, ∀ s ∈ uIcc (a 0) (b 0), θ k (a k) + 2 * Real.pi * n k < θ 0 s - beta κ)
    (hi : ∀ k ≠ 0, ∀ s ∈ uIcc (a 0) (b 0), θ 0 s + beta κ < θ k (b k) + 2 * Real.pi * n k)
    (h0 : ∀ t ∈ ZSet κ Λ θ a b n, flag Λ t ≠ 0) :
    (∀ s ∈ uIcc (a 0) (b 0), ∃ t ∈ ZSet κ Λ θ a b n, t 0 = s ∧ 0 < flag Λ t) ∨
    (∀ s ∈ uIcc (a 0) (b 0), ∃ t ∈ ZSet κ Λ θ a b n, t 0 = s ∧ flag Λ t < 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨s, hs, h1⟩, s', hs', h2⟩ := hcon
  let a' : Fin 4 → ℝ := Function.update a 0 s
  let b' : Fin 4 → ℝ := Function.update b 0 s'
  have a0 : a' 0 = s := Function.update_self ..
  have b0 : b' 0 = s' := Function.update_self ..
  have ak : ∀ k ≠ 0, a' k = a k := fun k hk => Function.update_of_ne hk ..
  have bk : ∀ k ≠ 0, b' k = b k := fun k hk => Function.update_of_ne hk ..
  have sub : ∀ k, uIcc (a' k) (b' k) ⊆ uIcc (a k) (b k) := fun k => by
    by_cases hk : k = 0
    · rw [hk, a0, b0]; exact uIcc_subset_uIcc hs hs'
    · rw [ak k hk, bk k hk]
  have subZ : ∀ t ∈ ZSet κ Λ θ a' b' n, t ∈ ZSet κ Λ θ a b n := fun t ht => ⟨fun k => sub k (ht.1 k), ht.2⟩
  obtain ⟨t, ht, e, h⟩ := (one_sign hB hκ hκ1 (a := a') (b := b') (n := n) (fun k => (hΛ k).mono (sub k)) hn
    (fun k hk r hr => by rw [ak k hk]; exact lo k hk r (sub 0 hr)) (fun k hk r hr => by rw [bk k hk]; exact hi k hk r (sub 0 hr))
    (fun t ht => h0 t (subZ t ht))).1 (fun t ht e => lt_of_le_of_ne (h1 t (subZ t ht) (e.trans a0)) (h0 t (subZ t ht)))
  exact absurd h (not_lt.2 (h2 t (subZ t ht) (e.trans b0)))

/-- A point of `Z` with `E = 0` and `|ξ| ≤ κ` gives a square or four equal points. -/
theorem square_at {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : Fin 4 → ℝ → ℂ} {θ : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ} {n : Fin 4 → ℤ}
    (hΛ : ∀ k, IsLevel (Λ k) (θ k) (uIcc (a k) (b k))) {t : Fin 4 → ℝ} (tZ : t ∈ ZSet κ Λ θ a b n) (he : flag Λ t = 0)
    (hx : ‖xiAt Λ t‖ ≤ κ) : SqC (Λ 0 (t 0)) (Λ 1 (t 1)) (Λ 2 (t 2)) (Λ 3 (t 3)) ∨ ∀ k, Λ k (t k) = Λ 0 (t 0) := by
  have hc := clamp_eq hκ hx
  have pr : ∀ k, ∀ s ∈ uIcc (a k) (b k), 0 < ‖Λ k s‖ ^ 2 := fun k s hs => by
    have := norm_pos_iff.2 ((hΛ k).ne s hs); positivity
  have hM : 0 < ‖Λ 1 (t 1)‖ ^ 2 + ‖Λ 3 (t 3)‖ ^ 2 := add_pos (pr 1 _ (tZ.1 1)) (pr 3 _ (tZ.1 3))
  obtain ⟨m, v, -, hv, hk⟩ := square_of_moduli hM (hx.trans_lt hκ1) (θ 0 (t 0))
  have hmod : ∀ k, moduli (‖Λ 0 (t 0)‖ ^ 2) (‖Λ 1 (t 1)‖ ^ 2) (‖Λ 3 (t 3)‖ ^ 2) k = ‖Λ k (t k)‖ ^ 2 := fun k => by
    unfold flag at he
    fin_cases k <;> simp [moduli]
    linarith
  have hz : ∀ k : Fin 4, Λ k (t k) = m + I ^ (k : ℕ) * v := fun k => by
    rw [(hk k).2, hmod k, Real.sqrt_sq (norm_nonneg _), (hΛ k).polar _ (tZ.1 k), tZ.2 k, hc]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n k, by simp only [xiAt]; push_cast; ring⟩
  by_cases h0 : v = 0
  · right; intro k; rw [hz k, hz 0, h0]; simp
  · left; exact sqC_of_center h0 (z := fun k => Λ k (t k)) hz

/-! ### Lemma `lem:tr-growth` -/

/-- **Growth** (Lemma `lem:tr-growth`), with `1 + 2 η = 2 L₂ / L₁ - 1` and `P₀ = F(v₀ - L₁ - L₂)`: if `F` is nondecreasing and
`F(v) ≤ 2 F(v - L₁) - F(v - L₁ - L₂)` for `v₀ ≤ v ≤ v₁`, then `y = F - P₀` satisfies `y(w + L₁/2) ≤ (1 + 2 η) y(w) + 2 (F(v₀) - P₀)` for
`v₀ - L₁ ≤ w ≤ v₁ - L₁`. -/
theorem growth {F : ℝ → ℝ} {v₀ v₁ L₁ L₂ : ℝ} (h1 : 0 < L₁) (h2 : 0 ≤ L₂) (hF : MonotoneOn F (Icc (v₀ - L₁ - L₂) v₁))
    (hC : ∀ v ∈ Icc v₀ v₁, F v ≤ 2 * F (v - L₁) - F (v - L₁ - L₂)) {w : ℝ} (hw : w ∈ Icc (v₀ - L₁) (v₁ - L₁)) :
    F (w + L₁ / 2) - F (v₀ - L₁ - L₂) ≤
      (1 + 2 * (L₂ / L₁ - 1)) * (F w - F (v₀ - L₁ - L₂)) + 2 * (F v₀ - F (v₀ - L₁ - L₂)) := by
  obtain ⟨hw0, hw1⟩ := hw
  set P₀ := F (v₀ - L₁ - L₂) with hP
  set y : ℝ → ℝ := fun t => F t - P₀ with hy
  have ym : MonotoneOn y (Icc (v₀ - L₁ - L₂) v₁) := fun a ha b hb h => sub_le_sub_right (hF ha hb h) _
  have ii : ∀ a b, v₀ - L₁ - L₂ ≤ a → a ≤ b → b ≤ v₁ → IntervalIntegrable y MeasureTheory.volume a b := fun a b h h' h'' =>
    MonotoneOn.intervalIntegrable (by rw [uIcc_of_le h']; exact ym.mono (Icc_subset_Icc h h''))
  have up : ∀ a b, v₀ - L₁ - L₂ ≤ a → a ≤ b → b ≤ v₁ → ∫ t in a..b, y t ≤ (b - a) * y b := fun a b h h' h'' => by
    have := intervalIntegral.integral_mono_on h' (ii a b h h' h'') (intervalIntegrable_const (c := y b))
      (fun t ht => ym ⟨h.trans ht.1, ht.2.trans h''⟩ ⟨h.trans h', h''⟩ ht.2)
    simpa using this
  have dn : ∀ a b, v₀ - L₁ - L₂ ≤ a → a ≤ b → b ≤ v₁ → (b - a) * y a ≤ ∫ t in a..b, y t := fun a b h h' h'' => by
    have := intervalIntegral.integral_mono_on h' (intervalIntegrable_const (c := y a)) (ii a b h h' h'')
      (fun t ht => ym ⟨h, h'.trans h''⟩ ⟨h.trans ht.1, ht.2.trans h''⟩ ht.1)
    simpa using this
  have y0 : y (v₀ - L₁ - L₂) = 0 := sub_self _
  have v01 : v₀ ≤ w + L₁ := by linarith
  -- the integrated inequality
  have key : (∫ t in v₀..(w + L₁), y t) + ∫ t in (v₀ - L₁ - L₂)..(w - L₂), y t ≤ 2 * ∫ t in (v₀ - L₁)..w, y t := by
    have s1 : ∀ d, 0 ≤ d → d ≤ L₁ + L₂ → IntervalIntegrable (fun t => y (t - d)) MeasureTheory.volume v₀ (w + L₁) := fun d h h' => by
      refine MonotoneOn.intervalIntegrable ?_
      rw [uIcc_of_le v01]
      exact fun a ha b hb hab => ym ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
    have e1 : ∫ t in v₀..(w + L₁), y (t - L₁) = ∫ t in (v₀ - L₁)..w, y t := by
      rw [intervalIntegral.integral_comp_sub_right (fun t => y t)]; congr 1; ring
    have e2 : ∫ t in v₀..(w + L₁), y (t - (L₁ + L₂)) = ∫ t in (v₀ - L₁ - L₂)..(w - L₂), y t := by
      rw [intervalIntegral.integral_comp_sub_right (fun t => y t)]; congr 1 <;> ring
    rw [← e1, ← e2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ii _ _ (by linarith) v01 (by linarith)) (s1 _ (by linarith) le_rfl)]
    refine intervalIntegral.integral_mono_on v01 ((ii _ _ (by linarith) v01 (by linarith)).add (s1 _ (by linarith) le_rfl))
      ((s1 L₁ h1.le (by linarith)).const_mul 2) fun t ht => ?_
    have := hC t ⟨ht.1, by linarith [ht.2]⟩
    simp only [hy, ← sub_sub]; linarith
  -- telescoping
  have ad : ∀ a b c, v₀ - L₁ - L₂ ≤ a → a ≤ b → b ≤ c → c ≤ v₁ → (∫ t in a..b, y t) + ∫ t in b..c, y t = ∫ t in a..c, y t :=
    fun a b c h h' h'' h3 => intervalIntegral.integral_add_adjacent_intervals (ii _ _ h h' (h''.trans h3)) (ii _ _ (h.trans h') h'' h3)
  have t1 := ad (v₀ - L₁ - L₂) v₀ (w + L₁) le_rfl (by linarith) v01 (by linarith)
  have t2 := ad (v₀ - L₁ - L₂) w (w + L₁) le_rfl (by linarith) (by linarith) (by linarith)
  have t3 := ad (v₀ - L₁ - L₂) (v₀ - L₁) v₀ le_rfl (by linarith) (by linarith) (by linarith)
  have t4 := ad (v₀ - L₁ - L₂) (w - L₂) w le_rfl (by linarith) (by linarith) (by linarith)
  have t5 := ad (v₀ - L₁ - L₂) (v₀ - L₁) w le_rfl (by linarith) (by linarith) (by linarith)
  have t6 := ad w (w + L₁ / 2) (w + L₁) (by linarith) (by linarith) (by linarith) (by linarith)
  have b1 := dn w (w + L₁ / 2) (by linarith) (by linarith) (by linarith)
  have b2 := dn (w + L₁ / 2) (w + L₁) (by linarith) (by linarith) (by linarith)
  have b3 := up (v₀ - L₁) v₀ (by linarith) (by linarith) (by linarith)
  have b4 := up (w - L₂) w (by linarith) (by linarith) (by linarith)
  have b5 := dn (v₀ - L₁ - L₂) (v₀ - L₁) le_rfl (by linarith) (by linarith)
  rw [y0, mul_zero] at b5
  have f : L₁ / 2 * (y w + y (w + L₁ / 2)) ≤ L₂ * y w + L₁ * y v₀ := by
    linarith
  change y (w + L₁ / 2) ≤ (1 + 2 * (L₂ / L₁ - 1)) * y w + 2 * y v₀
  have e : (1 + 2 * (L₂ / L₁ - 1)) * y w + 2 * y v₀ - y (w + L₁ / 2) =
      2 / L₁ * (L₂ * y w + L₁ * y v₀ - L₁ / 2 * (y w + y (w + L₁ / 2))) := by field_simp; ring
  have : 0 ≤ 2 / L₁ * (L₂ * y w + L₁ * y v₀ - L₁ / 2 * (y w + y (w + L₁ / 2))) := mul_nonneg (by positivity) (by linarith)
  linarith

/-! ### Increasing paths (Definition `def:tr-mon`) -/

/-- **Definition `def:tr-mon`.** `Λ` is a path in `ℂ \ {0}` with level `θ` on `[0, 1]`, the level is least at `0` and largest at `1`, and
`|Λ(t)|² ≥ |Λ(t')|²` whenever `θ(t) ≥ θ(t') + ω`. (Injectivity is a separate hypothesis in the theorems.) -/
structure Increasing (ω : ℝ) (Λ : ℝ → ℂ) (θ : ℝ → ℝ) : Prop where
  level : IsLevel Λ θ (Icc 0 1)
  low : ∀ t ∈ Icc (0:ℝ) 1, θ 0 ≤ θ t
  high : ∀ t ∈ Icc (0:ℝ) 1, θ t ≤ θ 1
  order : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1, θ t' + ω ≤ θ t → ‖Λ t'‖ ^ 2 ≤ ‖Λ t‖ ^ 2

/-- `F(u) = max {|Λ(t)|² : θ(t) ≤ u}` (it is `0` below the least level). -/
noncomputable def Fm (Λ : ℝ → ℂ) (θ : ℝ → ℝ) (u : ℝ) : ℝ := sSup ((fun t => ‖Λ t‖ ^ 2) '' {t | t ∈ Icc (0:ℝ) 1 ∧ θ t ≤ u})

section F
variable {ω : ℝ} {Λ : ℝ → ℂ} {θ : ℝ → ℝ}

theorem Increasing.bdd (h : Increasing ω Λ θ) (u : ℝ) : BddAbove ((fun t => ‖Λ t‖ ^ 2) '' {t | t ∈ Icc (0:ℝ) 1 ∧ θ t ≤ u}) :=
  ((isCompact_Icc.image_of_continuousOn (h.level.cont.norm.pow 2)).bddAbove).mono (image_mono fun _ ht => ht.1)

theorem Increasing.le_F (h : Increasing ω Λ θ) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : θ t ≤ u) : ‖Λ t‖ ^ 2 ≤ Fm Λ θ u :=
  le_csSup (h.bdd u) ⟨t, ⟨ht, hu⟩, rfl⟩

theorem F_le {u r : ℝ} (hr : 0 ≤ r) (h : ∀ t ∈ Icc (0:ℝ) 1, θ t ≤ u → ‖Λ t‖ ^ 2 ≤ r) : Fm Λ θ u ≤ r :=
  Real.sSup_le (by rintro _ ⟨t, ⟨ht, hu⟩, rfl⟩; exact h t ht hu) hr

theorem F_nonneg (u : ℝ) : 0 ≤ Fm Λ θ u := Real.sSup_nonneg (by rintro _ ⟨t, -, rfl⟩; positivity)

theorem Increasing.F_mono (h : Increasing ω Λ θ) : Monotone (Fm Λ θ) := fun _ _ huv =>
  F_le (F_nonneg _) fun _ ht hu => h.le_F ht (hu.trans huv)

/-- `F` is positive from the least level on. -/
theorem Increasing.F_pos (h : Increasing ω Λ θ) {u : ℝ} (hu : θ 0 ≤ u) : 0 < Fm Λ θ u := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have := norm_pos_iff.2 (h.level.ne 0 z)
  exact lt_of_lt_of_le (by positivity) (h.le_F z hu)

/-- The maximum is attained. -/
theorem Increasing.F_attained (h : Increasing ω Λ θ) {u : ℝ} (hu : θ 0 ≤ u) : ∃ t ∈ Icc (0:ℝ) 1, θ t ≤ u ∧ ‖Λ t‖ ^ 2 = Fm Λ θ u := by
  have cK : IsCompact {t | t ∈ Icc (0:ℝ) 1 ∧ θ t ≤ u} :=
    isCompact_Icc.of_isClosed_subset (h.level.contLevel.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun _ ht => ht.1
  obtain ⟨t, ht, e⟩ := (cK.image_of_continuousOn ((h.level.cont.norm.pow 2).mono fun _ ht => ht.1)).sSup_mem
    ⟨_, 0, ⟨⟨le_rfl, zero_le_one⟩, hu⟩, rfl⟩
  exact ⟨t, ht.1, ht.2, e⟩

/-- Relation `eq:tr-Ff`: `F(u - ω) ≤ |Λ(t)|²` if `θ(t) ≥ u`. -/
theorem Increasing.F_le_of (h : Increasing ω Λ θ) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u + ω ≤ θ t) : Fm Λ θ u ≤ ‖Λ t‖ ^ 2 :=
  F_le (by positivity) fun t' ht' h' => h.order t ht t' ht' (by linarith)

end F

/-! ### The pattern -/

/-- `β = β_{1/2} = 0.5425...` -/
noncomputable abbrev bt : ℝ := beta (1 / 2)

/-- The numbers of turns `(0, A, A + B, A)` of the pattern. -/
def pat (A B : ℕ) : Fin 4 → ℤ := ![0, A, A + B, A]

/-- The set `Z` for the pattern `(A, A + B, A)`, `κ = 1/2`, where all four paths are `Λ` on `[0, 1]`. -/
noncomputable def Zp (A B : ℕ) (Λ : ℝ → ℂ) (θ : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  ZSet (1 / 2) (fun _ => Λ) (fun _ => θ) (fun _ => 0) (fun _ => 1) (pat A B)

/-- `L₁ = 2 π A - β - ω`. -/
noncomputable def La (A : ℕ) (ω : ℝ) : ℝ := 2 * Real.pi * A - bt - ω
/-- `L₂ = 2 π B + 2 β + ω`. -/
noncomputable def Lb (B : ℕ) (ω : ℝ) : ℝ := 2 * Real.pi * B + 2 * bt + ω
/-- `W = L₁ + L₂ + ω = 2 π (A + B) + β + ω`. -/
noncomputable def Lw (A B : ℕ) (ω : ℝ) : ℝ := 2 * Real.pi * (A + B) + bt + ω
/-- `l = 2 π A + β + ω`. -/
noncomputable def ls (A : ℕ) (ω : ℝ) : ℝ := 2 * Real.pi * A + bt + ω
/-- `l + l' = 2 π (A + B) - β`. -/
noncomputable def ll (A B : ℕ) : ℝ := 2 * Real.pi * (A + B) - bt

theorem bt_nonneg : 0 ≤ bt := beta_nonneg (by norm_num)

/-- `β_{1/2} < 0.55`. -/
theorem bt_lt : bt < 0.55 := by
  have h1 : (0.866:ℝ) < √(1 - (1/2) ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : (1/2:ℝ) / (1 + √(1 - (1/2) ^ 2)) < 0.268 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have h3 : (0.268:ℝ) < Real.sin 0.275 := lt_trans (by norm_num) (Real.sin_gt_sub_cube (x := 0.275) (by norm_num))
  have pi3 := Real.pi_gt_three
  have : Real.arcsin ((1/2:ℝ) / (1 + √(1 - (1/2) ^ 2))) < 0.275 := by
    rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩]; linarith
  unfold bt beta; linarith

section Main
variable {ω : ℝ} {Λ : ℝ → ℂ} {θ : ℝ → ℝ} {A B : ℕ}

theorem mem_Icc_of_Zp {z : Fin 4 → ℝ} (hz : z ∈ Zp A B Λ θ) (k : Fin 4) : z k ∈ Icc (0:ℝ) 1 := by
  have := hz.1 k; rwa [uIcc_of_le zero_le_one] at this

/-- The levels of the points of `Z`. -/
theorem Zp_levels {z : Fin 4 → ℝ} (hz : z ∈ Zp A B Λ θ) :
    |θ (z 1) - θ (z 0) + 2 * Real.pi * A| ≤ bt ∧ |θ (z 2) - θ (z 0) + 2 * Real.pi * (A + B)| ≤ bt ∧
      |θ (z 3) - θ (z 0) + 2 * Real.pi * A| ≤ bt := by
  have h := ZSet_near (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz
  have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [pat, Matrix.cons_val_one, Matrix.cons_val, Int.cast_natCast, Int.cast_add] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- `E ≤ F(u) + F(u - l - l') - 2 F(u - l)` at a point of `Z` with level `u` (`eq:tr-Eup`). -/
theorem flag_le (h : Increasing ω Λ θ) {z : Fin 4 → ℝ} (hz : z ∈ Zp A B Λ θ) :
    flag (fun _ => Λ) z ≤ Fm Λ θ (θ (z 0)) + Fm Λ θ (θ (z 0) - ll A B) - 2 * Fm Λ θ (θ (z 0) - ls A ω) := by
  obtain ⟨h1, h2, h3⟩ := Zp_levels hz
  have m := mem_Icc_of_Zp hz
  rw [abs_le] at h1 h2 h3
  have a0 := h.le_F (m 0) (le_refl (θ (z 0)))
  have a2 := h.le_F (m 2) (u := θ (z 0) - ll A B) (by unfold ll; linarith [h2.2])
  have a1 := h.F_le_of (m 1) (u := θ (z 0) - ls A ω) (by unfold ls; linarith [h1.1])
  have a3 := h.F_le_of (m 3) (u := θ (z 0) - ls A ω) (by unfold ls; linarith [h3.1])
  unfold flag; linarith

/-- A point of `Z` with `E ≤ 0` gives `|Λ(z₀)|² ≤ 2 F(u - 2 π A + β) - F(u - W)`. -/
theorem le_of_flag (h : Increasing ω Λ θ) {z : Fin 4 → ℝ} (hz : z ∈ Zp A B Λ θ) (he : flag (fun _ => Λ) z ≤ 0) :
    ‖Λ (z 0)‖ ^ 2 ≤ 2 * Fm Λ θ (θ (z 0) - 2 * Real.pi * A + bt) - Fm Λ θ (θ (z 0) - Lw A B ω) := by
  obtain ⟨h1, h2, h3⟩ := Zp_levels hz
  have m := mem_Icc_of_Zp hz
  rw [abs_le] at h1 h2 h3
  have a1 := h.le_F (m 1) (u := θ (z 0) - 2 * Real.pi * A + bt) (by linarith [h1.2])
  have a3 := h.le_F (m 3) (u := θ (z 0) - 2 * Real.pi * A + bt) (by linarith [h3.2])
  have a2 := h.F_le_of (m 2) (u := θ (z 0) - Lw A B ω) (by unfold Lw; linarith [h2.1])
  unfold flag at he; linarith

/-- A point of `Z` with `E = 0` and `|ξ| ≤ 1/2` gives a square. -/
theorem hasSquare_of_zero (h : Increasing ω Λ θ) (inj : InjOn Λ (Icc 0 1)) (hB1 : 1 ≤ B) {z : Fin 4 → ℝ} (hz : z ∈ Zp A B Λ θ)
    (he : flag (fun _ => Λ) z = 0) (hx : ‖xiAt (fun _ => Λ) z‖ ≤ 1 / 2) : HasSquare (Λ '' Icc 0 1) := by
  have m := mem_Icc_of_Zp hz
  rcases square_at (by norm_num) (by norm_num) (fun k => by rw [uIcc_of_le zero_le_one]; exact h.level) hz he hx with sq | eq
  · exact ⟨_, mem_image_of_mem _ (m 0), _, mem_image_of_mem _ (m 1), _, mem_image_of_mem _ (m 2), _, mem_image_of_mem _ (m 3), sq⟩
  · exfalso
    have e := inj (m 1) (m 2) ((eq 1).trans (eq 2).symm)
    obtain ⟨h1, h2, -⟩ := Zp_levels hz
    rw [e] at h1
    rw [abs_le] at h1 h2
    have : (1:ℝ) ≤ B := by exact_mod_cast hB1
    nlinarith [bt_lt, Real.pi_gt_three, h1.1, h2.2, h1.2, h2.1]

/-- If `E ≤ 0` at the points of `Z` over `s₀`, and `E ≠ 0` at all points over `[s₀, T)`, then over every `s ∈ [s₀, T]` there is a point with `E ≤ 0`. -/
theorem points (hB : BrouwerBox 4) (h : Increasing ω Λ θ) (hA : 1 ≤ A) {s₀ T : ℝ} (hs₀ : 0 ≤ s₀) (hT : T ≤ 1)
    (lev : ∀ s ∈ Icc s₀ T, θ 0 + 2 * Real.pi * (A + B) + bt < θ s) (h0 : ∀ z ∈ Zp A B Λ θ, z 0 = s₀ → flag (fun _ => Λ) z ≤ 0)
    (hne : ∀ z ∈ Zp A B Λ θ, s₀ ≤ z 0 → z 0 < T → flag (fun _ => Λ) z ≠ 0) {s : ℝ} (hs : s ∈ Icc s₀ T) :
    ∃ z ∈ Zp A B Λ θ, z 0 = s ∧ flag (fun _ => Λ) z ≤ 0 := by
  have pi3 := Real.pi_gt_three
  have b1 := bt_lt
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  let a : Fin 4 → ℝ := ![s₀, 0, 0, 0]
  let b : Fin 4 → ℝ := ![s, 1, 1, 1]
  have ak : ∀ k ≠ 0, a k = 0 := fun k hk => by fin_cases k <;> simp [a] at hk ⊢
  have bk : ∀ k ≠ 0, b k = 1 := fun k hk => by fin_cases k <;> simp [b] at hk ⊢
  have I0 : uIcc (a 0) (b 0) = Icc s₀ s := uIcc_of_le hs.1
  have sub : ∀ k, uIcc (a k) (b k) ⊆ Icc 0 1 := fun k => by
    by_cases hk : k = 0
    · rw [hk, I0]; exact Icc_subset_Icc hs₀ (hs.2.trans hT)
    · rw [ak k hk, bk k hk, uIcc_of_le zero_le_one]
  have subZ : ∀ z ∈ ZSet (1/2) (fun _ => Λ) (fun _ => θ) a b (pat A B), z ∈ Zp A B Λ θ ∧ z 0 ∈ Icc s₀ s := fun z hz =>
    ⟨⟨fun k => by rw [uIcc_of_le zero_le_one]; exact sub k (hz.1 k), hz.2⟩, by rw [← I0]; exact hz.1 0⟩
  have nk : ∀ k ≠ 0, (1:ℝ) ≤ pat A B k ∧ (pat A B k : ℝ) ≤ A + B := fun k hk => by
    have B0 : (0:ℝ) ≤ B := Nat.cast_nonneg _
    fin_cases k <;> simp [pat] at hk ⊢ <;> linarith
  have lo : ∀ k ≠ 0, ∀ r ∈ uIcc (a 0) (b 0), θ (a k) + 2 * Real.pi * pat A B k < θ r - beta (1/2) := fun k hk r hr => by
    rw [I0] at hr
    have := lev r ⟨hr.1, hr.2.trans hs.2⟩
    rw [ak k hk]
    have := mul_le_mul_of_nonneg_left (nk k hk).2 (by positivity : 0 ≤ 2 * Real.pi)
    linarith
  have hi : ∀ k ≠ 0, ∀ r ∈ uIcc (a 0) (b 0), θ r + beta (1/2) < θ (b k) + 2 * Real.pi * pat A B k := fun k hk r hr => by
    have := h.high r (sub 0 hr)
    rw [bk k hk]
    have := mul_le_mul_of_nonneg_left (nk k hk).1 (by positivity : 0 ≤ 2 * Real.pi)
    change _ + bt < _
    linarith
  have hΛ := fun k : Fin 4 => h.level.mono (sub k)
  rcases hs.1.eq_or_lt with e | hlt
  · obtain ⟨z, hz, e0⟩ := exists_over hB (by norm_num) (by norm_num) hΛ rfl lo hi (s := s) (by rw [I0]; exact ⟨hs.1, le_rfl⟩)
    exact ⟨z, (subZ z hz).1, e0, h0 z (subZ z hz).1 (e0.trans e.symm)⟩
  · by_contra hcon
    push Not at hcon
    have nz : ∀ z ∈ ZSet (1/2) (fun _ => Λ) (fun _ => θ) a b (pat A B), flag (fun _ => Λ) z ≠ 0 := fun z hz => by
      obtain ⟨h1, h2⟩ := subZ z hz
      rcases h2.2.eq_or_lt with e | e
      · exact (hcon z h1 e).ne'
      · exact hne z h1 h2.1 (e.trans_le hs.2)
    obtain ⟨z, hz, e, hneg⟩ := (one_sign hB (by norm_num) (by norm_num) hΛ rfl lo hi nz).1 (fun z hz e =>
      lt_of_le_of_ne (h0 z (subZ z hz).1 e) (nz z hz))
    exact absurd hneg (not_lt.2 (hcon z (subZ z hz).1 e).le)

/-- The ratio `eq:tr-ratio`: if `eq:tr-C` holds on `[v₀, v]`, `L₂ ≤ (1 + 1/40) L₁` and `F(v₀) - F(v₀ - L₁ - L₂) ≤ F(v₀ - L₁ - L₂)/40`, then
`F(v - L₁) ≤ 1.345 F(v - L₁ - L₂)`. -/
theorem ratio {F : ℝ → ℝ} (hF : Monotone F) (F0 : ∀ u, 0 ≤ F u) {v₀ v L₁ L₂ : ℝ} (h1 : 0 < L₁) (h2 : 0 ≤ L₂) (h12 : L₂ ≤ (1 + 1/40) * L₁)
    (hv : v₀ ≤ v) (hC : ∀ x ∈ Icc v₀ v, F x ≤ 2 * F (x - L₁) - F (x - L₁ - L₂))
    (hD : F v₀ - F (v₀ - L₁ - L₂) ≤ 1/40 * F (v₀ - L₁ - L₂)) : F (v - L₁) ≤ 1.345 * F (v - L₁ - L₂) := by
  set m := F (v - L₁ - L₂) with hm
  have Pm : F (v₀ - L₁ - L₂) ≤ m := hF (by linarith)
  have P0 := F0 (v₀ - L₁ - L₂)
  have g : L₂ / L₁ - 1 ≤ 1/40 := by rw [sub_le_iff_le_add, div_le_iff₀ h1]; linarith
  have step : ∀ w ∈ Icc (v₀ - L₁) (v - L₁), F (min (w + L₁/2) (v - L₁)) ≤ 1.05 * F w + 0.05 * m := fun w hw => by
    have a := growth h1 h2 (hF.monotoneOn _) hC hw
    have b : F (min (w + L₁/2) (v - L₁)) ≤ F (w + L₁/2) := hF (min_le_left _ _)
    have c : F (v₀ - L₁ - L₂) ≤ F w := hF (by linarith [hw.1])
    have d : (1 + 2 * (L₂ / L₁ - 1)) * (F w - F (v₀ - L₁ - L₂)) ≤ 1.05 * (F w - F (v₀ - L₁ - L₂)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  obtain ⟨w₀, hw₀, hlow, hFw⟩ : ∃ w₀ ∈ Icc (v₀ - L₁) (v - L₁), v - L₁ - L₂ ≤ w₀ ∧ F w₀ ≤ 1.025 * m := by
    rcases le_total (v₀ - L₁) (v - L₁ - L₂) with h | h
    · exact ⟨_, ⟨h, by linarith⟩, le_rfl, by linarith⟩
    · refine ⟨v₀ - L₁, ⟨le_rfl, by linarith⟩, h, ?_⟩
      have : F (v₀ - L₁) ≤ F v₀ := hF (by linarith)
      linarith
  have nx : ∀ w ∈ Icc (v₀ - L₁) (v - L₁), min (w + L₁/2) (v - L₁) ∈ Icc (v₀ - L₁) (v - L₁) := fun w hw =>
    ⟨le_min (by linarith [hw.1]) (hw.1.trans hw.2), min_le_right _ _⟩
  have s1 := step w₀ hw₀
  have i1 := nx w₀ hw₀
  have s2 := step _ i1
  have i2 := nx _ i1
  have s3 := step _ i2
  have e : min (min (min (w₀ + L₁/2) (v - L₁) + L₁/2) (v - L₁) + L₁/2) (v - L₁) = v - L₁ := by
    refine min_eq_right ?_
    rw [← sub_le_iff_le_add]
    refine le_min ?_ (by linarith)
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith) (by linarith)
  rw [e] at s3
  linarith

/-- The set of the points of `Z` with `E = 0` over `[s₀, 1]` is compact. -/
theorem compact_zeros (h : Increasing ω Λ θ) (s₀ : ℝ) : IsCompact {z | z ∈ Zp A B Λ θ ∧ flag (fun _ => Λ) z = 0 ∧ s₀ ≤ z 0} := by
  have mp : ∀ k : Fin 4, MapsTo (fun z : Fin 4 → ℝ => z k) (Icc 0 1) (Icc 0 1) := fun k z hz => ⟨hz.1 k, hz.2 k⟩
  have cr : ∀ k : Fin 4, ContinuousOn (fun z : Fin 4 → ℝ => ‖Λ (z k)‖ ^ 2) (Icc 0 1) := fun k =>
    ((h.level.cont.comp (continuous_apply k).continuousOn (mp k)).norm).pow 2
  have cθ : ∀ k : Fin 4, ContinuousOn (fun z : Fin 4 → ℝ => θ (z k)) (Icc 0 1) := fun k =>
    h.level.contLevel.comp (continuous_apply k).continuousOn (mp k)
  have pr : ∀ s ∈ Icc (0:ℝ) 1, 0 < ‖Λ s‖ ^ 2 := fun s hs => by
    have := norm_pos_iff.2 (h.level.ne s hs); positivity
  have cb : ∀ k, ContinuousOn (fun z : Fin 4 → ℝ => ba (clamp (1/2) (xiAt (fun _ => Λ) z)) k) (Icc 0 1) := fun k => by
    refine (continuousOn_ba k).comp ((continuous_clamp (by norm_num)).comp_continuousOn ?_)
      fun u _ => (norm_clamp_le (by norm_num) _).trans_lt (by norm_num)
    exact continuousOn_xi.comp ((cr 0).prodMk ((cr 1).prodMk (cr 3))) fun z hz => add_pos (pr _ (mp 1 hz)) (pr _ (mp 3 hz))
  let Φ : (Fin 4 → ℝ) → (Fin 4 → ℝ) × ℝ × ℝ := fun z =>
    (fun k => θ (z k) - (θ (z 0) + ba (clamp (1/2) (xiAt (fun _ => Λ) z)) k - 2 * Real.pi * pat A B k), flag (fun _ => Λ) z, min 0 (z 0 - s₀))
  have cΦ : ContinuousOn Φ (Icc 0 1) := by
    refine (continuousOn_pi.2 fun k => (cθ k).sub (((cθ 0).add (cb k)).sub continuousOn_const)).prodMk (ContinuousOn.prodMk ?_ ?_)
    · exact (((cr 0).add (cr 2)).sub (cr 1)).sub (cr 3)
    · exact Continuous.continuousOn (by fun_prop)
  have e : {z | z ∈ Zp A B Λ θ ∧ flag (fun _ => Λ) z = 0 ∧ s₀ ≤ z 0} = Icc 0 1 ∩ Φ ⁻¹' {0} := by
    ext z
    constructor
    · rintro ⟨hz, he, h0⟩
      refine ⟨⟨fun k => (mem_Icc_of_Zp hz k).1, fun k => (mem_Icc_of_Zp hz k).2⟩, ?_⟩
      refine Prod.ext (funext fun k => sub_eq_zero.2 (hz.2 k)) (Prod.ext he (min_eq_left (sub_nonneg.2 h0)))
    · rintro ⟨hz, he⟩
      have he' : Φ z = 0 := he
      have e1 := congrArg Prod.fst he'
      have e2 := congrArg (fun p => p.2.1) he'
      have e3 : min 0 (z 0 - s₀) = 0 := congrArg (fun p => p.2.2) he'
      exact ⟨⟨fun k => by rw [uIcc_of_le zero_le_one]; exact mp k hz, fun k => sub_eq_zero.1 (congrFun e1 k)⟩, e2,
        sub_nonneg.1 (min_eq_left_iff.1 e3)⟩
  rw [e]
  exact isCompact_Icc.of_isClosed_subset (cΦ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

/-- `|ξ| < 1/2` at a point of `Z` with `E = 0` and level `u`, if `F(u - 2 π A + β) ≤ 1.345 F(u - W)`. -/
theorem xi_lt_of_ratio (h : Increasing ω Λ θ) {z : Fin 4 → ℝ} (hz : z ∈ Zp A B Λ θ) (he : flag (fun _ => Λ) z = 0)
    (hω : 0 ≤ ω) (hr : Fm Λ θ (θ (z 0) - 2 * Real.pi * A + bt) ≤ 1.345 * Fm Λ θ (θ (z 0) - Lw A B ω)) : ‖xiAt (fun _ => Λ) z‖ < 1 / 2 := by
  obtain ⟨h1, h2, h3⟩ := Zp_levels hz
  have m := mem_Icc_of_Zp hz
  have b0 := bt_nonneg
  have pB : 0 ≤ 2 * Real.pi * (B:ℝ) := by positivity
  rw [abs_le] at h1 h2 h3
  unfold flag at he
  set P := Fm Λ θ (θ (z 0) - 2 * Real.pi * A + bt)
  set M := Fm Λ θ (θ (z 0) - Lw A B ω) with hM
  have a1 : ‖Λ (z 1)‖ ^ 2 ≤ P := h.le_F (m 1) (by linarith [h1.2])
  have a3 : ‖Λ (z 3)‖ ^ 2 ≤ P := h.le_F (m 3) (by linarith [h3.2])
  have a2 : ‖Λ (z 2)‖ ^ 2 ≤ P := h.le_F (m 2) (by linarith [h2.2])
  have c1 : M ≤ ‖Λ (z 1)‖ ^ 2 := h.F_le_of (m 1) (by unfold Lw; linarith [h1.1])
  have c3 : M ≤ ‖Λ (z 3)‖ ^ 2 := h.F_le_of (m 3) (by unfold Lw; linarith [h3.1])
  have c2 : M ≤ ‖Λ (z 2)‖ ^ 2 := h.F_le_of (m 2) (by unfold Lw; linarith [h2.1])
  have p1 : 0 < ‖Λ (z 1)‖ ^ 2 := by have := norm_pos_iff.2 (h.level.ne _ (m 1)); positivity
  have p3 : 0 < ‖Λ (z 3)‖ ^ 2 := by have := norm_pos_iff.2 (h.level.ne _ (m 3)); positivity
  unfold xiAt
  beta_reduce at he ⊢
  generalize ‖Λ (z 0)‖ ^ 2 = x0 at *
  generalize ‖Λ (z 1)‖ ^ 2 = x1 at *
  generalize ‖Λ (z 2)‖ ^ 2 = x2 at *
  generalize ‖Λ (z 3)‖ ^ 2 = x3 at *
  have M0 : 0 < (x1 + x3) / 2 := by linarith
  have hP : 0 ≤ P := by linarith
  have M00 : 0 ≤ M := by linarith
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have e : (xi x0 x1 x3).re * (xi x0 x1 x3).re + (xi x0 x1 x3).im * (xi x0 x1 x3).im =
      ((x0 - (x1 + x3) / 2) ^ 2 + ((x1 - x3) / 2) ^ 2) / ((x1 + x3) / 2 * ((x1 + x3) / 2)) := by
    simp only [xi]; generalize (x1 + x3) / 2 = q; ring
  rw [e, div_lt_iff₀ (mul_pos M0 M0)]
  have q1 : |x0 - (x1 + x3) / 2| ≤ 0.345 * ((x1 + x3) / 2) := by rw [abs_le]; constructor <;> linarith
  have q2 : |(x1 - x3) / 2| ≤ 0.1725 * ((x1 + x3) / 2) := by rw [abs_le]; constructor <;> linarith
  have s1 := sq_le_sq' (by linarith [(abs_le.1 q1).1]) (abs_le.1 q1).2
  have s2 := sq_le_sq' (by linarith [(abs_le.1 q2).1]) (abs_le.1 q2).2
  nlinarith [mul_pos M0 M0]

/-- **Slow growth** (Theorem `thm:tr-A`). Let `Λ` be an injective `ω`-increasing path (`ω ≥ 0`) that contains no four vertices of a square, `F = Fm Λ θ`,
let `B ≥ A ≥ 1` be integers with `L₁ > 0` and `η = L₂/L₁ - 1 ≤ 1/40`, and let `θ(0) + W < u_s ≤ u₀ < θ(1)`. Suppose that
(a) `F(u_s) - F(u_s - l) ≤ F(u_s - l) - F(u_s - l - l')`;
(b) `F(u₀ - ω) - F(u₀ - W) ≤ F(u₀ - W)/40`;
(c) `u_s = u₀`, or `|ξ| ≤ 1/2` at all points `z` of `Z` with `E = 0` and `u_s ≤ θ(z₀) ≤ u₀` for which `z₀` is not before the last time with level `u_s`.
Then
(1) `F(v) ≤ 1.26 F(v - L₁)` for `u₀ - ω ≤ v ≤ θ(1) - ω`;
(2) `F(w + L₁/2) ≤ (1 + 2 η + 2 δ) F(w)` for `u₀ - ω - L₁ ≤ w ≤ θ(1) - ω - L₁`, where `δ = (F(u₀ - ω) - F(u₀ - W))/F(u₀ - W)`;
(3) `|Λ(t)|² ≤ 1.26 F(θ(t) - 2 π A + β)` for all `t` with `θ(t) ≥ u₀` that are not before the last time with level `u_s`.
(The assumption `l' > 0` of the text follows from the others. Brouwer's theorem in dimension 4 is assumed.) -/
theorem slow_growth (hB : BrouwerBox 4) (hω : 0 ≤ ω) (h : Increasing ω Λ θ) (inj : InjOn Λ (Icc 0 1)) (nosq : ¬ HasSquare (Λ '' Icc 0 1))
    (hA : 1 ≤ A) (hAB : A ≤ B) (hL : 0 < La A ω) (hη : Lb B ω / La A ω - 1 ≤ 1 / 40) {us u₀ : ℝ} (hus : θ 0 + Lw A B ω < us) (hsu : us ≤ u₀)
    (hu₀ : u₀ < θ 1) (ha : Fm Λ θ us - Fm Λ θ (us - ls A ω) ≤ Fm Λ θ (us - ls A ω) - Fm Λ θ (us - ll A B))
    (hb : Fm Λ θ (u₀ - ω) - Fm Λ θ (u₀ - Lw A B ω) ≤ 1 / 40 * Fm Λ θ (u₀ - Lw A B ω))
    (hc : us = u₀ ∨ ∀ z ∈ Zp A B Λ θ, flag (fun _ => Λ) z = 0 → θ (z 0) ∈ Icc us u₀ → (∀ t ∈ Ioc (z 0) 1, us < θ t) →
      ‖xiAt (fun _ => Λ) z‖ ≤ 1 / 2) :
    (∀ v ∈ Icc (u₀ - ω) (θ 1 - ω), Fm Λ θ v ≤ 1.26 * Fm Λ θ (v - La A ω)) ∧
    (∀ w ∈ Icc (u₀ - ω - La A ω) (θ 1 - ω - La A ω), Fm Λ θ (w + La A ω / 2) ≤ (1 + 2 * (Lb B ω / La A ω - 1) +
      2 * ((Fm Λ θ (u₀ - ω) - Fm Λ θ (u₀ - Lw A B ω)) / Fm Λ θ (u₀ - Lw A B ω))) * Fm Λ θ w) ∧
    (∀ t ∈ Icc (0:ℝ) 1, u₀ ≤ θ t → (∀ t' ∈ Ioc t 1, us < θ t') → ‖Λ t‖ ^ 2 ≤ 1.26 * Fm Λ θ (θ t - 2 * Real.pi * A + bt)) := by
  have hB1 : 1 ≤ B := hA.trans hAB
  have pi3 := Real.pi_gt_three
  have b0 := bt_nonneg
  have b1 := bt_lt
  have Fmo := h.F_mono
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have B1 : (1:ℝ) ≤ B := by exact_mod_cast hB1
  have L20 : 0 ≤ Lb B ω := by unfold Lb; positivity
  have L12 : Lb B ω ≤ (1 + 1/40) * La A ω := by rw [sub_le_iff_le_add, div_le_iff₀ hL] at hη; linarith
  have eW : ∀ u, u - Lw A B ω = u - ω - La A ω - Lb B ω := fun u => by unfold Lw La Lb; ring
  have eA : ∀ u, u - 2 * Real.pi * A + bt = u - ω - La A ω := fun u => by unfold La; ring
  have W0 : 0 < Lw A B ω := by unfold Lw; positivity
  -- the last time with level `us`
  obtain ⟨ts, ⟨hts, ets⟩, tmax⟩ : ∃ s ∈ Icc (0:ℝ) 1 ∩ θ ⁻¹' {us}, ∀ t ∈ Icc (0:ℝ) 1 ∩ θ ⁻¹' {us}, t ≤ s := by
    have cK : IsCompact (Icc (0:ℝ) 1 ∩ θ ⁻¹' {us}) := isCompact_Icc.of_isClosed_subset
      (h.level.contLevel.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have ne : (Icc (0:ℝ) 1 ∩ θ ⁻¹' {us}).Nonempty := by
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one h.level.contLevel (show us ∈ _ from ⟨by linarith, by linarith⟩)
      exact ⟨s, hs, e⟩
    obtain ⟨s, hs, hm⟩ := cK.exists_isMaxOn ne continuousOn_id
    exact ⟨s, hs, fun t ht => hm ht⟩
  simp only [mem_preimage, mem_singleton_iff] at ets
  have after : ∀ t ∈ Ioc ts 1, us < θ t := fun t ht => by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht.2 (h.level.contLevel.mono (Icc_subset_Icc_left (hts.1.trans ht.1.le)))
      (show us ∈ _ from ⟨hcon, by linarith⟩)
    have := tmax s ⟨⟨hts.1.trans (ht.1.le.trans hs.1), hs.2⟩, e⟩
    linarith [ht.1, hs.1]
  have above : ∀ t ∈ Icc ts 1, us ≤ θ t := fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, ets]
    · exact (after t ⟨e, ht.2⟩).le
  have start : ∀ z ∈ Zp A B Λ θ, z 0 = ts → flag (fun _ => Λ) z ≤ 0 := fun z hz e => by
    have := flag_le h hz
    rw [e, ets] at this; linarith
  have lev : ∀ T ≤ 1, ∀ s ∈ Icc ts T, θ 0 + 2 * Real.pi * (A + B) + bt < θ s := fun T hT s hs => by
    have := above s ⟨hs.1, hs.2.trans hT⟩
    unfold Lw at hus; linarith
  -- the zeros of `E` have `|ξ| > 1/2` and level `≥ u₀`
  have big : ∀ z ∈ Zp A B Λ θ, flag (fun _ => Λ) z = 0 → 1/2 < ‖xiAt (fun _ => Λ) z‖ := fun z hz he => by
    by_contra hcon
    exact nosq (hasSquare_of_zero h inj hB1 hz he (not_lt.1 hcon))
  -- the inequality `eq:tr-C2`
  have C2 : ∀ T ∈ Icc ts 1, (∀ z ∈ Zp A B Λ θ, ts ≤ z 0 → z 0 < T → flag (fun _ => Λ) z ≠ 0) → ∀ v ∈ Icc (u₀ - ω) (θ T - ω),
      Fm Λ θ v ≤ 2 * Fm Λ θ (v - La A ω) - Fm Λ θ (v - La A ω - Lb B ω) := fun T hT hne v hv => by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hT.1 (h.level.contLevel.mono (Icc_subset_Icc hts.1 hT.2))
      (show v + ω ∈ _ from ⟨by rw [ets]; linarith [hv.1], by linarith [hv.2]⟩)
    obtain ⟨z, hz, e0, he⟩ := points hB h hA hts.1 hT.2 (lev T hT.2) start hne ht
    have k1 := le_of_flag h hz he
    have k2 := h.F_le_of (mem_Icc_of_Zp hz 0) (u := v) (by rw [e0, e])
    rw [eW, eA, e0, e, add_sub_cancel_right] at k1
    rw [e0] at k2
    exact k2.trans k1
  have hb' : Fm Λ θ (u₀ - ω) - Fm Λ θ (u₀ - ω - La A ω - Lb B ω) ≤ 1/40 * Fm Λ θ (u₀ - ω - La A ω - Lb B ω) := by rwa [← eW]
  -- there are no zeros
  have none : ∀ z ∈ Zp A B Λ θ, ts ≤ z 0 → flag (fun _ => Λ) z ≠ 0 := fun z₁ hz₁ h₁ he₁ => by
    obtain ⟨z, ⟨hz, he, h0⟩, hmin⟩ := (compact_zeros (A := A) (B := B) h ts).exists_isMinOn ⟨z₁, hz₁, he₁, h₁⟩ (continuous_apply 0).continuousOn
    have mz := mem_Icc_of_Zp hz 0
    have hz2 := big z hz he
    have hu : u₀ ≤ θ (z 0) := by
      by_contra hcon
      push Not at hcon
      rcases hc with hc | hc
      · linarith [above (z 0) ⟨h0, mz.2⟩]
      · exact absurd (hc z hz he ⟨above _ ⟨h0, mz.2⟩, hcon.le⟩ fun t ht => after t ⟨h0.trans_lt ht.1, ht.2⟩) (not_le.2 hz2)
    have r := ratio Fmo F_nonneg hL L20 L12 (v₀ := u₀ - ω) (v := θ (z 0) - ω) (by linarith)
      (C2 (z 0) ⟨h0, mz.2⟩ fun y hy h1 h2 he' => absurd (hmin ⟨hy, he', h1⟩) (not_le.2 h2)) hb'
    rw [← eW, ← eA] at r
    exact absurd (xi_lt_of_ratio h hz he hω r) (not_lt.2 hz2.le)
  have C3 := C2 1 ⟨hts.2, le_rfl⟩ fun z hz h1 _ => none z hz h1
  have R : ∀ v ∈ Icc (u₀ - ω) (θ 1 - ω), Fm Λ θ (v - La A ω) ≤ 1.345 * Fm Λ θ (v - La A ω - Lb B ω) := fun v hv =>
    ratio Fmo F_nonneg hL L20 L12 hv.1 (fun x hx => C3 x ⟨hx.1, hx.2.trans hv.2⟩) hb'
  refine ⟨fun v hv => ?_, fun w hw => ?_, fun t ht hut hlast => ?_⟩
  · have := C3 v hv
    have := R v hv
    have := F_nonneg (Λ := Λ) (θ := θ) (v - La A ω)
    linarith
  · have g := growth hL L20 (Fmo.monotoneOn _) C3 hw
    rw [← eW] at g
    have P0 : 0 < Fm Λ θ (u₀ - Lw A B ω) := h.F_pos (by linarith)
    have wP : Fm Λ θ (u₀ - Lw A B ω) ≤ Fm Λ θ w := Fmo (by rw [eW]; linarith [hw.1])
    have η0 : 0 ≤ Lb B ω / La A ω - 1 := by
      rw [sub_nonneg, one_le_div hL]
      have : (A:ℝ) ≤ B := by exact_mod_cast hAB
      unfold La Lb; nlinarith
    have D0 : 0 ≤ Fm Λ θ (u₀ - ω) - Fm Λ θ (u₀ - Lw A B ω) := sub_nonneg.2 (Fmo (by rw [eW]; linarith))
    generalize Lb B ω / La A ω - 1 = η at *
    generalize Fm Λ θ (u₀ - Lw A B ω) = P at *
    generalize Fm Λ θ (u₀ - ω) - P = D at *
    have e : D ≤ D / P * Fm Λ θ w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ P0]; exact mul_le_mul_of_nonneg_left wP D0
    nlinarith
  · have htt : ts ≤ t := by
      by_contra hcon
      have := hlast ts ⟨not_le.1 hcon, hts.2⟩
      linarith
    obtain ⟨z, hz, e0, he⟩ := points hB h hA hts.1 le_rfl (lev 1 le_rfl) start (fun z hz h1 _ => none z hz h1) ⟨htt, ht.2⟩
    have k1 := le_of_flag h hz he
    rw [e0] at k1
    have k2 := R (θ t - ω) ⟨by linarith, by linarith [h.high t ht]⟩
    rw [← eW, ← eA] at k2
    have := F_nonneg (Λ := Λ) (θ := θ) (θ t - 2 * Real.pi * A + bt)
    linarith

end Main

/-! ### Packets of comparable pitch (Corollary `cor:tr-packet`) -/

/-- A packet of `N` turns from the level `lam` on: `p ≤ F(u + 2 π) - F(u) ≤ C p` for `lam ≤ u ≤ lam + 2 π (N - 1)`. -/
def Packet (F : ℝ → ℝ) (lam p C : ℝ) (N : ℕ) : Prop :=
  ∀ u ∈ Icc lam (lam + 2 * Real.pi * (N - 1)), p ≤ F (u + 2 * Real.pi) - F u ∧ F (u + 2 * Real.pi) - F u ≤ C * p

/-- `H = C (1 + N p / F(lam))`. -/
noncomputable def Hc (F : ℝ → ℝ) (lam p C : ℝ) (N : ℕ) : ℝ := C * (1 + N * p / F lam)

theorem Packet.steps {F : ℝ → ℝ} {lam p C : ℝ} {N : ℕ} (h : Packet F lam p C N) {u : ℝ} (hu : lam ≤ u) (n : ℕ)
    (hn : u + 2 * Real.pi * n ≤ lam + 2 * Real.pi * N) :
    n * p ≤ F (u + 2 * Real.pi * n) - F u ∧ F (u + 2 * Real.pi * n) - F u ≤ n * (C * p) := by
  have pi0 := Real.pi_pos
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    obtain ⟨i1, i2⟩ := ih (by linarith)
    have hn0 : 0 ≤ 2 * Real.pi * n := by positivity
    obtain ⟨a1, a2⟩ := h (u + 2 * Real.pi * n) ⟨by linarith, by linarith⟩
    rw [show u + 2 * Real.pi * (n + 1) = u + 2 * Real.pi * n + 2 * Real.pi by ring]
    constructor <;> linarith

/-- Among `J` consecutive increments between `s` and `C s` there are two neighbours with difference at most `0.003 s`, if `J ≥ 400 C`. -/
theorem pigeon {S : ℕ → ℝ} {s C : ℝ} {J : ℕ} (hs : 0 < s) (hC : 1 ≤ C) (hJ : 400 * C ≤ J) (h : ∀ j < J, s ≤ S j ∧ S j ≤ C * s) :
    ∃ j, 1 ≤ j ∧ j + 2 ≤ J ∧ S (j + 1) - S j ≤ 0.003 * s := by
  by_contra hcon
  push Not at hcon
  have J2 : (2:ℝ) ≤ J := by linarith
  have J2' : 2 ≤ J := by exact_mod_cast J2
  have g : ∀ i, i + 2 ≤ J → S 1 + i * (0.003 * s) ≤ S (1 + i) := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hcon (1 + i) (by omega) (by omega)
      rw [show 1 + (i + 1) = 1 + i + 1 by ring]; push_cast; linarith
  have g1 := g (J - 2) (by omega)
  have a := (h (1 + (J - 2)) (by omega)).2
  have b := (h 1 (by omega)).1
  rw [Nat.cast_sub J2'] at g1
  push_cast at g1
  nlinarith

/-- If `F(v) ≤ 1.26 F(v - L)` for `u₀ - ω ≤ v ≤ θ(1) - ω`, then there is an interval of levels of length `2 L - ω` on which `X/2 < |z|² < X`, for every `X` with
`1.6 F(u₁) ≤ X ≤ F(θ(1) - ω)`, `u₁ ≥ u₀`. -/
theorem last_doubling {ω : ℝ} {Λ : ℝ → ℂ} {θ : ℝ → ℝ} (h : Increasing ω Λ θ) (hω : 0 ≤ ω) {L u₀ u₁ X : ℝ} (hL : 0 ≤ L)
    (main : ∀ v ∈ Icc (u₀ - ω) (θ 1 - ω), Fm Λ θ v ≤ 1.26 * Fm Λ θ (v - L)) (h01 : u₀ ≤ u₁) (hX : 1.6 * Fm Λ θ u₁ ≤ X) (X0 : 0 < X)
    (hX' : X ≤ Fm Λ θ (θ 1 - ω)) (hlow : θ 0 + L ≤ u₀) :
    ∃ v v' : ℝ, θ 0 ≤ v ∧ v' ≤ θ 1 ∧ v' - v = 2 * L - ω ∧
      ∀ t ∈ Icc (0:ℝ) 1, θ t ∈ Ico v v' → X / 2 < ‖Λ t‖ ^ 2 ∧ ‖Λ t‖ ^ 2 < X := by
  have b2 := F_nonneg (Λ := Λ) (θ := θ) u₁
  have bX : Fm Λ θ u₁ < X := by linarith
  have cT : IsCompact {t | t ∈ Icc (0:ℝ) 1 ∧ X ≤ ‖Λ t‖ ^ 2} :=
    isCompact_Icc.of_isClosed_subset ((h.level.cont.norm.pow 2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun _ ht => ht.1
  have θτ : θ 0 ≤ θ 1 - ω := by
    by_contra hcon
    have : Fm Λ θ (θ 1 - ω) ≤ 0 := F_le le_rfl fun t ht h' => absurd (h.low t ht) (by linarith)
    linarith
  obtain ⟨t₁, ht₁, e₁, e₁'⟩ := h.F_attained θτ
  obtain ⟨t₀, ⟨ht₀, hx₀⟩, hmin⟩ := cT.exists_isMinOn ⟨t₁, ht₁, by rw [e₁']; exact hX'⟩ (h.level.contLevel.mono fun _ ht => ht.1)
  have v1 : θ t₀ ≤ θ 1 - ω := (show θ t₀ ≤ θ t₁ from hmin ⟨ht₁, by rw [e₁']; exact hX'⟩).trans e₁
  have Fv : X ≤ Fm Λ θ (θ t₀) := hx₀.trans (h.le_F ht₀ le_rfl)
  have gt : ∀ v, Fm Λ θ u₁ < Fm Λ θ v → u₁ < v := fun v hv => by
    by_contra hcon; exact absurd (h.F_mono (not_lt.1 hcon)) (not_le.2 hv)
  have g1 := gt _ (bX.trans_le Fv)
  have s1 := main (θ t₀) ⟨by linarith, v1⟩
  have g2 := gt (θ t₀ - L) (by linarith)
  have s2 := main (θ t₀ - L) ⟨by linarith, by linarith⟩
  refine ⟨θ t₀ - L - L + ω, θ t₀, by linarith, by linarith, by ring, fun t ht htv => ⟨?_, ?_⟩⟩
  · have := h.F_le_of ht (u := θ t₀ - L - L) htv.1
    linarith
  · by_contra hcon
    exact absurd (show θ t₀ ≤ θ t from hmin ⟨ht, not_lt.1 hcon⟩) (not_le.2 htv.2)

/-- **Packets of comparable pitch** (Corollary `cor:tr-packet`). Let `K ≥ 0`, `C ≥ 1`, `p > 0`, and let `Λ` be an injective `2 π K`-increasing path without
four vertices of a square, with a packet of `N` turns from the level `lam` on, `θ(0) ≤ lam`, `lam + 2 π N < θ(1)`. Let `N ≥ 2·10⁵ (K + 1) C H` with
`H = C (1 + N p / F(lam))`. Then for every `X` with `1.6 F(lam + 2 π N) ≤ X ≤ F(θ(1) - 2 π K)` there is an interval of levels of at least `N / (220 H)`
turns on which `X/2 < |z|² < X`.

(The text has `H = C (1 + ln C + N p / F(lam))`. The smaller number is enough: a pair of neighbouring blocks is chosen by comparison of
differences and not of quotients. The statement with a larger `H` follows.) -/
theorem packet_slow (hB : BrouwerBox 4) {Λ : ℝ → ℂ} {θ : ℝ → ℝ} {K C p lam : ℝ} {N : ℕ} (hK : 0 ≤ K) (hC : 1 ≤ C) (hp : 0 < p)
    (h : Increasing (2 * Real.pi * K) Λ θ) (inj : InjOn Λ (Icc 0 1)) (nosq : ¬ HasSquare (Λ '' Icc 0 1)) (hlam : θ 0 ≤ lam)
    (hN : lam + 2 * Real.pi * N < θ 1) (hP : Packet (Fm Λ θ) lam p C N)
    (hbig : 2 * 10 ^ 5 * (K + 1) * C * Hc (Fm Λ θ) lam p C N ≤ N) {X : ℝ} (hX : 1.6 * Fm Λ θ (lam + 2 * Real.pi * N) ≤ X)
    (hX' : X ≤ Fm Λ θ (θ 1 - 2 * Real.pi * K)) :
    ∃ v v' : ℝ, θ 0 ≤ v ∧ v' ≤ θ 1 ∧ 2 * Real.pi * (N / (220 * Hc (Fm Λ θ) lam p C N)) ≤ v' - v ∧
      ∀ t ∈ Icc (0:ℝ) 1, θ t ∈ Ico v v' → X / 2 < ‖Λ t‖ ^ 2 ∧ ‖Λ t‖ ^ 2 < X := by
  have pi3 := Real.pi_gt_three
  have pi0 := Real.pi_pos
  have b0 := bt_nonneg
  have b1 := bt_lt
  have Fmo := h.F_mono
  set F := Fm Λ θ with hF
  have a0 : 0 < F lam := h.F_pos hlam
  set H := Hc F lam p C N with hH
  have H1 : C ≤ H := by
    have : 0 ≤ N * p / F lam := by positivity
    rw [hH, Hc]; nlinarith
  have H0 : 0 < H := by linarith
  have Ha : C * (N * p) ≤ H * F lam := by
    have : H * F lam = C * (F lam + N * p) := by rw [hH, Hc]; field_simp
    rw [this]; nlinarith
  have KC : 1 ≤ (K + 1) * C := by nlinarith
  have N0 : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hbig
  -- the numbers `J`, `A`, `q`, `m`
  obtain ⟨J, J1, J2⟩ : ∃ J : ℕ, 400 * H ≤ J ∧ (J:ℝ) ≤ 401 * H :=
    ⟨⌈400 * H⌉₊, Nat.le_ceil _, by linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 400 * H)).le]⟩
  have J0 : (0:ℝ) < J := by linarith
  obtain ⟨A, A1, A2⟩ : ∃ A : ℕ, (A:ℝ) * J ≤ N ∧ (N:ℝ) < (A + 1) * J :=
    ⟨⌊(N:ℝ) / J⌋₊, (le_div_iff₀ J0).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ J0).1 (Nat.lt_floor_add_one _)⟩
  have AH : (N:ℝ) < (A + 1) * (401 * H) := A2.trans_le (mul_le_mul_of_nonneg_left J2 (by positivity))
  have A3 : 400 * ((K + 1) * C) ≤ A := by
    have : 2 * 10 ^ 5 * ((K + 1) * C) * H < (A + 1) * 401 * H := by linarith
    have := lt_of_mul_lt_mul_right this H0.le
    linarith
  have KC1 : K + 1 ≤ (K + 1) * C := by nlinarith
  have KC2 : (K + 2) * C ≤ 2 * ((K + 1) * C) := by nlinarith
  have A400 : (400:ℝ) ≤ A := by linarith
  obtain ⟨q, q1, q2⟩ : ∃ q : ℕ, 0.003 * A + 2 * ((K + 2) * C) ≤ q ∧ (q:ℝ) ≤ 0.003 * A + 2 * ((K + 2) * C) + 1 :=
    ⟨⌈0.003 * A + 2 * ((K + 2) * C)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, K + 1 ≤ m ∧ (m:ℝ) ≤ K + 2 :=
    ⟨⌈K⌉₊ + 1, by push_cast; linarith [Nat.le_ceil K], by push_cast; linarith [Nat.ceil_lt_add_one hK]⟩
  let B : ℕ := A + 1 + q
  have eB : (B:ℝ) = A + 1 + q := by simp [B]
  have tl : ∀ {x y : ℝ}, x ≤ y → 2 * Real.pi * x ≤ 2 * Real.pi * y := fun h => mul_le_mul_of_nonneg_left h (by positivity)
  have bω : bt + 2 * Real.pi * K ≤ 2 * Real.pi * m := by have := tl m1; linarith
  -- the blocks
  let S : ℕ → ℝ := fun j => F (lam + 2 * Real.pi * (A * (j + 1 : ℕ))) - F (lam + 2 * Real.pi * (A * j))
  have Ap : 0 < A * p := by positivity
  have hS : ∀ j < J, A * p ≤ S j ∧ S j ≤ C * (A * p) := fun j hj => by
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hj
    have e : lam + 2 * Real.pi * (A * j) + 2 * Real.pi * A = lam + 2 * Real.pi * (A * (j + 1 : ℕ)) := by push_cast; ring
    have := hP.steps (u := lam + 2 * Real.pi * (A * j)) (by have : 0 ≤ 2 * Real.pi * ((A:ℝ) * j) := by positivity
                                                            linarith) A
      (by rw [e]; linarith [tl ((mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg A)).trans A1)])
    rw [e] at this
    exact ⟨this.1, this.2.trans_eq (by ring)⟩
  obtain ⟨j, j1, j2, hj⟩ := pigeon Ap hC (by linarith) hS
  have j1' : (1:ℝ) ≤ j := by exact_mod_cast j1
  have j2' : (j:ℝ) + 2 ≤ J := by exact_mod_cast j2
  set u₀ := lam + 2 * Real.pi * (A * (j + 2)) with hu
  have Aj : (A:ℝ) ≤ A * j := le_mul_of_one_le_right (by positivity) j1'
  have u0N : u₀ ≤ lam + 2 * Real.pi * N := by
    have := tl ((mul_le_mul_of_nonneg_left j2' (Nat.cast_nonneg A)).trans A1); linarith
  have hS1 : S (j + 1) = F u₀ - F (u₀ - 2 * Real.pi * A) := by
    simp only [S, hu]; push_cast; congr 2 <;> ring_nf
  have hS0 : S j = F (u₀ - 2 * Real.pi * A) - F (u₀ - 2 * Real.pi * (2 * A)) := by
    simp only [S, hu]; push_cast; congr 2 <;> ring_nf
  have qA : (q:ℝ) + m + 1 ≤ 0.03 * A := by linarith
  -- one uses `F(x + 2πn) - F(x)` for three `x`
  have T1 := hP.steps (u := u₀ - 2 * Real.pi * A - 2 * Real.pi * m)
    (by have := tl (show (m:ℝ) ≤ A * (j + 1) by linarith); rw [hu]; linarith) m
    (by have : 0 ≤ 2 * Real.pi * (A:ℝ) := by positivity
        linarith)
  have T2 := hP.steps (u := u₀ - 2 * Real.pi * (2 * A) - 2 * Real.pi * q)
    (by have := tl (show (q:ℝ) ≤ A * j by linarith); rw [hu]; linarith) q
    (by have : 0 ≤ 2 * Real.pi * (A:ℝ) := by positivity
        linarith)
  have T3 := hP.steps (u := u₀ - 2 * Real.pi * (A + B + m : ℕ))
    (by have := tl (show ((A + B + m : ℕ) : ℝ) ≤ A * (j + 2) by push_cast; rw [eB]; linarith)
        rw [hu]; linarith) (A + B + m) (by linarith)
  simp only [sub_add_cancel] at T1 T2 T3
  have ea : F (u₀ - ls A (2 * Real.pi * K)) ≥ F (u₀ - 2 * Real.pi * A - 2 * Real.pi * m) := Fmo (by unfold ls; linarith)
  have eb : F (u₀ - ll A B) ≤ F (u₀ - 2 * Real.pi * (2 * A) - 2 * Real.pi * q) := Fmo (by unfold ll; rw [eB]; linarith)
  have ec : F (u₀ - 2 * Real.pi * (A + B + m : ℕ)) ≤ F (u₀ - Lw A B (2 * Real.pi * K)) := Fmo (by unfold Lw; push_cast; linarith)
  have ed : F (u₀ - 2 * Real.pi * K) ≤ F u₀ := Fmo (sub_le_self _ (by positivity))
  have mC : (m:ℝ) * (C * p) ≤ (K + 2) * C * p := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m2 (by linarith)) hp.le
  have qp : (0.003 * A + 2 * ((K + 2) * C)) * p ≤ q * p := mul_le_mul_of_nonneg_right q1 hp.le
  have hA1 : 1 ≤ A := by have : (1:ℝ) ≤ A := by linarith
                         exact_mod_cast this
  have hL : 0 < La A (2 * Real.pi * K) := by
    have := tl (show K + 1 ≤ (A:ℝ) by linarith); unfold La; linarith
  have hθ : θ 0 + Lw A B (2 * Real.pi * K) < u₀ := by
    have := tl (show (A + B + m + 1:ℝ) ≤ A * (j + 2) by rw [eB]; linarith)
    unfold Lw; rw [hu]; linarith
  obtain ⟨main, -, -⟩ := slow_growth hB (show 0 ≤ 2 * Real.pi * K by positivity) h inj nosq hA1 (show A ≤ B by omega) hL (us := u₀) (u₀ := u₀)
    (by rw [sub_le_iff_le_add, div_le_iff₀ hL]
        have := tl (show (B:ℝ) + 2.025 * K + 0.3 ≤ 1.025 * A by rw [eB]; linarith)
        unfold La Lb; linarith)
    hθ le_rfl (by linarith) (by rw [← hF]; linarith)
    (by
      rw [← hF]
      have k1 : ((A + B + m : ℕ) : ℝ) * (C * p) ≤ 2.03 * (A * (C * p)) := by
        rw [← mul_assoc (2.03:ℝ)]; refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hp.le)
        push_cast; rw [eB]; linarith
      have k2 : 400 * (A * (C * p)) ≤ F lam := by
        have : N * (400 * (A * (C * p))) ≤ N * F lam := by
          calc (N:ℝ) * (400 * (A * (C * p))) = 400 * A * (C * (N * p)) := by ring
            _ ≤ 400 * A * (H * F lam) := mul_le_mul_of_nonneg_left Ha (by positivity)
            _ = A * (400 * H) * F lam := by ring
            _ ≤ N * F lam := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left J1 (Nat.cast_nonneg A)).trans A1) a0.le
        exact le_of_mul_le_mul_left this N0
      have k3 : F lam ≤ F (u₀ - Lw A B (2 * Real.pi * K)) := by
        refine Fmo ?_
        have := tl (show (A + B + m + 1:ℝ) ≤ A * (j + 2) by rw [eB]; linarith)
        unfold Lw; rw [hu]; linarith
      linarith) (Or.inl rfl)
  have X0 : 0 < X := lt_of_lt_of_le (mul_pos (by norm_num) (h.F_pos (hlam.trans (le_add_of_nonneg_right (by positivity))))) hX
  obtain ⟨v, v', hv, hv', hl, hx⟩ := last_doubling h (show 0 ≤ 2 * Real.pi * K by positivity) hL.le main u0N hX X0 hX'
    (by have : 0 ≤ 2 * Real.pi * (B:ℝ) := by positivity
        have : 0 ≤ 2 * Real.pi * K := by positivity
        unfold Lw at hθ; unfold La; linarith)
  refine ⟨v, v', hv, hv', ?_, hx⟩
  have e : (N:ℝ) / (220 * H) ≤ 1.9 * A := by
    rw [div_le_iff₀ (by positivity)]
    have : 400 * H ≤ A * H := mul_le_mul_of_nonneg_right A400 H0.le
    linarith
  have e2 := tl (show (N:ℝ) / (220 * H) + 3 * K + 0.3 ≤ 2 * A by linarith)
  rw [hl]; unfold La; linarith

/-! ### Jordan curves (Lemma `lem:tr-few` and Corollary `cor:tr-J1` (1)) -/

/-- A preconnected set in the circle that contains two points whose coordinates in `[0, 1)` differ by more than `1/M` contains one of the points `j/M`. -/
theorem grid_point {S : Set T} (hS : IsPreconnected S) {M : ℕ} (hM : 0 < M) {a b : T} (ha : a ∈ S) (hb : b ∈ S)
    (hab : 1 / (M:ℝ) < |(AddCircle.equivIco (1:ℝ) 0 a : ℝ) - (AddCircle.equivIco (1:ℝ) 0 b : ℝ)|) :
    ∃ j < M, (((j : ℝ) / M : ℝ) : T) ∈ S := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  let g : T → ℝ := fun y => (AddCircle.equivIco (1:ℝ) 0 y : ℝ)
  have gc : ∀ y, ((g y : ℝ) : T) = y := fun y => (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply y
  have g0 : ∀ y, 0 ≤ g y := fun y => (AddCircle.equivIco (1:ℝ) 0 y).2.1
  have g1 : ∀ y, g y < 1 := fun y => (AddCircle.equivIco (1:ℝ) 0 y).2.2.trans_eq (zero_add 1)
  by_cases h0 : ((0:ℝ) : T) ∈ S
  · exact ⟨0, hM, by simpa using h0⟩
  have cg : ContinuousOn g S := fun y hy => by
    have : y ≠ ((0:ℝ) : T) := fun e => h0 (e ▸ hy)
    exact (continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIco (1:ℝ) 0 this)).continuousWithinAt
  have main : ∀ a ∈ S, ∀ b ∈ S, 1 / (M:ℝ) < g b - g a → ∃ j < M, (((j : ℝ) / M : ℝ) : T) ∈ S := fun a ha b hb hab => by
    have k1 := Nat.le_ceil (g a * M)
    have k2 := Nat.ceil_lt_add_one (mul_nonneg (g0 a) M0.le)
    have q1 : g a ≤ (⌈g a * M⌉₊ : ℝ) / M := (le_div_iff₀ M0).2 k1
    have q2 : (⌈g a * M⌉₊ : ℝ) / M < g a + 1 / M := by rw [div_lt_iff₀ M0, add_mul, one_div_mul_cancel M0.ne']; exact k2
    obtain ⟨y, hy, e⟩ := hS.intermediate_value ha hb cg (show (⌈g a * M⌉₊ : ℝ) / M ∈ _ from ⟨q1, by linarith⟩)
    refine ⟨⌈g a * M⌉₊, ?_, by rw [← e, gc]; exact hy⟩
    have := (div_lt_one M0).1 (show (⌈g a * M⌉₊ : ℝ) / M < 1 by linarith [g1 b])
    exact_mod_cast this
  rcases lt_abs.1 hab with h | h
  · exact main b hb a ha h
  · exact main a ha b hb (by linarith)

/-- For a Jordan curve `γ` and `d > 0` there is a number `n` such that every injective path on (a translate of) `γ` has at most `n` consecutive
pieces whose end points have distance at least `d`. -/
theorem few_pieces (γ : JordanCurve) {d : ℝ} (hd : 0 < d) : ∃ n : ℕ, ∀ (Λ : ℝ → ℂ) (x : ℂ), ContinuousOn Λ (Icc 0 1) → InjOn Λ (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, ((Λ t + x).re, (Λ t + x).im) ∈ range γ.toFun) → ∀ (m : ℕ) (s : ℕ → ℝ), (∀ i ≤ m, s i ∈ Icc (0:ℝ) 1) →
    (∀ i < m, s i ≤ s (i + 1)) → (∀ i < m, d ≤ ‖Λ (s (i + 1)) - Λ (s i)‖) → m ≤ n := by
  -- uniform continuity of `γ`
  have cf : ContinuousOn (fun r : ℝ => γ.toFun (r : T)) (Icc 0 1) := (γ.continuous'.comp (AddCircle.continuous_mk' (1:ℝ))).continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous cf) (d / 2) (by positivity)
  obtain ⟨M', hM'⟩ := exists_nat_one_div_lt hδ
  let M := M' + 1
  have hM : 0 < M := Nat.succ_pos _
  have hMδ : 1 / (M:ℝ) < δ := by simpa [M] using hM'
  refine ⟨2 * M, fun Λ x cΛ inj hγ m s hs hmono hdist => ?_⟩
  choose! φ hφ using hγ
  have emb := (γ.continuous'.isClosedEmbedding γ.injective').isEmbedding
  have cφ : ContinuousOn φ (Icc 0 1) := by
    rw [emb.continuousOn_iff]
    have c1 : ContinuousOn (fun t => ((Λ t + x).re, (Λ t + x).im)) (Icc 0 1) :=
      (Complex.continuous_re.comp_continuousOn (cΛ.add continuousOn_const)).prodMk (Complex.continuous_im.comp_continuousOn (cΛ.add continuousOn_const))
    exact c1.congr fun t ht => hφ t ht
  have iφ : InjOn φ (Icc 0 1) := fun a ha b hb e => by
    have := (hφ a ha).symm.trans ((congrArg γ.toFun e).trans (hφ b hb))
    have : Λ a + x = Λ b + x := Complex.ext (Prod.ext_iff.1 this).1 (Prod.ext_iff.1 this).2
    exact inj ha hb (add_right_cancel this)
  have sub : ∀ i < m, Icc (s i) (s (i + 1)) ⊆ Icc 0 1 := fun i hi => Icc_subset_Icc (hs i hi.le).1 (hs (i + 1) hi).2
  have gp : ∀ i < m, ∃ j < M, ∃ r ∈ Icc (s i) (s (i + 1)), φ r = (((j : ℝ) / M : ℝ) : T) := fun i hi => by
    have a := hs i hi.le
    have b := hs (i + 1) hi
    refine (grid_point (isPreconnected_Icc.image φ (cφ.mono (sub i hi))) hM (mem_image_of_mem _ (left_mem_Icc.2 (hmono i hi)))
      (mem_image_of_mem _ (right_mem_Icc.2 (hmono i hi))) (hMδ.trans_le ?_)).imp fun j hj => ⟨hj.1, hj.2⟩
    by_contra hcon
    push Not at hcon
    have gc : ∀ y : T, (((AddCircle.equivIco (1:ℝ) 0 y : ℝ) : ℝ) : T) = y := fun y => (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply y
    have gI : ∀ y : T, (AddCircle.equivIco (1:ℝ) 0 y : ℝ) ∈ Icc (0:ℝ) 1 := fun y =>
      ⟨(AddCircle.equivIco (1:ℝ) 0 y).2.1, ((AddCircle.equivIco (1:ℝ) 0 y).2.2.trans_eq (zero_add 1)).le⟩
    have h1 := hu _ (gI (φ (s i))) _ (gI (φ (s (i + 1)))) (by rw [Real.dist_eq]; exact hcon)
    simp only [gc] at h1
    rw [hφ _ a, hφ _ b, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h1
    have h2 := Complex.norm_le_abs_re_add_abs_im (Λ (s (i + 1)) - Λ (s i))
    have e1 : (Λ (s i) + x).re - (Λ (s (i + 1)) + x).re = -(Λ (s (i + 1)) - Λ (s i)).re := by simp
    have e2 : (Λ (s i) + x).im - (Λ (s (i + 1)) + x).im = -(Λ (s (i + 1)) - Λ (s i)).im := by simp
    simp only [e1, e2, abs_neg] at h1
    linarith [hdist i hi]
  choose! j hjM r hr hjr using gp
  have smono : ∀ i k, i + k ≤ m → s i ≤ s (i + k) := fun i k => by
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro h; exact (ih (by omega)).trans (hmono (i + k) (by omega))
  -- the even pieces have different grid points
  have key : ∀ i i', i + 2 ≤ i' → i' < m → j i ≠ j i' := fun i i' h1 h2 e => by
    have hi : i < m := by omega
    have e1 := (hjr i hi).trans ((congrArg (fun j : ℕ => (((j : ℝ) / M : ℝ) : T)) e).trans (hjr i' h2).symm)
    have e2 := iφ (sub i hi (hr i hi)) (sub i' h2 (hr i' h2)) e1
    have a1 := smono (i + 2) (i' - (i + 2)) (by omega)
    rw [show i + 2 + (i' - (i + 2)) = i' by omega] at a1
    have a2 := hmono (i + 1) (by omega)
    have a3 : s (i + 1) = s (i + 1 + 1) := le_antisymm a2 (a1.trans ((hr i' h2).1.trans (e2 ▸ (hr i hi).2)))
    have := hdist (i + 1) (by omega)
    rw [← a3, sub_self, norm_zero] at this
    linarith
  have card : ((m + 1) / 2) ≤ M := by
    have := Finset.card_le_card_of_injOn (s := Finset.range ((m + 1) / 2)) (t := Finset.range M) (fun k => j (2 * k))
      (fun k hk => by
        have hk' : k < (m + 1) / 2 := by simpa using hk
        simpa using hjM (2 * k) (by omega))
      (fun k hk k' hk' e => by
        have h1 : k < (m + 1) / 2 := by simpa using hk
        have h2 : k' < (m + 1) / 2 := by simpa using hk'
        rcases lt_trichotomy k k' with h | h | h
        · exact absurd e (key (2 * k) (2 * k') (by omega) (by omega))
        · exact h
        · exact absurd e.symm (key (2 * k') (2 * k) (by omega) (by omega)))
    simpa using this
  omega

/-- **Few turns at a fixed distance** (the counting part of Lemma `lem:tr-few`). For `γ` and `X > 0` there is a number `n` such that for every injective path `Λ` on
`γ - x`, `x` any point, with level `θ`: if `|z|² > X/2` for all levels in `[v, v')`, `θ(0) ≤ v`, `v' ≤ θ(1)`, then `v' - v ≤ π (n + 1)`. -/
theorem few_turns (γ : JordanCurve) {X : ℝ} (hX : 0 < X) : ∃ n : ℕ, ∀ (Λ : ℝ → ℂ) (θ : ℝ → ℝ) (x : ℂ), IsLevel Λ θ (Icc 0 1) →
    InjOn Λ (Icc 0 1) → (∀ t ∈ Icc (0:ℝ) 1, ((Λ t + x).re, (Λ t + x).im) ∈ range γ.toFun) → ∀ v v' : ℝ, θ 0 ≤ v → v' ≤ θ 1 →
    (∀ t ∈ Icc (0:ℝ) 1, θ t ∈ Ico v v' → X / 2 < ‖Λ t‖ ^ 2) → v' - v ≤ Real.pi * (n + 1) := by
  have pi0 := Real.pi_pos
  obtain ⟨n, hn⟩ := few_pieces γ (Real.sqrt_pos.2 (show 0 < 2 * X by positivity))
  refine ⟨n, fun Λ θ x hΛ inj hγ v v' h0 h1 hρ => ?_⟩
  by_contra hcon
  push Not at hcon
  have lv : ∀ i ≤ n + 1, v ≤ v + Real.pi * (i:ℕ) ∧ v + Real.pi * (i:ℕ) < v' := fun i hi => by
    have a : (i:ℝ) ≤ n + 1 := by exact_mod_cast hi
    have b : 0 ≤ Real.pi * (i:ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left a pi0.le
    constructor <;> linarith
  -- the first times with the levels `v + π i`
  have first : ∀ i ≤ n + 1, ∃ s ∈ Icc (0:ℝ) 1, θ s = v + Real.pi * (i:ℕ) ∧ ∀ t ∈ Icc (0:ℝ) 1, v + Real.pi * (i:ℕ) ≤ θ t → s ≤ t := fun i hi => by
    obtain ⟨l0, l1⟩ := lv i hi
    have cK : IsCompact (Icc (0:ℝ) 1 ∩ θ ⁻¹' {v + Real.pi * (i:ℕ)}) := isCompact_Icc.of_isClosed_subset
      (hΛ.contLevel.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have ne : (Icc (0:ℝ) 1 ∩ θ ⁻¹' {v + Real.pi * (i:ℕ)}).Nonempty := by
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one hΛ.contLevel (show v + Real.pi * (i:ℕ) ∈ _ from ⟨by linarith, by linarith⟩)
      exact ⟨s, hs, e⟩
    obtain ⟨s, hs, hm⟩ := cK.exists_isMinOn ne continuousOn_id
    refine ⟨s, hs.1, hs.2, fun t ht hle => ?_⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc ht.1 (hΛ.contLevel.mono (Icc_subset_Icc_right ht.2))
      (show v + Real.pi * (i:ℕ) ∈ _ from ⟨by linarith, hle⟩)
    exact (show s ≤ r from hm ⟨⟨hr.1, hr.2.trans ht.2⟩, e⟩).trans hr.2
  choose! s hs hsl hsm using first
  have := hn Λ x hΛ.cont inj hγ (n + 1) s hs (fun i hi => hsm i hi.le _ (hs _ hi) (by
    rw [hsl (i + 1) hi]; push_cast; linarith)) (fun i hi => by
      have ρ1 := hρ _ (hs i hi.le) (by rw [hsl i hi.le]; exact lv i hi.le)
      have ρ2 := hρ _ (hs (i + 1) hi) (by rw [hsl (i + 1) hi]; exact lv (i + 1) hi)
      have p1 := hΛ.polar _ (hs i hi.le)
      have p2 := hΛ.polar _ (hs (i + 1) hi)
      rw [hsl i hi.le] at p1
      rw [hsl (i + 1) hi, show ((v + Real.pi * ((i + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I = ((v + Real.pi * (i:ℕ) : ℝ) : ℂ) * I + Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I] at p2
      generalize Λ (s i) = z at *
      generalize Λ (s (i + 1)) = w at *
      have e : ‖w - z‖ = ‖z‖ + ‖w‖ := by
        have e1 : w - z = ((-(‖z‖ + ‖w‖) : ℝ) : ℂ) * Complex.exp (((v + Real.pi * (i:ℕ) : ℝ) : ℂ) * I) := by
          nth_rw 1 [p1, p2]; push_cast; ring
        rw [e1, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), mul_one]
      rw [e]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have q : X / 2 ≤ ‖z‖ * ‖w‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, sq (X / 2)]; exact mul_le_mul ρ1.le ρ2.le (by positivity) (by positivity)
      nlinarith)
  omega

theorem HasSquare.translate {Λ : ℝ → ℂ} {S : Set ℝ} (h : HasSquare (Λ '' S)) (x : ℂ) : HasSquare ((fun t => Λ t + x) '' S) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, h1, h2, h3⟩ := h
  exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, fun e => h1 (add_right_cancel e),
    by linear_combination h2, by linear_combination h3⟩

/-- **Packets on transit arcs of a Jordan curve** (Corollary `cor:tr-J1` (1)). For a Jordan curve `γ` and `X > 0` there is a number `n = n(γ, X)` such that the following holds
for all `K ≥ 0`, `C ≥ 1`, `p > 0`, all points `x` and all injective `2 π K`-increasing paths `Λ` with `Λ + x ⊂ γ`: if `Λ` has a packet of `N` turns from the
level `lam` on, with `1.6 F(lam + 2 π N) ≤ X ≤ F(θ(1) - 2 π K)`, then `γ` has an inscribed square or `N ≤ max(2·10⁵ (K + 1) C H, 110 H (n + 1))`,
`H = C (1 + N p / F(lam))`. -/
theorem jordan_packet (hB : BrouwerBox 4) (γ : JordanCurve) {X : ℝ} (hX : 0 < X) : ∃ n : ℕ, ∀ (K C p lam : ℝ) (N : ℕ) (Λ : ℝ → ℂ) (θ : ℝ → ℝ) (x : ℂ),
    0 ≤ K → 1 ≤ C → 0 < p → Increasing (2 * Real.pi * K) Λ θ → InjOn Λ (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, ((Λ t + x).re, (Λ t + x).im) ∈ range γ.toFun) → θ 0 ≤ lam → lam + 2 * Real.pi * N < θ 1 → Packet (Fm Λ θ) lam p C N →
    1.6 * Fm Λ θ (lam + 2 * Real.pi * N) ≤ X → X ≤ Fm Λ θ (θ 1 - 2 * Real.pi * K) →
    InscribesSquare (range γ.toFun) ∨
      (N:ℝ) ≤ max (2 * 10 ^ 5 * (K + 1) * C * Hc (Fm Λ θ) lam p C N) (110 * Hc (Fm Λ θ) lam p C N * (n + 1)) := by
  obtain ⟨n, hn⟩ := few_turns γ hX
  refine ⟨n, fun K C p lam N Λ θ x hK hC hp h inj hγ hlam hN hP h1 h2 => ?_⟩
  by_cases sq : HasSquare (Λ '' Icc 0 1)
  · left
    refine (HasSquare.translate sq x).inscribes ?_
    rintro _ ⟨t, ht, rfl⟩; exact hγ t ht
  right
  rw [le_max_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  obtain ⟨v, v', hv, hv', hl, hx⟩ := packet_slow hB hK hC hp h inj sq hlam hN hP c1.le h1 h2
  have a := hl.trans (hn Λ θ x h.level inj hγ v v' hv hv' fun t ht htv => (hx t ht htv).1)
  have H0 : 0 < Hc (Fm Λ θ) lam p C N := by
    have : 0 < Fm Λ θ lam := h.F_pos hlam
    unfold Hc; positivity
  have b : (N:ℝ) / (220 * Hc (Fm Λ θ) lam p C N) ≤ (n + 1) / 2 := by
    refine le_of_mul_le_mul_left (a := 2 * Real.pi) ?_ (by positivity)
    linarith
  rw [div_le_iff₀ (by positivity)] at b
  linarith

/-- The uniform form: for a Jordan curve `γ` without inscribed squares, `X > 0` and bounds `K₀, C₀, t₀` there is `N₀` such that no injective `2 π K`-increasing arc of
`γ` about any point `x`, `K ≤ K₀`, contains a packet of more than `N₀` turns with `C ≤ C₀`, `N p ≤ t₀ F(lam)` and outer bound `1.6 F(lam + 2 π N) ≤ X`, if it
reaches `|z - x|² ≥ X` at a level `≤ θ(1) - 2 π K`. (It is not known whether such a curve `γ` exists.) -/
theorem jordan_packet_uniform (hB : BrouwerBox 4) (γ : JordanCurve) (nosq : ¬ InscribesSquare (range γ.toFun)) {X : ℝ} (hX : 0 < X) (K₀ C₀ t₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ (K C p lam : ℝ) (N : ℕ) (Λ : ℝ → ℂ) (θ : ℝ → ℝ) (x : ℂ),
    0 ≤ K → K ≤ K₀ → 1 ≤ C → C ≤ C₀ → 0 < p → N * p ≤ t₀ * Fm Λ θ lam → Increasing (2 * Real.pi * K) Λ θ → InjOn Λ (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, ((Λ t + x).re, (Λ t + x).im) ∈ range γ.toFun) → θ 0 ≤ lam → lam + 2 * Real.pi * N < θ 1 → Packet (Fm Λ θ) lam p C N →
    1.6 * Fm Λ θ (lam + 2 * Real.pi * N) ≤ X → X ≤ Fm Λ θ (θ 1 - 2 * Real.pi * K) → N ≤ N₀ := by
  obtain ⟨n, hn⟩ := jordan_packet hB γ hX
  refine ⟨⌈max (2 * 10 ^ 5 * (K₀ + 1) * C₀ * (C₀ * (1 + t₀))) (110 * (C₀ * (1 + t₀)) * (n + 1))⌉₊,
    fun K C p lam N Λ θ x hK hK' hC hC' hp ht h inj hγ hlam hN hP h1 h2 => ?_⟩
  have F0 : 0 < Fm Λ θ lam := h.F_pos hlam
  have q0 : 0 ≤ N * p / Fm Λ θ lam := by positivity
  have q1 : N * p / Fm Λ θ lam ≤ t₀ := (div_le_iff₀ F0).2 ht
  have H1 : Hc (Fm Λ θ) lam p C N ≤ C₀ * (1 + t₀) := by
    unfold Hc; exact mul_le_mul hC' (by linarith) (by linarith) (by linarith)
  have H0 : 0 ≤ Hc (Fm Λ θ) lam p C N := by unfold Hc; exact mul_nonneg (by linarith) (by linarith)
  have b := (hn K C p lam N Λ θ x hK hC hp h inj hγ hlam hN hP h1 h2).resolve_left nosq
  refine Nat.cast_le.1 ((b.trans (max_le_max ?_ ?_)).trans (Nat.le_ceil _))
  · have : (K + 1) * C ≤ (K₀ + 1) * C₀ := mul_le_mul (by linarith) hC' (by linarith) (by linarith)
    have := mul_le_mul this H1 H0 (mul_nonneg (by linarith) (by linarith))
    linarith
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Graphs and Fermat's spiral -/

/-- A graph `|z|² = P(θ)`, `α ≤ θ ≤ α + D`, with `P > 0` continuous and nondecreasing, is `0`-increasing. -/
theorem increasing_graph {P : ℝ → ℝ} {α D : ℝ} (hD : 0 ≤ D) (cP : ContinuousOn P (Icc α (α + D))) (mP : MonotoneOn P (Icc α (α + D)))
    (pP : ∀ u ∈ Icc α (α + D), 0 < P u) :
    Increasing 0 (fun t => (√(P (α + t * D)) : ℂ) * Complex.exp (((α + t * D : ℝ) : ℂ) * I)) (fun t => α + t * D) := by
  have mp : ∀ t ∈ Icc (0:ℝ) 1, α + t * D ∈ Icc α (α + D) := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have L := isLevel_polar (ρ := fun t => P (α + t * D)) (θ := fun t => α + t * D) (S := Icc 0 1) (cP.comp (by fun_prop) mp) (by fun_prop)
    fun t ht => pP _ (mp t ht)
  refine ⟨L.1, fun t ht => by linarith [(mp t ht).1], fun t ht => by linarith [(mp t ht).2], fun t ht t' ht' hle => ?_⟩
  rw [L.2 t ht, L.2 t' ht']
  exact mP (mp t' ht') (mp t ht) (by linarith)

/-- The arc `√u e^{iu}`, `α ≤ u ≤ α + D`, of Fermat's spiral. -/
noncomputable def farc (α D t : ℝ) : ℂ := arm 1 (α + t * D)

section Fermat
variable {α D : ℝ}

theorem farc_mem (hD : 0 < D) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : α ≤ α + t * D ∧ α + t * D ≤ α + D :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

theorem farc_increasing (hα : 0 < α) (hD : 0 < D) : Increasing 0 (farc α D) (fun t => α + t * D) := by
  have := increasing_graph (P := fun u => 1 * u) (α := α) (D := D) hD.le (by fun_prop) (fun a _ b _ h => by simpa using h)
    fun u hu => by linarith [hu.1]
  exact this

theorem farc_norm (hα : 0 < α) (hD : 0 < D) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖farc α D t‖ ^ 2 = α + t * D := by
  rw [farc, norm_arm (by linarith [(farc_mem (α := α) hD ht).1]), one_mul]

theorem farc_inj (hα : 0 < α) (hD : 0 < D) : InjOn (farc α D) (Icc 0 1) := fun t ht s hs e => by
  have := farc_norm hα hD ht
  rw [e, farc_norm hα hD hs] at this
  exact mul_right_cancel₀ hD.ne' (by linarith : t * D = s * D)

/-- For the arc of Fermat's spiral `F(u) = u`. -/
theorem farc_F (hα : 0 < α) (hD : 0 < D) {u : ℝ} (hu : u ∈ Icc α (α + D)) : Fm (farc α D) (fun t => α + t * D) u = u := by
  refine le_antisymm (F_le (by linarith [hu.1]) fun t ht h => by rw [farc_norm hα hD ht]; exact h) ?_
  have ht : (u - α) / D ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith [hu.1]) hD.le, (div_le_one hD).2 (by linarith [hu.2])⟩
  have e : α + (u - α) / D * D = u := by field_simp; ring
  have := (farc_increasing hα hD).le_F ht (u := u) e.le
  rwa [farc_norm hα hD ht, e] at this

/-- The arc contains no four vertices of a square (`Spiral.fermat_spiral_no_square`). -/
theorem farc_no_square (hα : 0 < α) (hD : 0 < D) : ¬ HasSquare (farc α D '' Icc 0 1) := fun h => by
  have key : ∀ z ∈ farc α D '' Icc 0 1, ((z.re, z.im) : Plane) ∈ {q : Plane | ∃ u, 0 ≤ u ∧ q = Spiral.polar (1 * √(1 * u)) u} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨α + t * D, by linarith [(farc_mem (α := α) hD ht).1], ?_⟩
    unfold farc arm Spiral.polar
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_mul (√_)]
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, sq⟩ := h.inscribes key
  exact Spiral.fermat_spiral_no_square one_pos (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) ha hb hc hd sq

/-- Every part of the arc is a packet with `p = 2 π`, `C = 1`. -/
theorem farc_packet (hα : 0 < α) (hD : 0 < D) {lam : ℝ} {N : ℕ} (h0 : α ≤ lam) (h1 : lam + 2 * Real.pi * N ≤ α + D) :
    Packet (Fm (farc α D) (fun t => α + t * D)) lam (2 * Real.pi) 1 N := fun u hu => by
  have pi0 := Real.pi_pos
  rw [farc_F hα hD ⟨by linarith [hu.1], by linarith [hu.2]⟩, farc_F hα hD ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  constructor <;> linarith

end Fermat

/-! ### Witnesses -/

/-- `growth` for `F(u) = u`, `L₁ = L₂ = 1` (Fermat's law), with equality in the hypothesis. -/
example : ((3:ℝ) + 1 / 2) - 0 ≤ (1 + 2 * (1 / 1 - 1)) * (3 - 0) + 2 * (2 - 0) := by
  have := growth (F := fun u : ℝ => u) (v₀ := 2) (v₁ := 10) (L₁ := 1) (L₂ := 1) (w := 3) one_pos zero_le_one (monotone_id.monotoneOn _)
    (fun v _ => by linarith) (by norm_num)
  norm_num at this ⊢

/-- `one_sign` and `one_sign'` for `|Λ₀(s)|² = 2 + s`, level `0`, and three circular paths `e^{i(8t - 4)}`, `n k = 0`: here `E = 1 + s > 0`. -/
example (hB : BrouwerBox 4) : ∃ (Λ : Fin 4 → ℝ → ℂ) (θ : Fin 4 → ℝ → ℝ),
    (∃ t ∈ ZSet (1/2) Λ θ (fun _ => 0) (fun _ => 1) (fun _ => 0), t 0 = 1 ∧ 0 < flag Λ t) ∧
    ((∀ s ∈ uIcc (0:ℝ) 1, ∃ t ∈ ZSet (1/2) Λ θ (fun _ => 0) (fun _ => 1) (fun _ => 0), t 0 = s ∧ 0 < flag Λ t) ∨
      ∀ s ∈ uIcc (0:ℝ) 1, ∃ t ∈ ZSet (1/2) Λ θ (fun _ => 0) (fun _ => 1) (fun _ => 0), t 0 = s ∧ flag Λ t < 0) := by
  let ρ : Fin 4 → ℝ → ℝ := ![fun s => 2 + s, fun _ => 1, fun _ => 1, fun _ => 1]
  let θ : Fin 4 → ℝ → ℝ := ![fun _ => 0, fun t => 8 * t - 4, fun t => 8 * t - 4, fun t => 8 * t - 4]
  have L : ∀ k, IsLevel (fun t => (√(ρ k t) : ℂ) * Complex.exp ((θ k t : ℝ) * I)) (θ k) (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ‖(√(ρ k t) : ℂ) * Complex.exp ((θ k t : ℝ) * I)‖ ^ 2 = ρ k t := fun k => by
    refine isLevel_polar ?_ ?_ fun t ht => ?_ <;> fin_cases k <;> simp [ρ, θ] <;> first | fun_prop | linarith [ht.1]
  have u01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have b1 := bt_lt
  have θk : ∀ k ≠ 0, θ k = fun t => 8 * t - 4 := fun k hk => by fin_cases k <;> simp [θ] at hk ⊢
  have fl : ∀ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc (0:ℝ) 1) →
      0 < flag (fun k t => (√(ρ k t) : ℂ) * Complex.exp ((θ k t : ℝ) * I)) t := fun t ht => by
    simp only [flag]; rw [(L 0).2 _ (ht 0), (L 1).2 _ (ht 1), (L 2).2 _ (ht 2), (L 3).2 _ (ht 3)]
    simp [ρ]; linarith [(ht 0).1]
  have hZ : ∀ t ∈ ZSet (1/2) (fun k t => (√(ρ k t) : ℂ) * Complex.exp ((θ k t : ℝ) * I)) θ (fun _ => 0) (fun _ => 1) (fun _ => 0), 0 < flag _ t :=
    fun t ht => fl t fun k => by rw [← u01]; exact ht.1 k
  have lo : ∀ k ≠ 0, ∀ s ∈ uIcc (0:ℝ) 1, θ k 0 + 2 * Real.pi * ((0:ℤ):ℝ) < θ 0 s - beta (1/2) := fun k hk s _ => by
    change _ < _ - bt
    rw [θk k hk]; simp [θ]; linarith
  have hi : ∀ k ≠ 0, ∀ s ∈ uIcc (0:ℝ) 1, θ 0 s + beta (1/2) < θ k 1 + 2 * Real.pi * ((0:ℤ):ℝ) := fun k hk s _ => by
    change _ + bt < _
    rw [θk k hk]; simp [θ]; linarith
  exact ⟨_, θ, (one_sign hB (by norm_num) (by norm_num) (fun k => by rw [u01]; exact (L k).1) rfl lo hi fun t ht => (hZ t ht).ne').2
      (fun t ht _ => hZ t ht),
    one_sign' hB (by norm_num) (by norm_num) (fun k => by rw [u01]; exact (L k).1) rfl lo hi fun t ht => (hZ t ht).ne'⟩

/-- All hypotheses of `slow_growth` hold for the arc `√u e^{iu}`, `10⁵ ≤ u ≤ 10⁵ + 3000`, `ω = 0`, `(A, B) = (100, 101)`, `u_s = u₀ = 10⁵ + 2000`. -/
theorem witness_slow_growth : let Λ := farc (10 ^ 5) 3000
    let θ := fun t : ℝ => (10:ℝ) ^ 5 + t * 3000
    Increasing 0 Λ θ ∧ InjOn Λ (Icc 0 1) ∧ ¬ HasSquare (Λ '' Icc 0 1) ∧ 0 < La 100 0 ∧ Lb 101 0 / La 100 0 - 1 ≤ 1 / 40 ∧
    θ 0 + Lw 100 101 0 < 10 ^ 5 + 2000 ∧ (10:ℝ) ^ 5 + 2000 < θ 1 ∧
    Fm Λ θ (10 ^ 5 + 2000) - Fm Λ θ (10 ^ 5 + 2000 - ls 100 0) ≤ Fm Λ θ (10 ^ 5 + 2000 - ls 100 0) - Fm Λ θ (10 ^ 5 + 2000 - ll 100 101) ∧
    Fm Λ θ (10 ^ 5 + 2000 - 0) - Fm Λ θ (10 ^ 5 + 2000 - Lw 100 101 0) ≤ 1 / 40 * Fm Λ θ (10 ^ 5 + 2000 - Lw 100 101 0) := by
  intro Λ θ
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have b0 := bt_nonneg
  have b1 := bt_lt
  have a0 : (0:ℝ) < 10 ^ 5 := by norm_num
  have F : ∀ u ∈ Icc ((10:ℝ) ^ 5) (10 ^ 5 + 3000), Fm Λ θ u = u := fun u hu => farc_F a0 (by norm_num) hu
  have L0 : 0 < La 100 0 := by unfold La; push_cast; linarith
  refine ⟨farc_increasing a0 (by norm_num), farc_inj a0 (by norm_num), farc_no_square a0 (by norm_num), L0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ L0]; unfold La Lb; push_cast; linarith
  · simp only [θ]; unfold Lw; push_cast; linarith
  · simp only [θ]; norm_num
  · unfold ls ll; push_cast
    rw [F _ ⟨by linarith, by linarith⟩, F _ ⟨by linarith, by linarith⟩, F _ ⟨by linarith, by linarith⟩]; linarith
  · unfold Lw; push_cast
    rw [F _ ⟨by linarith, by linarith⟩, F _ ⟨by linarith, by linarith⟩]; linarith

example (hB : BrouwerBox 4) : ∀ v ∈ Icc ((10:ℝ) ^ 5 + 2000 - 0) (10 ^ 5 + 1 * 3000 - 0),
    Fm (farc (10 ^ 5) 3000) (fun t => 10 ^ 5 + t * 3000) v ≤ 1.26 * Fm (farc (10 ^ 5) 3000) (fun t => 10 ^ 5 + t * 3000) (v - La 100 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := witness_slow_growth
  exact (slow_growth hB le_rfl h1 h2 h3 (by norm_num) (by norm_num) h4 h5 h6 le_rfl h7 h8 h9 (Or.inl rfl)).1

/-- The set `Zp` is not empty for this arc: over the parameter `9/10` there is a point of it. -/
example (hB : BrouwerBox 4) : ∃ z ∈ Zp 100 101 (farc (10 ^ 5) 3000) (fun t => 10 ^ 5 + t * 3000), z 0 = 9 / 10 := by
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have b0 := bt_nonneg
  have b1 := bt_lt
  let a : Fin 4 → ℝ := ![9 / 10, 0, 0, 0]
  let b : Fin 4 → ℝ := ![9 / 10, 1, 1, 1]
  have sub : ∀ k, uIcc (a k) (b k) ⊆ uIcc 0 1 := fun k => by
    rw [uIcc_of_le zero_le_one]
    fin_cases k <;> simp [a, b]
    norm_num
  have L := (farc_increasing (α := 10 ^ 5) (D := 3000) (by norm_num) (by norm_num)).level
  obtain ⟨z, hz, e⟩ := exists_over hB (κ := 1 / 2) (by norm_num) (by norm_num) (Λ := fun _ => farc (10 ^ 5) 3000)
    (θ := fun _ t => 10 ^ 5 + t * 3000) (a := a) (b := b) (n := pat 100 101)
    (fun k => L.mono (by rw [← uIcc_of_le zero_le_one]; exact sub k)) rfl
    (fun k hk s hs => by
      have e : s = 9 / 10 := by simpa [a, b] using hs
      change _ < _ - bt
      rw [e]; fin_cases k <;> simp [a, pat] at hk ⊢ <;> linarith)
    (fun k hk s hs => by
      have e : s = 9 / 10 := by simpa [a, b] using hs
      change _ + bt < _
      rw [e]; fin_cases k <;> simp [b, pat] at hk ⊢ <;> linarith)
    (s := 9 / 10) (by simp [a, b])
  exact ⟨z, ⟨fun k => sub k (hz.1 k), hz.2⟩, e⟩

/-- All hypotheses of `packet_slow` hold for the arc `√u e^{iu}`, `10⁸ ≤ u ≤ 2·10⁸`, with `K = 0`, `C = 1`, `p = 2 π`, the packet of the first `N = 250000`
turns, and `X = 1.7·10⁸`. -/
theorem witness_packet : let Λ := farc (10 ^ 8) (10 ^ 8)
    let θ := fun t : ℝ => (10:ℝ) ^ 8 + t * 10 ^ 8
    Increasing (2 * Real.pi * 0) Λ θ ∧ InjOn Λ (Icc 0 1) ∧ ¬ HasSquare (Λ '' Icc 0 1) ∧ θ 0 ≤ 10 ^ 8 ∧
    (10:ℝ) ^ 8 + 2 * Real.pi * (250000:ℕ) < θ 1 ∧ Packet (Fm Λ θ) (10 ^ 8) (2 * Real.pi) 1 250000 ∧
    2 * 10 ^ 5 * ((0:ℝ) + 1) * 1 * Hc (Fm Λ θ) (10 ^ 8) (2 * Real.pi) 1 250000 ≤ (250000:ℕ) ∧
    1.6 * Fm Λ θ (10 ^ 8 + 2 * Real.pi * (250000:ℕ)) ≤ 1.7 * 10 ^ 8 ∧ 1.7 * 10 ^ 8 ≤ Fm Λ θ (θ 1 - 2 * Real.pi * 0) := by
  intro Λ θ
  have pi0 := Real.pi_pos
  have pi4 := Real.pi_lt_d2
  have a0 : (0:ℝ) < 10 ^ 8 := by norm_num
  have F : ∀ u ∈ Icc ((10:ℝ) ^ 8) (10 ^ 8 + 10 ^ 8), Fm Λ θ u = u := fun u hu => farc_F a0 a0 hu
  refine ⟨by rw [mul_zero]; exact farc_increasing a0 a0, farc_inj a0 a0, farc_no_square a0 a0, by simp [θ], ?_,
    farc_packet a0 a0 le_rfl ?_, ?_, ?_, ?_⟩
  · simp only [θ]; push_cast; linarith
  · push_cast; linarith
  · unfold Hc; rw [F _ ⟨le_rfl, by linarith⟩]; push_cast; linarith
  · push_cast; rw [F _ ⟨by linarith, by linarith⟩]; linarith
  · have e : θ 1 - 2 * Real.pi * 0 = 10 ^ 8 + 10 ^ 8 := by simp only [θ]; ring
    rw [e, F _ ⟨by linarith, le_rfl⟩]; linarith

example (hB : BrouwerBox 4) : ∃ v v' : ℝ, 2 * Real.pi * ((250000:ℕ) / (220 * Hc (Fm (farc (10 ^ 8) (10 ^ 8)) (fun t => 10 ^ 8 + t * 10 ^ 8))
    (10 ^ 8) (2 * Real.pi) 1 250000)) ≤ v' - v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := witness_packet
  obtain ⟨v, v', -, -, h, -⟩ := packet_slow hB le_rfl le_rfl (by positivity) h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨v, v', h⟩

/-! An explicit Jordan curve that contains the arc `√u e^{iu}`, `10 ≤ u ≤ 10 + 20 π`: this arc, half a circle, the opposite arc, half a circle. The curve `wit` of
`OuterExit` is used, with another function `|z|²`. -/

/-- `10 + 2 (|wit(t)|² - 100)`. -/
noncomputable def wr2 (t : ℝ) : ℝ := 10 + 2 * (wr t - 100)

/-- The closed path on `[0, 4]`. -/
noncomputable def wit2 (t : ℝ) : ℂ := (√(wr2 t) : ℂ) * Complex.exp (((wr2 t + Real.pi * wh t : ℝ) : ℂ) * I)

theorem wit2_level : IsLevel wit2 (fun t => wr2 t + Real.pi * wh t) univ ∧ ∀ t ∈ univ, ‖wit2 t‖ ^ 2 = wr2 t := by
  have cw : Continuous wh := by unfold wh cl; fun_prop
  have cr : Continuous wr2 := by unfold wr2; exact continuous_const.add (continuous_const.mul (continuous_wr.sub continuous_const))
  exact isLevel_polar cr.continuousOn (cr.add (continuous_const.mul cw)).continuousOn fun t _ => by
    have := (wr_mem t).1; unfold wr2; linarith

theorem wit2_inj {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 4) (hs : s ∈ Icc (0:ℝ) 4) (h : wit2 t = wit2 s) : t = s ∨ t = 0 ∧ s = 4 ∨ t = 4 ∧ s = 0 := by
  have pi0 := Real.pi_pos
  have r : wr2 t = wr2 s := by rw [← wit2_level.2 t trivial, ← wit2_level.2 s trivial, h]
  have l : wh t = wh s := by
    have p1 := wit2_level.1.polar t trivial
    have p2 := wit2_level.1.polar s trivial
    rw [h] at p1
    have e := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (wit2_level.1.ne s trivial))) (p1.symm.trans p2)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have := congrArg Complex.im hk
    simp at this
    have h2 : Real.pi * (wh t - wh s) = Real.pi * (2 * k) := by linarith
    have h3 := mul_left_cancel₀ (by positivity) h2
    have a := wh_mem ht
    have b := wh_mem hs
    have k1 : (-1 : ℝ) < k := by linarith [a.1, b.2]
    have k2 : (k : ℝ) < 1 := by linarith [a.2, b.1]
    have : k = 0 := by
      have : (-1 : ℤ) < k := by exact_mod_cast k1
      have : k < 1 := by exact_mod_cast k2
      omega
    rw [this] at h3; push_cast at h3; linarith
  refine wit_inj ht hs ?_
  have : wr t = wr s := by unfold wr2 at r; linarith
  rw [wit, wit, wl, wl, this, l]

theorem wit2_four : wit2 4 = wit2 0 := by
  have e4 : wr 4 = 100 ∧ wh 4 = 0 := by
    rcases wit_cases (t := 4) ⟨by norm_num, le_rfl⟩ with h | h | h | h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · exact ⟨h.2.1, by rw [h.2.2]; ring⟩
  have e0 : wr 0 = 100 ∧ wh 0 = 0 := by
    rcases wit_cases (t := 0) ⟨le_rfl, by norm_num⟩ with h | h | h | h
    · exact ⟨by rw [h.2.1]; ring, h.2.2⟩
    · norm_num at h
    · norm_num at h
    · norm_num at h
  unfold wit2 wr2; rw [e4.1, e4.2, e0.1, e0.2]

/-- The closed path `wit2` as a Jordan curve. -/
noncomputable def witCurve2 : JordanCurve where
  toFun := AddCircle.liftIco 1 0 fun x => ((wit2 (4 * x)).re, (wit2 (4 * x)).im)
  continuous' := by
    refine AddCircle.liftIco_continuous ?_ ?_
    · norm_num [wit2_four]
    · have c : Continuous fun x : ℝ => wit2 (4 * x) := (continuousOn_univ.1 wit2_level.1.cont).comp (by fun_prop)
      exact ((Complex.continuous_re.comp c).prodMk (Complex.continuous_im.comp c)).continuousOn
  injective' := fun x y h => by
    have hx : (0:ℝ) ≤ (AddCircle.equivIco 1 0 x : ℝ) ∧ (AddCircle.equivIco 1 0 x : ℝ) < 1 :=
      ⟨(AddCircle.equivIco 1 0 x).2.1, (AddCircle.equivIco 1 0 x).2.2.trans_eq (zero_add 1)⟩
    have hy : (0:ℝ) ≤ (AddCircle.equivIco 1 0 y : ℝ) ∧ (AddCircle.equivIco 1 0 y : ℝ) < 1 :=
      ⟨(AddCircle.equivIco 1 0 y).2.1, (AddCircle.equivIco 1 0 y).2.2.trans_eq (zero_add 1)⟩
    have h2 : wit2 (4 * (AddCircle.equivIco 1 0 x : ℝ)) = wit2 (4 * (AddCircle.equivIco 1 0 y : ℝ)) := by
      have := Prod.ext_iff.1 h
      exact Complex.ext this.1 this.2
    refine (AddCircle.equivIco 1 0).injective (Subtype.ext ?_)
    rcases wit2_inj ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ h2 with h | h | h
    · linarith
    · linarith [h.2, hy.2]
    · linarith [h.1, hx.2]

/-- All hypotheses of `jordan_packet` hold for the curve `witCurve2`, the centre `x = 0`, the arc `√u e^{iu}`,
`10 ≤ u ≤ 10 + 20 π`, `K = 0`, `C = 1`, `p = 2 π`, the packet of the first two turns, and `X = 40`. -/
theorem witness_jordan : let Λ := farc 10 (20 * Real.pi)
    let θ := fun t : ℝ => (10:ℝ) + t * (20 * Real.pi)
    Increasing (2 * Real.pi * 0) Λ θ ∧ InjOn Λ (Icc 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, ((Λ t + 0).re, (Λ t + 0).im) ∈ range witCurve2.toFun) ∧ θ 0 ≤ 10 ∧
    (10:ℝ) + 2 * Real.pi * (2:ℕ) < θ 1 ∧ Packet (Fm Λ θ) 10 (2 * Real.pi) 1 2 ∧ 1.6 * Fm Λ θ (10 + 2 * Real.pi * (2:ℕ)) ≤ 40 ∧
    40 ≤ Fm Λ θ (θ 1 - 2 * Real.pi * 0) := by
  intro Λ θ
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have a0 : (0:ℝ) < 10 := by norm_num
  have D0 : 0 < 20 * Real.pi := by positivity
  have F : ∀ u ∈ Icc (10:ℝ) (10 + 20 * Real.pi), Fm Λ θ u = u := fun u hu => farc_F a0 D0 hu
  refine ⟨by rw [mul_zero]; exact farc_increasing a0 D0, farc_inj a0 D0, fun t ht => ?_, by simp [θ], ?_, farc_packet a0 D0 le_rfl ?_, ?_, ?_⟩
  · have e : Λ t = wit2 t := by
      obtain ⟨h1, h2⟩ := wl_first ht
      have h3 : wh t = 0 := by
        have : Real.pi * wh t = 0 := by unfold wl at h1; linarith
        exact (mul_eq_zero.1 this).resolve_left Real.pi_ne_zero
      have h4 : wr2 t = 10 + t * (20 * Real.pi) := by unfold wr2; rw [h2]; ring
      simp only [Λ, farc, arm, wit2, h3, h4, one_mul, mul_zero, add_zero]
    rw [add_zero, e]
    rcases ht.2.eq_or_lt with h | h
    all_goals
      refine ⟨((t / 4 : ℝ) : AddCircle (1:ℝ)), ?_⟩
      change AddCircle.liftIco (1:ℝ) 0 (fun x => ((wit2 (4 * x)).re, (wit2 (4 * x)).im)) _ = _
      rw [AddCircle.liftIco_coe_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  · simp only [θ]; push_cast; linarith
  · push_cast; linarith
  · push_cast; rw [F _ ⟨by linarith, by linarith⟩]; linarith
  · have e : θ 1 - 2 * Real.pi * 0 = 10 + 20 * Real.pi := by simp only [θ]; ring
    rw [e, F _ ⟨by linarith, le_rfl⟩]; linarith

example (hB : BrouwerBox 4) : ∃ n : ℕ, InscribesSquare (range witCurve2.toFun) ∨
    ((2:ℕ):ℝ) ≤ max (2 * 10 ^ 5 * (0 + 1) * 1 * Hc (Fm (farc 10 (20 * Real.pi)) (fun t => 10 + t * (20 * Real.pi))) 10 (2 * Real.pi) 1 2)
      (110 * Hc (Fm (farc 10 (20 * Real.pi)) (fun t => 10 + t * (20 * Real.pi))) 10 (2 * Real.pi) 1 2 * (n + 1)) := by
  obtain ⟨n, hn⟩ := jordan_packet hB witCurve2 (X := 40) (by norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := witness_jordan
  exact ⟨n, hn 0 1 (2 * Real.pi) 10 2 _ _ 0 le_rfl le_rfl (by positivity) h1 h2 h3 h4 h5 h6 h7 h8⟩

end InscribedSquare.SlowGrowth

#print axioms InscribedSquare.SlowGrowth.exists_over
#print axioms InscribedSquare.SlowGrowth.one_sign
#print axioms InscribedSquare.SlowGrowth.one_sign'
#print axioms InscribedSquare.SlowGrowth.growth
#print axioms InscribedSquare.SlowGrowth.increasing_graph
#print axioms InscribedSquare.SlowGrowth.slow_growth
#print axioms InscribedSquare.SlowGrowth.packet_slow
#print axioms InscribedSquare.SlowGrowth.few_pieces
#print axioms InscribedSquare.SlowGrowth.few_turns
#print axioms InscribedSquare.SlowGrowth.jordan_packet
#print axioms InscribedSquare.SlowGrowth.jordan_packet_uniform
#print axioms InscribedSquare.SlowGrowth.farc_no_square
#print axioms InscribedSquare.SlowGrowth.witness_slow_growth
#print axioms InscribedSquare.SlowGrowth.witness_packet
#print axioms InscribedSquare.SlowGrowth.witness_jordan
