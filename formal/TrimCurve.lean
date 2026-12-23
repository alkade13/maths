module

public import Trimming
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Order.Monotone.Union
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Shortening coils inside a Jordan curve (Theorem 16.5, curve level)

* `glue`: replacing countably many disjoint arcs of a Jordan curve inside disjoint shrinking sets, with the same ends,
  gives Jordan curves that converge uniformly to the original one.
* `path`, `range_path`, `path_injective`, `path_proper`: the coil is an embedded line.
* `replace_arc`: the arc of a Jordan curve that carries a coil can be replaced by a coil of any other length.
* `trimmed_curves`: the trimmed sets are Jordan curves, and they converge uniformly to the original curve.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Real Set Filter Topology

namespace InscribedSquare.Trim

open Coil

/-! ### Replacing countably many arcs of a Jordan curve -/

section glue

variable {I : ℕ → Set InscribedSquare.T} {D : ℕ → Set Plane} {h : ℕ → InscribedSquare.T → Plane}

open Classical in
/-- `γ` with `h (n+j)` on `I (n+j)` for `j < m`. -/
noncomputable def stageG (γ : InscribedSquare.T → Plane) (I : ℕ → Set InscribedSquare.T)
    (h : ℕ → InscribedSquare.T → Plane) (n : ℕ) : ℕ → InscribedSquare.T → Plane
  | 0 => γ
  | m + 1 => (I (n + m)).piecewise (h (n + m)) (stageG γ I h n m)

open Classical in
/-- `γ` with `h k` on `I k` for all `k ≥ n`. -/
noncomputable def glued (γ : InscribedSquare.T → Plane) (I : ℕ → Set InscribedSquare.T)
    (h : ℕ → InscribedSquare.T → Plane) (n : ℕ) (t : InscribedSquare.T) : Plane :=
  if H : ∃ k, n ≤ k ∧ t ∈ I k then h H.choose t else γ t

variable {γ : InscribedSquare.T → Plane}

theorem glued_off {n : ℕ} {t : InscribedSquare.T} (ht : ∀ k, n ≤ k → t ∉ I k) : glued γ I h n t = γ t := by
  unfold glued
  rw [dite_eq_right]
  rintro ⟨k, h1, h2⟩
  exact ht k h1 h2

theorem glued_on (hI : ∀ i j t, t ∈ I i → t ∈ I j → i = j) {n k : ℕ} (hk : n ≤ k) {t : InscribedSquare.T}
    (ht : t ∈ I k) : glued γ I h n t = h k t := by
  have H : ∃ k, n ≤ k ∧ t ∈ I k := ⟨k, hk, ht⟩
  unfold glued
  rw [dite_eq_left H, hI _ _ t H.choose_spec.2 ht]

open Classical in
theorem stage_off {n m : ℕ} {t : InscribedSquare.T} (ht : ∀ j < m, t ∉ I (n + j)) : stageG γ I h n m t = γ t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stageG]
    rw [piecewise_eq_of_notMem _ _ _ (ht m (Nat.lt_succ_self m))]
    exact ih fun j hj => ht j (hj.trans (Nat.lt_succ_self m))

open Classical in
theorem stage_on (hI : ∀ i j t, t ∈ I i → t ∈ I j → i = j) {n m j : ℕ} (hj : j < m) {t : InscribedSquare.T}
    (ht : t ∈ I (n + j)) : stageG γ I h n m t = h (n + j) t := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    simp only [stageG]
    by_cases e : j = m
    · subst e; rw [piecewise_eq_of_mem _ _ _ ht]
    · rw [piecewise_eq_of_notMem _ _ _ fun h' => e (by have := hI _ _ t ht h'; omega)]
      exact ih (by omega)

open Classical in
theorem stage_continuous (hγ : Continuous γ) (hI : ∀ i j t, t ∈ I i → t ∈ I j → i = j) (hcl : ∀ k, IsClosed (I k))
    (hc : ∀ k, ContinuousOn (h k) (I k)) (hf : ∀ k, ∀ t ∈ frontier (I k), h k t = γ t) (n m : ℕ) :
    Continuous (stageG γ I h n m) := by
  induction m with
  | zero => exact hγ
  | succ m ih =>
    simp only [stageG]
    refine continuous_piecewise (fun t ht => ?_) ?_ ih.continuousOn
    · rw [hf _ t ht, stage_off]
      intro j hj hj'
      have := hI _ _ t hj' ((hcl (n + m)).frontier_subset ht)
      omega
    · rw [(hcl _).closure_eq]; exact hc _

/-- **Replacing arcs.**  Let `D k` be disjoint sets with diameters tending to `0`, `I k = γ⁻¹(D k)`, and let `h k` be
an arc in `D k` with the same ends as `γ | I k`.  Then the curves with all arcs `k ≥ n` replaced are Jordan curves, and
they converge uniformly to `γ`.  So shortening coils in disjoint discs never destroys injectivity. -/
theorem glue (γ : JordanCurve) (hD : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (hI : ∀ k t, t ∈ I k ↔ γ.toFun t ∈ D k)
    (hcl : ∀ k, IsClosed (I k)) (hc : ∀ k, ContinuousOn (h k) (I k)) (hinj : ∀ k, InjOn (h k) (I k))
    (hm : ∀ k, MapsTo (h k) (I k) (D k)) (hf : ∀ k, ∀ t ∈ frontier (I k), h k t = γ.toFun t)
    (hd : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ D k, ∀ y ∈ D k, dist x y < ε) :
    (∀ n, Continuous (glued γ.toFun I h n)) ∧ (∀ n, Function.Injective (glued γ.toFun I h n)) ∧
      TendstoUniformly (fun n => glued γ.toFun I h n) γ.toFun atTop := by
  have hu : ∀ i j t, t ∈ I i → t ∈ I j → i = j := by
    intro i j t h1 h2
    by_contra e
    exact disjoint_left.1 (hD i j e) ((hI i t).1 h1) ((hI j t).1 h2)
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · apply continuous_of_uniform_approx_of_continuous
    intro u hu'
    obtain ⟨ε, hε, hs⟩ := Metric.mem_uniformity_dist.1 hu'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd ε hε)
    refine ⟨stageG γ.toFun I h n N, stage_continuous γ.continuous' hu hcl hc hf n N, fun t => hs ?_⟩
    by_cases H : ∃ k, n ≤ k ∧ t ∈ I k
    · obtain ⟨k, hk, ht⟩ := H
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [glued_on hu hk ht]
      by_cases hj : j < N
      · rw [stage_on hu hj ht, dist_self]; exact hε
      · rw [stage_off fun i hi hi' => hj (by have := hu _ _ t hi' ht; omega)]
        exact hN _ (by omega) _ (hm _ ht) _ ((hI _ t).1 ht)
    · push Not at H
      rw [glued_off H, stage_off fun j _ => H _ (Nat.le_add_right n j), dist_self]; exact hε
  · have case : ∀ t, (∃ k, n ≤ k ∧ t ∈ I k) ∨ ∀ k, n ≤ k → t ∉ I k := by
      intro t
      by_cases H : ∃ k, n ≤ k ∧ t ∈ I k
      · exact Or.inl H
      · push Not at H; exact Or.inr H
    intro s t e
    rcases case s with ⟨k, hk, hs⟩ | hs <;> rcases case t with ⟨j, hj, ht⟩ | ht
    · rw [glued_on hu hk hs, glued_on hu hj ht] at e
      by_cases ekj : k = j
      · subst ekj; exact hinj k hs ht e
      · have h1 := hm k hs; have h2 := hm j ht
        rw [← e] at h2
        exact absurd h2 (disjoint_left.1 (hD k j ekj) h1)
    · rw [glued_on hu hk hs, glued_off ht] at e
      exact absurd ((hI k t).2 (e ▸ hm k hs)) (ht k hk)
    · rw [glued_off hs, glued_on hu hj ht] at e
      exact absurd ((hI j s).2 (e ▸ hm j ht)) (hs j hj)
    · rw [glued_off hs, glued_off ht] at e
      exact γ.injective' e
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd ε hε)
    refine eventually_atTop.2 ⟨N, fun n hn t => ?_⟩
    by_cases H : ∃ k, n ≤ k ∧ t ∈ I k
    · obtain ⟨k, hk, ht⟩ := H
      rw [glued_on hu hk ht]
      exact hN k (hn.trans hk) _ ((hI k t).1 ht) _ (hm k ht)
    · push Not at H
      rw [glued_off H, dist_self]; exact hε

end glue

/-! ### A parametrization of the coil -/

/-- `√1.01`, the end of the rays. -/
noncomputable def ρ₀ : ℝ := √(1 + d 0)

/-- The coil as a path: the right ray (`s ≤ 0`), arm `A` (`0 ≤ s ≤ 1`), the tip (`1 ≤ s ≤ 2`), arm `B` backwards
(`2 ≤ s ≤ 3`), the left ray (`s ≥ 3`). -/
noncomputable def path (T s : ℝ) : Plane :=
  if s ≤ 0 then (ρ₀ - s, 0) else if s ≤ 1 then pt (d (s * T)) (s * T) else
    if s ≤ 2 then pt ((2 - s) * d T + (s - 1) * d (T + π)) T else
      if s ≤ 3 then (-(pt (d ((3 - s) * (T + π))) ((3 - s) * (T + π))).1, -(pt (d ((3 - s) * (T + π))) ((3 - s) * (T + π))).2)
        else (-ρ₀ - (s - 3), 0)

theorem continuous_d : Continuous d := by
  have : d = fun t => exp (-(log 100 * exp (log 2 * t))) := by
    funext t; rw [d_eq_exp, rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [this]; fun_prop

theorem d_strict {s t : ℝ} (h : s < t) : d t < d s :=
  rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (rpow_lt_rpow_of_exponent_lt (by norm_num) h)

theorem continuous_path (T : ℝ) : Continuous (path T) := by
  have hd := continuous_d
  have hpt : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → Continuous fun s => pt (f s) (g s) := by
    intro f g hf hg; unfold pt; fun_prop
  have c3 : Continuous fun s : ℝ => pt (d ((3 - s) * (T + π))) ((3 - s) * (T + π)) :=
    hpt _ _ (hd.comp (by fun_prop)) (by fun_prop)
  unfold path
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (hpt _ _ (hd.comp (by fun_prop)) (by fun_prop)) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (hpt _ _ (by fun_prop) continuous_const) ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
        rintro s rfl
        norm_num [pt, ρ₀]
      · rintro s rfl
        norm_num [pt]
    · rintro s rfl
      norm_num
  · rintro s rfl
    norm_num [pt, ρ₀]

theorem ρ₀_sq : ρ₀ ^ 2 = 1 + d 0 := sq_sqrt (by linarith [d_pos 0])

theorem ρ₀_pos : 0 < ρ₀ := sqrt_pos.2 (by linarith [d_pos 0])

theorem pt_zero : pt (d 0) 0 = (ρ₀, 0) := by simp [pt, ρ₀]

section evaluation

variable {T s : ℝ}

theorem path_ray₁ (h : s ≤ 0) : path T s = (ρ₀ - s, 0) := by unfold path; rw [ite_eq_left h]

theorem path_A (h0 : 0 ≤ s) (h1 : s ≤ 1) : path T s = pt (d (s * T)) (s * T) := by
  unfold path
  split_ifs with h
  · have : s = 0 := le_antisymm h h0
    subst this; simp [pt_zero]
  · rfl

theorem path_tip (h1 : 1 ≤ s) (h2 : s ≤ 2) : path T s = pt ((2 - s) * d T + (s - 1) * d (T + π)) T := by
  unfold path
  split_ifs with h h'
  · linarith
  · have : s = 1 := le_antisymm h' h1
    subst this; norm_num
  · rfl

theorem path_B (h2 : 2 ≤ s) (h3 : s ≤ 3) : path T s =
    (-(pt (d ((3 - s) * (T + π))) ((3 - s) * (T + π))).1, -(pt (d ((3 - s) * (T + π))) ((3 - s) * (T + π))).2) := by
  unfold path
  split_ifs with h h' h''
  · linarith
  · linarith
  · have : s = 2 := le_antisymm h'' h2
    subst this; norm_num [pt]
  · rfl

theorem path_ray₂ (h3 : 3 ≤ s) : path T s = (-ρ₀ - (s - 3), 0) := by
  unfold path
  split_ifs with h h' h'' h'''
  · linarith
  · linarith
  · linarith
  · have : s = 3 := le_antisymm h''' h3
    subst this; norm_num [pt, ρ₀]
  · rfl

end evaluation

/-- `|v|² - 1`. -/
def nn (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2 - 1

theorem nn_pt {δ : ℝ} (h : 0 ≤ δ) (θ : ℝ) : nn (pt δ θ) = δ := by
  have q := sq_sqrt (show 0 ≤ 1 + δ by linarith)
  have e := sin_sq_add_cos_sq θ
  simp only [nn, pt, mul_pow, q]
  linear_combination (1 + δ) * e

theorem nn_neg (v : Plane) : nn (-v.1, -v.2) = nn v := by simp [nn]

theorem pt_injective_neg {δ a b : ℝ} (hδ : 0 ≤ δ) (h : pt δ a = (-(pt δ b).1, -(pt δ b).2)) : cos (b - a) = -1 := by
  have q : 0 < √(1 + δ) := sqrt_pos.2 (by linarith)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [pt] at h1 h2
  have h3 : cos a = -cos b := by
    have : √(1 + δ) * (cos a + cos b) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left q.ne']
  have h4 : sin a = -sin b := by
    have : √(1 + δ) * (sin a + sin b) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left q.ne']
  rw [cos_sub, h3, h4]
  linear_combination -(sin_sq_add_cos_sq b)

section injective

variable {T : ℝ}

theorem nn_ray₁ {s : ℝ} (h : s ≤ 0) : nn (path T s) = (ρ₀ - s) ^ 2 - 1 := by rw [path_ray₁ h]; simp [nn]

theorem nn_A {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : nn (path T s) = d (s * T) := by
  rw [path_A h0 h1, nn_pt (d_pos _).le]

theorem tip_pos {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : 0 < (2 - s) * d T + (s - 1) * d (T + π) := by
  have a := d_pos T
  have b := d_pos (T + π)
  rcases eq_or_lt_of_le h2 with rfl | h
  · norm_num; exact b
  · have : 0 ≤ (s - 1) * d (T + π) := mul_nonneg (by linarith) b.le
    have := mul_pos (sub_pos.2 h) a
    linarith

theorem nn_tip {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : nn (path T s) = (2 - s) * d T + (s - 1) * d (T + π) := by
  rw [path_tip h1 h2, nn_pt (tip_pos h1 h2).le]

theorem nn_B {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 3) : nn (path T s) = d ((3 - s) * (T + π)) := by
  rw [path_B h2 h3, nn_neg, nn_pt (d_pos _).le]

theorem nn_ray₂ {s : ℝ} (h : 3 ≤ s) : nn (path T s) = (ρ₀ + (s - 3)) ^ 2 - 1 := by
  rw [path_ray₂ h]; simp only [nn]; ring

theorem nn_anti (hT : 0 < T) : StrictAntiOn (fun s => nn (path T s)) (Iic 2) := by
  have a1 : StrictAntiOn (fun s => nn (path T s)) (Iic 0) := by
    intro s hs t ht hst
    simp only [mem_Iic] at hs ht
    simp only [nn_ray₁ hs, nn_ray₁ ht]
    have := ρ₀_pos
    nlinarith
  have a2 : StrictAntiOn (fun s => nn (path T s)) (Icc 0 1) := by
    intro s hs t ht hst
    simp only [nn_A hs.1 hs.2, nn_A ht.1 ht.2]
    exact d_strict (mul_lt_mul_of_pos_right hst hT)
  have a3 : StrictAntiOn (fun s => nn (path T s)) (Icc 1 2) := by
    intro s hs t ht hst
    simp only [nn_tip hs.1 hs.2, nn_tip ht.1 ht.2]
    have := d_strict (show T < T + π by linarith [pi_pos])
    nlinarith
  have b := a1.union a2 isGreatest_Iic (isLeast_Icc zero_le_one)
  rw [Iic_union_Icc_eq_Iic zero_le_one] at b
  have c := b.union a3 isGreatest_Iic (isLeast_Icc one_le_two)
  rwa [Iic_union_Icc_eq_Iic one_le_two] at c

theorem nn_mono (hT : 0 < T) : StrictMonoOn (fun s => nn (path T s)) (Ici 2) := by
  have a1 : StrictMonoOn (fun s => nn (path T s)) (Icc 2 3) := by
    intro s hs t ht hst
    simp only [nn_B hs.1 hs.2, nn_B ht.1 ht.2]
    exact d_strict (mul_lt_mul_of_pos_right (by linarith) (by linarith [pi_pos]))
  have a2 : StrictMonoOn (fun s => nn (path T s)) (Ici 3) := by
    intro s hs t ht hst
    simp only [mem_Ici] at hs ht
    simp only [nn_ray₂ hs, nn_ray₂ ht]
    have := ρ₀_pos
    nlinarith
  have b := a1.union a2 (isGreatest_Icc (by norm_num)) isLeast_Ici
  rwa [Icc_union_Ici_eq_Ici (by norm_num)] at b

theorem d_inj {s t : ℝ} (h : d s = d t) : s = t := by
  rcases lt_trichotomy s t with h' | h' | h'
  · exact absurd h (d_strict h').ne'
  · exact h'
  · exact absurd h (d_strict h').ne

theorem path_cross (hT : 0 < T) {s t : ℝ} (hs : s < 2) (ht : 2 < t) : path T s ≠ path T t := by
  intro h
  have hn : nn (path T s) = nn (path T t) := by rw [h]
  have r := ρ₀_pos
  have r2 := ρ₀_sq
  rcases le_total s 0 with s0 | s0
  · rcases le_total t 3 with t3 | t3
    · rw [nn_ray₁ s0, nn_B ht.le t3] at hn
      have h1 : d ((3 - t) * (T + π)) ≤ d 0 := d_anti (mul_nonneg (by linarith) (by linarith [pi_pos]))
      have h2 : s = 0 := by nlinarith
      subst h2
      have h3 : (3 - t) * (T + π) = 0 := d_inj (by nlinarith)
      rw [path_ray₁ le_rfl, path_B ht.le t3, h3, pt_zero] at h
      have := congrArg Prod.fst h
      dsimp only at this; linarith
    · rw [path_ray₁ s0, path_ray₂ t3] at h
      have := congrArg Prod.fst h
      dsimp only at this; linarith
  rcases le_total s 1 with s1 | s1
  · rcases le_total t 3 with t3 | t3
    · rw [nn_A s0 s1, nn_B ht.le t3] at hn
      have e := d_inj hn
      rw [path_A s0 s1, path_B ht.le t3, ← e] at h
      have := pt_injective_neg (d_pos _).le h
      rw [sub_self, cos_zero] at this; norm_num at this
    · rw [nn_A s0 s1, nn_ray₂ t3] at hn
      have h1 : d (s * T) ≤ d 0 := d_anti (mul_nonneg s0 hT.le)
      have h2 : t = 3 := by nlinarith
      subst h2
      have h3 : s * T = 0 := d_inj (by nlinarith)
      rw [path_A s0 s1, h3, pt_zero, path_ray₂ le_rfl] at h
      have := congrArg Prod.fst h
      dsimp only at this; linarith
  · have w : d (T + π) < d T := d_strict (by linarith [pi_pos])
    rcases le_total t 3 with t3 | t3
    · rw [path_tip s1 hs.le, path_B ht.le t3] at h
      rw [nn_tip s1 hs.le, nn_B ht.le t3] at hn
      rw [hn] at h
      have h1 := pt_injective_neg (d_pos _).le h
      set τ := (3 - t) * (T + π)
      have τ1 : T ≤ τ := by
        by_contra hc
        have := d_strict (not_le.1 hc)
        nlinarith
      have τ2 : τ < T + π := by
        by_contra hc
        have := d_anti (not_lt.1 hc)
        nlinarith
      have h2 : cos π < cos (τ - T) := cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith)
      rw [cos_pi, h1] at h2
      exact lt_irrefl _ h2
    · rw [nn_tip s1 hs.le, nn_ray₂ t3] at hn
      have h1 : d T < d 0 := d_strict hT
      nlinarith

theorem path_injective (hT : 0 < T) : Function.Injective (path T) := by
  intro s t h
  have hn : nn (path T s) = nn (path T t) := by rw [h]
  rcases le_or_gt s 2 with s2 | s2 <;> rcases le_or_gt t 2 with t2 | t2
  · exact (nn_anti hT).injOn s2 t2 hn
  · rcases eq_or_lt_of_le s2 with rfl | s2
    · exact (nn_mono hT).injOn (mem_Ici.2 le_rfl) t2.le hn
    · exact absurd h (path_cross hT s2 t2)
  · rcases eq_or_lt_of_le t2 with rfl | t2
    · exact (nn_mono hT).injOn s2.le (mem_Ici.2 le_rfl) hn
    · exact absurd h.symm (path_cross hT t2 s2)
  · exact (nn_mono hT).injOn s2.le t2.le hn

/-- **The coil is an embedded line**: `path T` is a parametrization of `coil T`. -/
theorem range_path (hT : 0 < T) : range (path T) = coil T := by
  have r := ρ₀_pos
  have r2 := ρ₀_sq
  rw [d_zero] at r2
  have hπ : 0 < T + π := by linarith [pi_pos]
  have w : d (T + π) < d T := d_strict (by linarith [pi_pos])
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with s0 | s0
    · rw [path_ray₁ s0]; exact Or.inl ⟨_, by nlinarith, rfl⟩
    rcases le_total s 1 with s1 | s1
    · rw [path_A s0 s1]; exact Or.inr (Or.inl ⟨_, mul_nonneg s0 hT.le, by nlinarith, rfl⟩)
    rcases le_total s 2 with s2 | s2
    · rw [path_tip s1 s2]; exact Or.inr (Or.inr (Or.inr ⟨_, by nlinarith, by nlinarith, rfl⟩))
    rcases le_total s 3 with s3 | s3
    · rw [path_B s2 s3]
      exact Or.inr (Or.inr (Or.inl ⟨_, mul_nonneg (by linarith) hπ.le, by nlinarith, rfl⟩))
    · rw [path_ray₂ s3]; exact Or.inl ⟨_, by nlinarith, rfl⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨t, h0, h1, rfl⟩ | ⟨t, h0, h1, rfl⟩ | ⟨δ, h0, h1, rfl⟩)
    · rcases le_total 0 x with x0 | x0
      · have : ρ₀ ≤ x := by nlinarith
        exact ⟨ρ₀ - x, by rw [path_ray₁ (by linarith)]; simp⟩
      · have : x ≤ -ρ₀ := by nlinarith
        exact ⟨3 - ρ₀ - x, by rw [path_ray₂ (by linarith)]; ring_nf⟩
    · refine ⟨t / T, ?_⟩
      rw [path_A (div_nonneg h0 hT.le) ((div_le_one hT).2 h1), div_mul_cancel₀ _ hT.ne']
    · have e1 : t / (T + π) ≤ 1 := (div_le_one hπ).2 h1
      have e2 : 0 ≤ t / (T + π) := div_nonneg h0 hπ.le
      refine ⟨3 - t / (T + π), ?_⟩
      rw [path_B (by linarith) (by linarith), sub_sub_cancel, div_mul_cancel₀ _ hπ.ne']
    · have w' : 0 < d T - d (T + π) := sub_pos.2 w
      have e1 : (d T - δ) / (d T - d (T + π)) ≤ 1 := (div_le_one w').2 (by linarith)
      have e2 : 0 ≤ (d T - δ) / (d T - d (T + π)) := div_nonneg (by linarith) w'.le
      refine ⟨1 + (d T - δ) / (d T - d (T + π)), ?_⟩
      rw [path_tip (by linarith) (by linarith)]
      congr 1
      field_simp
      ring

theorem path_proper (hT : 0 < T) : Topology.IsClosedEmbedding (path T) := by
  have hc := continuous_path T
  have ht : Tendsto (path T) (cocompact ℝ) (cocompact Plane) := by
    rw [← Metric.cobounded_eq_cocompact (α := Plane), ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun s : ℝ => ‖s‖ - 4) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono (fun s => ?_) h1
    have r := ρ₀_pos
    rcases le_total s 0 with s0 | s0
    · rw [path_ray₁ s0]
      refine le_trans ?_ (norm_fst_le (ρ₀ - s, (0:ℝ)))
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos s0, abs_of_nonneg (by linarith)]; linarith
    rcases le_total s 3 with s3 | s3
    · refine le_trans ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg s0]; linarith
    · rw [path_ray₂ s3]
      refine le_trans ?_ (norm_fst_le (-ρ₀ - (s - 3), (0:ℝ)))
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg s0, abs_of_nonpos (by linarith)]; linarith
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc (path_injective hT)
    (isProperMap_iff_tendsto_cocompact.2 ⟨hc, ht⟩).isClosedMap

end injective

/-! ### Shortened coils inside a Jordan curve -/

/-- The inverse of `sim p R α`. -/
noncomputable def simInv (p : Plane) (R α : ℝ) (v : Plane) : Plane :=
  ((cos α * (v.1 - p.1) + sin α * (v.2 - p.2)) / R, (cos α * (v.2 - p.2) - sin α * (v.1 - p.1)) / R)

theorem simInv_sim {p : Plane} {R α : ℝ} (hR : R ≠ 0) : Function.LeftInverse (simInv p R α) (sim p R α) := by
  intro z
  have hs := sin_sq_add_cos_sq α
  refine Prod.ext ?_ ?_ <;> simp only [simInv, sim]
  · have : cos α * (p.1 + R * (cos α * z.1 - sin α * z.2) - p.1) + sin α * (p.2 + R * (sin α * z.1 + cos α * z.2) - p.2) =
      R * ((sin α ^ 2 + cos α ^ 2) * z.1) := by ring
    rw [this, hs]; field_simp
  · have : cos α * (p.2 + R * (sin α * z.1 + cos α * z.2) - p.2) - sin α * (p.1 + R * (cos α * z.1 - sin α * z.2) - p.1) =
      R * ((sin α ^ 2 + cos α ^ 2) * z.2) := by ring
    rw [this, hs]; field_simp

theorem sim_embedding {p : Plane} {R α : ℝ} (hR : R ≠ 0) : IsEmbedding (sim p R α) :=
  (simInv_sim hR).isEmbedding (by unfold simInv; fun_prop) (by unfold sim; fun_prop)

/-- Coils of different lengths agree on the rays, and everything else lies in the disc of radius `√1.01`. -/
theorem path_cases (T u : ℝ) :
    (∀ t, path t u = path T u) ∨ ∀ t, 0 < t → (path t u).1 ^ 2 + (path t u).2 ^ 2 ≤ 101/100 := by
  rcases le_total u 0 with h0 | h0
  · exact Or.inl fun t => by rw [path_ray₁ h0, path_ray₁ h0]
  rcases le_total 3 u with h3 | h3
  · exact Or.inl fun t => by rw [path_ray₂ h3, path_ray₂ h3]
  refine Or.inr fun t ht => ?_
  have key : nn (path t u) ≤ 1/100 := by
    rcases le_total u 1 with h1 | h1
    · rw [nn_A h0 h1]; exact d_le (mul_nonneg h0 ht.le)
    rcases le_total u 2 with h2 | h2
    · rw [nn_tip h1 h2]
      have a := d_le ht.le
      have b := d_le (show 0 ≤ t + π by linarith [pi_pos])
      nlinarith
    · rw [nn_B h2 h3]; exact d_le (mul_nonneg (by linarith) (by linarith [pi_pos]))
  unfold nn at key; linarith

/-- The arc that replaces a coil by a coil of another length inside a Jordan curve. -/
theorem replace_arc (Γ : JordanCurve) {p : Plane} {R α T t : ℝ} (hR : 0 < R) (hT : 0 < T) (ht : 0 < t) {D : Set Plane}
    (hD : IsClosed D) (hbig : ∀ v, sqd v p ≤ (2 * R) ^ 2 → v ∈ D)
    (hcoil : range Γ.toFun ∩ D = sim p R α '' coil T ∩ D) :
    ∃ h : InscribedSquare.T → Plane, ContinuousOn h (Γ.toFun ⁻¹' D) ∧ InjOn h (Γ.toFun ⁻¹' D) ∧
      MapsTo h (Γ.toFun ⁻¹' D) D ∧ (∀ s ∈ frontier (Γ.toFun ⁻¹' D), h s = Γ.toFun s) ∧
      h '' (Γ.toFun ⁻¹' D) = sim p R α '' coil t ∩ D := by
  set f : ℝ → Plane := fun u => sim p R α (path T u) with hf
  have ef : IsEmbedding f := (sim_embedding hR.ne').comp (path_proper hT).isEmbedding
  set σ : Plane → ℝ := Function.invFun f with hσ
  have inv : ∀ u, σ (f u) = u := Function.leftInverse_invFun ef.injective
  have hmem : ∀ s ∈ Γ.toFun ⁻¹' D, f (σ (Γ.toFun s)) = Γ.toFun s := by
    intro s hs
    have : Γ.toFun s ∈ range Γ.toFun ∩ D := ⟨⟨s, rfl⟩, hs⟩
    rw [hcoil, ← range_path hT] at this
    obtain ⟨⟨_, ⟨u, rfl⟩, hu⟩, -⟩ := this
    change f u = _ at hu
    rw [← hu, inv]
  -- where the two coils may differ, both points are deep inside `D`
  have deep : ∀ u, (sim p R α (path t u) = f u) ∨
      (sqd (sim p R α (path t u)) p < (2 * R) ^ 2 ∧ sqd (f u) p < (2 * R) ^ 2) := by
    intro u
    rcases path_cases T u with h | h
    · exact Or.inl (by rw [h t])
    · refine Or.inr ⟨?_, ?_⟩
      · rw [sqd_sim_centre]; have := h t ht; nlinarith [pow_pos hR 2]
      · rw [hf]; dsimp only; rw [sqd_sim_centre]; have := h T hT; nlinarith [pow_pos hR 2]
  refine ⟨fun s => sim p R α (path t (σ (Γ.toFun s))), ?_, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun s => σ (Γ.toFun s)) (Γ.toFun ⁻¹' D) := by
      rw [ef.isInducing.continuousOn_iff]
      exact Γ.continuous'.continuousOn.congr hmem
    have : Continuous fun u => sim p R α (path t u) := (sim_embedding hR.ne').continuous.comp (continuous_path t)
    exact this.comp_continuousOn hc
  · intro s hs s' hs' e
    have e1 := path_injective ht (sim_injective hR.ne' e)
    have e2 := hmem s hs
    rw [e1, hmem s' hs'] at e2
    exact (Γ.injective' e2).symm
  · intro s hs
    rcases deep (σ (Γ.toFun s)) with h | h
    · change sim p R α (path t (σ (Γ.toFun s))) ∈ D
      rw [h, hmem s hs]; exact hs
    · exact hbig _ h.1.le
  · intro s hs
    have hs' : s ∈ Γ.toFun ⁻¹' D := (hD.preimage Γ.continuous').frontier_subset hs
    rcases deep (σ (Γ.toFun s)) with h | h
    · change sim p R α (path t (σ (Γ.toFun s))) = _
      rw [h, hmem s hs']
    · exfalso
      rw [hmem s hs'] at h
      have ho : IsOpen (Γ.toFun ⁻¹' {v | sqd v p < (2 * R) ^ 2}) := by
        refine IsOpen.preimage Γ.continuous' (isOpen_lt ?_ continuous_const)
        unfold sqd; fun_prop
      have : s ∈ interior (Γ.toFun ⁻¹' D) :=
        mem_interior.2 ⟨_, fun x hx => hbig _ (le_of_lt hx), ho, h.2⟩
      exact hs.2 this
  · apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨⟨_, range_path ht ▸ ⟨_, rfl⟩, rfl⟩, ?_⟩
      rcases deep (σ (Γ.toFun s)) with h | h
      · dsimp only; rw [h, hmem s hs]; exact hs
      · exact hbig _ h.1.le
    · rintro _ ⟨⟨z, hz, rfl⟩, hD'⟩
      rw [← range_path ht] at hz
      obtain ⟨u, rfl⟩ := hz
      have hu : f u ∈ D := by
        rcases deep u with h | h
        · rw [← h]; exact hD'
        · exact hbig _ h.2.le
      have : f u ∈ range Γ.toFun ∩ D := by
        rw [hcoil]; exact ⟨⟨_, range_path hT ▸ ⟨u, rfl⟩, rfl⟩, hu⟩
      obtain ⟨⟨s, hs⟩, -⟩ := this
      refine ⟨s, by rw [mem_preimage, hs]; exact hu, ?_⟩
      dsimp only
      rw [hs, inv]

/-- **Trimming, curve level.**  Shortening the coils `k ≥ n` of a Jordan curve gives a Jordan curve, and for
`n → ∞` these curves converge uniformly to the original one. -/
theorem trimmed_curves (Γ : JordanCurve) {p : ℕ → Plane} {R α T t : ℕ → ℝ} {D : ℕ → Set Plane}
    (h : Coils (range Γ.toFun) p R α T D) (ht : ∀ k, 0 < t k) (hD : ∀ k, IsClosed (D k))
    (hd : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ D k, ∀ y ∈ D k, dist x y < ε) :
    ∃ g : ℕ → JordanCurve, (∀ n, range (g n).toFun =
        trimmed (range Γ.toFun) p R α (fun k => if k < n then T k else t k) D) ∧
      TendstoUniformly (fun n => (g n).toFun) Γ.toFun atTop := by
  choose h' c1 c2 c3 c4 c5 using fun k => replace_arc Γ (h.R_pos k) (h.T_pos k) (ht k) (hD k) (h.big k) (h.eq k)
  obtain ⟨g1, g2, g3⟩ := glue (I := fun k => Γ.toFun ⁻¹' D k) (h := h') Γ h.disj (fun k t => Iff.rfl)
    (fun k => (hD k).preimage Γ.continuous') c1 c2 c3 c4 hd
  have hu : ∀ i j s, s ∈ Γ.toFun ⁻¹' D i → s ∈ Γ.toFun ⁻¹' D j → i = j := by
    intro i j s h1 h2
    by_contra e
    exact disjoint_left.1 (h.disj i j e) h1 h2
  refine ⟨fun n => ⟨_, g1 n, g2 n⟩, fun n => ?_, g3⟩
  dsimp only
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    by_cases H : ∃ k, n ≤ k ∧ s ∈ Γ.toFun ⁻¹' D k
    · obtain ⟨k, hk, hs⟩ := H
      rw [glued_on hu hk hs]
      have : h' k s ∈ h' k '' (Γ.toFun ⁻¹' D k) := ⟨s, hs, rfl⟩
      rw [c5 k] at this
      refine Or.inr (mem_iUnion.2 ⟨k, ?_⟩)
      dsimp only
      rwa [ite_eq_right (not_lt.2 hk)]
    · push Not at H
      rw [glued_off H]
      by_cases H' : ∃ k, Γ.toFun s ∈ D k
      · obtain ⟨k, hk⟩ := H'
        have hkn : k < n := by
          by_contra hc
          exact H k (not_lt.1 hc) hk
        refine Or.inr (mem_iUnion.2 ⟨k, ?_⟩)
        dsimp only
        rw [ite_eq_left hkn, ← h.eq k]
        exact ⟨⟨s, rfl⟩, hk⟩
      · push Not at H'
        exact Or.inl ⟨⟨s, rfl⟩, fun hc => by obtain ⟨k, hk⟩ := mem_iUnion.1 hc; exact H' k hk⟩
  · rintro v (⟨⟨s, rfl⟩, hv⟩ | hv)
    · exact ⟨s, glued_off fun k _ hk => hv (mem_iUnion.2 ⟨k, hk⟩)⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hv
      dsimp only at hk
      by_cases hkn : k < n
      · rw [ite_eq_left hkn, ← h.eq k] at hk
        obtain ⟨⟨s, rfl⟩, hs⟩ := hk
        exact ⟨s, glued_off fun j hj hj' => by have := hu _ _ s hj' hs; omega⟩
      · rw [ite_eq_right hkn, ← c5 k] at hk
        obtain ⟨s, hs, rfl⟩ := hk
        exact ⟨s, glued_on hu (not_lt.1 hkn) hs⟩

end InscribedSquare.Trim
