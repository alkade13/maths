module

public import TrimCurve
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Trimming Theorem (Theorem 16.5), final form

`trimming`: a Jordan curve with coils `coil (T k)` in disjoint discs that shrink to a point, whose forbidden angles
`Φ_k(η)` never fill the circle, and which has finite length outside the discs `B(p_k, 2R_k)`, inscribes a square.
The only hypothesis that is not proved here is `RectifiableToeplitz`, Toeplitz's conjecture for curves of finite length
(the theorem of Asano and Ike).

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace InscribedSquare

/-- Toeplitz's conjecture for rectifiable Jordan curves: finite one-dimensional Hausdorff measure. -/
def RectifiableToeplitz : Prop :=
  ∀ γ : JordanCurve, μH[1] (range γ.toFun) < ⊤ → InscribesSquare (range γ.toFun)

namespace Trim

open Coil

/-! ### Length -/

/-- `sim p R α` is Lipschitz with constant `2R` for the maximum metric. -/
theorem sim_lipschitz (p : Plane) {R : ℝ} (hR : 0 ≤ R) (α : ℝ) : LipschitzWith (2 * R).toNNReal (sim p R α) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hc : (((2 * R).toNNReal : NNReal) : ℝ) = 2 * R := coe_toNNReal _ (by linarith)
  rw [hc, Prod.dist_eq, Prod.dist_eq]
  set M := max (dist z.1 w.1) (dist z.2 w.2) with hM
  have h1 : |z.1 - w.1| ≤ M := le_max_left _ _
  have h2 : |z.2 - w.2| ≤ M := le_max_right _ _
  have c := abs_cos_le_one α
  have s := abs_sin_le_one α
  have M0 : 0 ≤ M := (abs_nonneg _).trans h1
  have b : ∀ a x : ℝ, |a| ≤ 1 → |x| ≤ M → |a * x| ≤ M := by
    intro a x ha hx
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg x]
  apply max_le
  · have e : (sim p R α z).1 - (sim p R α w).1 = R * (cos α * (z.1 - w.1) - sin α * (z.2 - w.2)) := by
      simp only [sim]; ring
    rw [Real.dist_eq, e, abs_mul, abs_of_nonneg hR]
    have := abs_sub (cos α * (z.1 - w.1)) (sin α * (z.2 - w.2))
    have := b _ _ c h1
    have := b _ _ s h2
    nlinarith
  · have e : (sim p R α z).2 - (sim p R α w).2 = R * (sin α * (z.1 - w.1) + cos α * (z.2 - w.2)) := by
      simp only [sim]; ring
    rw [Real.dist_eq, e, abs_mul, abs_of_nonneg hR]
    have := abs_add_le (sin α * (z.1 - w.1)) (cos α * (z.2 - w.2))
    have := b _ _ s h1
    have := b _ _ c h2
    nlinarith

/-- A Lipschitz image of a bounded interval has finite length. -/
theorem image_finite {f : ℝ → Plane} (hf : ContDiff ℝ 1 f) (a b : ℝ) : μH[1] (f '' Icc a b) < ⊤ := by
  obtain ⟨K, hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc a b))
  refine (hK.hausdorffMeasure_image_le zero_le_one).trans_lt ?_
  rw [hausdorffMeasure_real]
  exact ENNReal.mul_lt_top (by simp) (by simp)

theorem contDiff_d : ContDiff ℝ 1 d := by
  have : d = fun t => exp (-(log 100 * exp (log 2 * t))) := by
    funext t; rw [d_eq_exp, rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [this]; fun_prop

/-- Coils of bounded length `t ≤ M` have, inside the disc of radius `2`, uniformly bounded length. -/
theorem coil_length (M : ℝ) : ∃ C : ENNReal, C < ⊤ ∧
    ∀ t, 0 < t → t ≤ M → μH[1] (coil t ∩ {z | z.1 ^ 2 + z.2 ^ 2 ≤ 4}) ≤ C := by
  have hr : ContDiff ℝ 1 fun t => √(1 + d t) :=
    (contDiff_const.add contDiff_d).sqrt fun t => by have := d_pos t; positivity
  have hA : ContDiff ℝ 1 fun t => pt (d t) t := (hr.mul contDiff_cos).prodMk (hr.mul contDiff_sin)
  have hB : ContDiff ℝ 1 fun t => ((-(pt (d t) t).1, -(pt (d t) t).2) : Plane) :=
    (contDiff_fst.comp hA).neg.prodMk (contDiff_snd.comp hA).neg
  have hX : ContDiff ℝ 1 fun x : ℝ => ((x, 0) : Plane) := contDiff_id.prodMk contDiff_const
  set C₁ := μH[1] ((fun x : ℝ => ((x, 0) : Plane)) '' Icc (-2) 2)
  set C₂ := μH[1] ((fun t => pt (d t) t) '' Icc 0 M)
  set C₃ := μH[1] ((fun t => ((-(pt (d t) t).1, -(pt (d t) t).2) : Plane)) '' Icc 0 (M + π))
  refine ⟨C₁ + (C₂ + (C₃ + 2)), ?_, ?_⟩
  · have h1 : C₁ < ⊤ := image_finite hX _ _
    have h2 : C₂ < ⊤ := image_finite hA _ _
    have h3 : C₃ < ⊤ := image_finite hB _ _
    exact ENNReal.add_lt_top.2 ⟨h1, ENNReal.add_lt_top.2 ⟨h2, ENNReal.add_lt_top.2 ⟨h3, by simp⟩⟩⟩
  intro t ht htM
  -- the tip lies in a radial segment of length `1`
  set J : Set Plane := (fun s : ℝ => ((s * cos t, s * sin t) : Plane)) '' Icc 0 2 with hJ
  have hJ2 : μH[1] J ≤ 2 := by
    have hl : LipschitzWith 1 fun s : ℝ => ((s * cos t, s * sin t) : Plane) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one, one_mul, Prod.dist_eq]
      have e : ∀ c : ℝ, |c| ≤ 1 → dist (x * c) (y * c) ≤ dist x y := by
        intro c hc
        rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul]
        nlinarith [abs_nonneg (x - y)]
      exact max_le (e _ (abs_cos_le_one t)) (e _ (abs_sin_le_one t))
    refine (hl.lipschitzOnWith.hausdorffMeasure_image_le zero_le_one).trans ?_
    rw [hausdorffMeasure_real]; simp
  have hsub : coil t ∩ {z | z.1 ^ 2 + z.2 ^ 2 ≤ 4} ⊆ ((fun x : ℝ => ((x, 0) : Plane)) '' Icc (-2) 2) ∪
      (((fun t => pt (d t) t) '' Icc 0 M) ∪
        (((fun t => ((-(pt (d t) t).1, -(pt (d t) t).2) : Plane)) '' Icc 0 (M + π)) ∪ J)) := by
    rintro v ⟨⟨x, -, rfl⟩ | ⟨s, h0, h1, rfl⟩ | ⟨s, h0, h1, rfl⟩ | ⟨δ, h0, h1, rfl⟩, hv⟩
    · refine Or.inl ⟨x, ⟨?_, ?_⟩, rfl⟩ <;> · simp only [mem_ofPred_eq] at hv; nlinarith
    · exact Or.inr (Or.inl ⟨s, ⟨h0, h1.trans htM⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, ⟨h0, h1.trans (by linarith)⟩, rfl⟩))
    · have δ0 : 0 ≤ δ := (d_pos _).le.trans h0
      have := (sqrt_near δ0).2
      have := d_le ht.le
      exact Or.inr (Or.inr (Or.inr ⟨√(1 + δ), ⟨sqrt_nonneg _, by linarith⟩, rfl⟩))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  exact (measure_union_le _ _).trans (add_le_add_right hJ2 _)

variable {S : Set Plane} {p : ℕ → Plane} {R α T t : ℕ → ℝ} {D : ℕ → Set Plane} {η : ℝ}

/-- The trimmed set has finite length. -/
theorem trimmed_length (h : Coils S p R α T D) (ht : ∀ k, 0 < t k) {M : ℝ} (hM : ∀ k, t k ≤ M) (hR : Summable R)
    (hfin : μH[1] (S \ ⋃ k, {v | sqd v (p k) ≤ (2 * R k) ^ 2}) < ⊤) : μH[1] (trimmed S p R α t D) < ⊤ := by
  obtain ⟨C, hC, hCt⟩ := coil_length M
  have hsub : trimmed S p R α t D ⊆ (S \ ⋃ k, {v | sqd v (p k) ≤ (2 * R k) ^ 2}) ∪
      ⋃ k, sim (p k) (R k) (α k) '' (coil (t k) ∩ {z | z.1 ^ 2 + z.2 ^ 2 ≤ 4}) := by
    rintro v (⟨hv, hn⟩ | hv)
    · refine Or.inl ⟨hv, fun hc => hn ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hc
      exact mem_iUnion.2 ⟨k, h.big k v hk⟩
    · obtain ⟨k, ⟨z, hz, rfl⟩, hk⟩ := mem_iUnion.1 hv
      by_cases h4 : z.1 ^ 2 + z.2 ^ 2 ≤ 4
      · exact Or.inr (mem_iUnion.2 ⟨k, z, ⟨hz, h4⟩, rfl⟩)
      · -- outside the small disc only the rays are left
        have hz' : z ∈ coil (T k) := by
          rw [← range_path (ht k)] at hz
          obtain ⟨u, rfl⟩ := hz
          rcases path_cases (T k) u with e | e
          · rw [e, ← range_path (h.T_pos k)]; exact ⟨u, rfl⟩
          · exact absurd (e (t k) (ht k)) (by linarith)
        have hS : sim (p k) (R k) (α k) z ∈ S ∩ D k := by rw [h.eq]; exact ⟨⟨z, hz', rfl⟩, hk⟩
        refine Or.inl ⟨hS.1, fun hc => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hc
        by_cases e : j = k
        · subst e
          simp only [mem_ofPred_eq] at hj
          rw [sqd_sim_centre] at hj
          have := pow_pos (h.R_pos j) 2
          nlinarith
        · exact absurd hk (disjoint_left.1 (h.disj j k e) (h.big j _ hj))
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hfin, ?_⟩))
  refine (measure_iUnion_le _).trans_lt ?_
  have hk : ∀ k, μH[1] (sim (p k) (R k) (α k) '' (coil (t k) ∩ {z | z.1 ^ 2 + z.2 ^ 2 ≤ 4})) ≤
      ENNReal.ofReal (2 * R k) * C := by
    intro k
    refine ((sim_lipschitz (p k) (h.R_pos k).le (α k)).lipschitzOnWith.hausdorffMeasure_image_le zero_le_one).trans ?_
    rw [ENNReal.rpow_one]
    exact mul_le_mul_right (hCt _ (ht k) (hM k)) _
  refine (tsum_le_tsum hk).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (hR.mul_left 2).tsum_ofReal_lt_top hC

/-! ### The theorem -/

/-- **The Trimming Theorem** (Theorem 16.5).  Let `Γ` be a Jordan curve, `U` an open set and `x₀ ∈ U`, such that
* `Γ ∩ U` carries coils in disjoint closed sets `D k ⊆ U` that shrink to `x₀`, `D k ⊇ B(p k, 2 R k)`;
* `∑ R k < ∞`, and `Γ` has finite length outside `⋃ B(p k, 2 R k)`;
* (NR) no set of forbidden angles `Φ_k(η)` of the germ `Γ ∩ U` is the whole circle.

If curves of finite length inscribe squares, then `Γ` inscribes a square. -/
theorem trimming (hAI : RectifiableToeplitz) (Γ : JordanCurve) {U : Set Plane} (hU : IsOpen U) {x₀ : Plane}
    (hx : x₀ ∈ U) (h : Coils (range Γ.toFun ∩ U) p R α T D) (hD : ∀ k, IsClosed (D k)) (hDU : ∀ k, D k ⊆ U)
    (hshrink : ∀ ε > 0, ∀ᶠ k in atTop, ∀ v ∈ D k, dist v x₀ < ε) (hR : Summable R)
    (hfin : μH[1] (range Γ.toFun \ ⋃ k, {v | sqd v (p k) ≤ (2 * R k) ^ 2}) < ⊤) (hη : 0 < η)
    (hNR : ∀ k, ∃ φ : ℝ, ∀ m : ℤ, φ + m * (2 * π) ∉ Phi (range Γ.toFun ∩ U) (D k) (p k) (R k) η) :
    InscribesSquare (range Γ.toFun) := by
  by_contra hno
  have h' : Coils (range Γ.toFun) p R α T D := by
    refine ⟨h.R_pos, h.T_pos, h.disj, h.big, fun k => ?_⟩
    rw [← h.eq k, inter_assoc, inter_eq_right.2 (hDU k)]
  have hd : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ D k, ∀ y ∈ D k, dist x y < ε := by
    intro ε hε
    filter_upwards [hshrink (ε / 2) (half_pos hε)] with k hk x hx y hy
    calc dist x y ≤ dist x x₀ + dist y x₀ := dist_triangle_right _ _ _
      _ < ε := by linarith [hk x hx, hk y hy]
  obtain ⟨M, t, hadm, hM⟩ := exists_admissible (α := α) hη h.T_pos hNR
  obtain ⟨g, hg, hlim⟩ := trimmed_curves Γ h' (fun k => (hM k).1) hD hd
  -- the trimmed curves with only the coils `k ≥ n` changed
  set tn : ℕ → ℕ → ℝ := fun n k => if k < n then T k else t k with htn
  have adm : ∀ n, Admissible (range Γ.toFun ∩ U) p R α T D η (tn n) := by
    intro n k
    by_cases hk : k < n
    · exact Or.inl (by rw [htn]; simp [hk])
    · have : tn n k = t k := by rw [htn]; simp [hk]
      rw [this]; exact hadm k
  -- each has finite length, so it inscribes a square
  have sq : ∀ n, InscribesSquare (range (g n).toFun) := by
    intro n
    apply hAI
    rw [hg n]
    obtain ⟨M', hM'⟩ : ∃ M', ∀ k, tn n k ≤ M' := by
      refine ⟨max M (∑ k ∈ Finset.range n, T k), fun k => ?_⟩
      by_cases hk : k < n
      · have : tn n k = T k := by rw [htn]; simp [hk]
        rw [this]
        exact le_max_of_le_right (Finset.single_le_sum (fun i _ => (h.T_pos i).le) (Finset.mem_range.2 hk))
      · have : tn n k = t k := by rw [htn]; simp [hk]
        rw [this]; exact le_max_of_le_left (hM k).2
    refine trimmed_length h' (fun k => ?_) hM' hR hfin
    by_cases hk : k < n
    · have : tn n k = T k := by rw [htn]; simp [hk]
      exact lt_of_lt_of_eq (h.T_pos k) this.symm
    · have : tn n k = t k := by rw [htn]; simp [hk]
      exact lt_of_lt_of_eq (hM k).1 this.symm
  -- a ball in `U`; outside a smaller ball the late curves agree with `Γ`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx
  have hcol := squares_collapse Γ hno hlim (η := (ε / 4) ^ 2) (by positivity)
  obtain ⟨n, hn1, hn2⟩ := (hcol.and (eventually_forall_ge_atTop.2 (hshrink (ε / 4) (by positivity)))).exists
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨e, rfl⟩, hq⟩ := sq n
  have hside := hn1 a b c e hq
  have hside' := hn1 b c e a hq.rotate
  have hside'' := hn1 c e a b hq.rotate.rotate
  have hside₃ := hn1 e a b c hq.rotate.rotate.rotate
  -- the trimmed germ is the germ of the trimmed curve
  have inU : ∀ v ∈ range (g n).toFun, v ∈ U → v ∈ trimmed (range Γ.toFun ∩ U) p R α (tn n) D := by
    intro v hv hvU
    rw [hg n] at hv
    rcases hv with ⟨hv, hv'⟩ | hv
    · exact Or.inl ⟨⟨hv, hvU⟩, hv'⟩
    · exact Or.inr hv
  have old : ∀ v ∈ range (g n).toFun, ε / 4 ≤ dist v x₀ → v ∈ range Γ.toFun := by
    intro v hv hfar
    rw [hg n] at hv
    rcases hv with hv | hv
    · exact hv.1
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hv
      by_cases hkn : k < n
      · have e1 : tn n k = T k := by rw [htn]; simp [hkn]
        change v ∈ sim (p k) (R k) (α k) '' coil (tn n k) ∩ D k at hk
        rw [e1, ← h'.eq k] at hk
        exact hk.1
      · exact absurd (hn2 k (not_lt.1 hkn) v hk.2) (not_lt.2 hfar)
  have dist_lt : ∀ {v w : Plane}, sqd v w < (ε / 4) ^ 2 → dist v w < ε / 4 := by
    intro v w hvw
    unfold sqd at hvw
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (v.2 - w.2)]) (by positivity))
      (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (v.1 - w.1)]) (by positivity))
  by_cases hall : (g n).toFun a ∈ U ∧ (g n).toFun b ∈ U ∧ (g n).toFun c ∈ U ∧ (g n).toFun e ∈ U
  · obtain ⟨ua, ub, uc, ue⟩ := hall
    refine trimmed_square_free (U := univ) h (adm n) hη ?_ _ ⟨inU _ ⟨a, rfl⟩ ua, mem_univ _⟩ _
      ⟨inU _ ⟨b, rfl⟩ ub, mem_univ _⟩ _ ⟨inU _ ⟨c, rfl⟩ uc, mem_univ _⟩ _ ⟨inU _ ⟨e, rfl⟩ ue, mem_univ _⟩ hq
    rintro A ⟨⟨hA, -⟩, -⟩ B ⟨⟨hB, -⟩, -⟩ C ⟨⟨hC, -⟩, -⟩ E ⟨⟨hE, -⟩, -⟩ hq'
    exact hno ⟨A, hA, B, hB, C, hC, E, hE, hq'⟩
  · -- a vertex outside `U`: the square is small, so all of it is far from `x₀` and lies on `Γ`
    have far : ∀ {v : Plane}, v ∉ U → ε ≤ dist v x₀ := fun hv => by
      by_contra hc
      exact hv (hball (Metric.mem_ball.2 (not_le.1 hc)))
    have d1 := dist_lt hside
    have d2 := dist_lt hside'
    have d3 := dist_lt hside''
    have d4 := dist_lt hside₃
    have step : ∀ {v w : Plane}, dist v w < ε / 4 → dist v x₀ - ε / 4 ≤ dist w x₀ := by
      intro v w hvw
      linarith [dist_triangle v w x₀]
    have key : ∀ {A B C E : Plane}, dist A B < ε / 4 → dist B C < ε / 4 → dist C E < ε / 4 → A ∉ U →
        ε / 4 ≤ dist A x₀ ∧ ε / 4 ≤ dist B x₀ ∧ ε / 4 ≤ dist C x₀ ∧ ε / 4 ≤ dist E x₀ := by
      intro A B C E x1 x2 x3 hA
      have y0 := far hA
      have y1 := step x1
      have y2 := step x2
      have y3 := step x3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have all : ε / 4 ≤ dist ((g n).toFun a) x₀ ∧ ε / 4 ≤ dist ((g n).toFun b) x₀ ∧ ε / 4 ≤ dist ((g n).toFun c) x₀ ∧
        ε / 4 ≤ dist ((g n).toFun e) x₀ := by
      by_cases ua : (g n).toFun a ∈ U
      · by_cases ub : (g n).toFun b ∈ U
        · by_cases uc : (g n).toFun c ∈ U
          · have ue : (g n).toFun e ∉ U := fun ue => hall ⟨ua, ub, uc, ue⟩
            obtain ⟨x1, x2, x3, x4⟩ := key d4 d1 d2 ue
            exact ⟨x2, x3, x4, x1⟩
          · obtain ⟨x1, x2, x3, x4⟩ := key d3 d4 d1 uc
            exact ⟨x3, x4, x1, x2⟩
        · obtain ⟨x1, x2, x3, x4⟩ := key d2 d3 d4 ub
          exact ⟨x4, x1, x2, x3⟩
      · exact key d1 d2 d3 ua
    exact hno ⟨_, old _ ⟨a, rfl⟩ all.1, _, old _ ⟨b, rfl⟩ all.2.1, _, old _ ⟨c, rfl⟩ all.2.2.1, _,
      old _ ⟨e, rfl⟩ all.2.2.2, hq⟩

end Trim

end InscribedSquare
