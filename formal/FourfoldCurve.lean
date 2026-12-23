module

public import FourfoldRing

/-!
# Thin rings around fourfold symmetric curves

`fourfold_ring`: let `Γ(θ) = e^{ρ(θ)} e^{iθ}` be a star-shaped closed curve with `ρ` of class `C¹` and `ρ(θ + π/2) = ρ(θ)`, so that
`iΓ = Γ`.  A path that passes slowly through a sufficiently thin ring around `Γ` contains the vertices of a square.  The
round case is `ring_inscribes`.  All squares inscribed in `Γ` near the centred ones are degenerate, so there is no transverse square to use.

Leray--Schauder continuation in dimension seven is an explicit hypothesis.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare.Tube

open Spiral
open Complex (I)

/-- The logarithm near `1`. -/
theorem log_near {z : ℂ} (hz : ‖z‖ ≤ 1 / 20) :
    ‖Complex.log (1 + z) - z‖ ≤ 4 * ‖z‖ ^ 2 ∧ |(Complex.log (1 + z)).im| ≤ 1 / 10 ∧ 1 + z ∈ Complex.slitPlane := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have him := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have h1 : (1 + z).re = 1 + z.re := by simp
  have h2 : (1 + z).im = z.im := by simp
  have hslit : 1 + z ∈ Complex.slitPlane := Or.inl (by rw [h1]; linarith)
  have hne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have harg : |(Complex.log (1 + z)).im| ≤ 1 / 10 := by
    rw [Complex.log_im]
    exact arg_small (by rw [h1]; linarith) (by rw [h2]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨?_, harg, hslit⟩
  set w := Complex.log (1 + z) with hw
  have hexp : Complex.exp w = 1 + z := Complex.exp_log hne
  have hn1 : ‖1 + z‖ ≤ 21 / 20 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hn2 : 19 / 20 ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1:ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have hre' : |w.re| ≤ 1 / 10 := by
    rw [hw, Complex.log_re, abs_le]
    constructor
    · have := Real.one_sub_inv_le_log_of_pos (show 0 < ‖1 + z‖ by linarith)
      have h3 : ‖1 + z‖⁻¹ ≤ 20 / 19 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    · linarith [Real.log_le_sub_one_of_pos (show 0 < ‖1 + z‖ by linarith)]
  have hwn : ‖w‖ ≤ 1 / 5 := (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)
  have h4 : ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le (by linarith)
  have h5 : Complex.exp w - 1 - w = -(w - z) := by rw [hexp]; ring
  rw [h5, norm_neg] at h4
  have h6 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
  have h7 : ‖w‖ ≤ 2 * ‖z‖ := by nlinarith [norm_nonneg w]
  nlinarith [norm_nonneg w, norm_nonneg z]

/-- A periodic function with continuous derivative is differentiable uniformly. -/
theorem uniform_deriv {ρ ρ' : ℝ → ℝ} (hd : ∀ t, HasDerivAt ρ (ρ' t) t) (hc : Continuous ρ') {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic ρ' p) {η : ℝ} (hη : 0 < η) :
    (∃ M, 0 ≤ M ∧ ∀ t, |ρ' t| ≤ M) ∧ ∃ α > 0, ∀ t h, |h| ≤ α → |ρ (t + h) - ρ t - ρ' t * h| ≤ η * |h| := by
  constructor
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := p)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, hp.le⟩), fun t => ?_⟩
    obtain ⟨y, hy, hyt⟩ := hper.exists_mem_Ico₀ hp t
    rw [hyt]; exact hM y ⟨hy.1, hy.2.le⟩
  · obtain ⟨α, hα, h1⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := -(p + 1)) (b := 2 * p + 1)).uniformContinuousOn_of_continuous hc.continuousOn) η hη
    have huc : ∀ x y, |x - y| < min α 1 → |ρ' x - ρ' y| < η := fun x y hxy => by
      obtain ⟨n, hn⟩ : ∃ n : ℤ, x - n * p ∈ Ico (0:ℝ) p := by
        refine ⟨⌊x / p⌋, ?_, ?_⟩
        · have := (le_div_iff₀ hp).1 (Int.floor_le (x / p)); linarith
        · have := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one (x / p)); linarith
      have e1 : ρ' (x - n * p) = ρ' x := hper.sub_int_mul_eq n
      have e2 : ρ' (y - n * p) = ρ' y := hper.sub_int_mul_eq n
      have h2 := abs_lt.1 (hxy.trans_le (min_le_right _ _))
      rw [← e1, ← e2]
      refine h1 _ ⟨by linarith [hn.1], by linarith [hn.2]⟩ _ ⟨by linarith [hn.1], by linarith [hn.2]⟩ ?_
      rw [Real.dist_eq, show x - n * p - (y - n * p) = x - y by ring]
      exact hxy.trans_le (min_le_left _ _)
    refine ⟨min α 1 / 2, by positivity, fun t h hh => ?_⟩
    have hm : 0 < min α 1 := by positivity
    have key := (convex_uIcc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => ρ x - ρ' t * x)
      (f' := fun x => ρ' x - ρ' t) (C := η)
      (fun x _ => (((hd x).fun_sub ((hasDerivAt_id' x).const_mul (ρ' t))).congr_deriv (by rw [mul_one])).hasDerivWithinAt)
      (fun x hx => by
        refine (huc x t ?_).le
        have h3 : |x - t| ≤ |h| := by
          have := abs_sub_left_of_mem_uIcc hx
          simpa using this
        linarith) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
    have e : ρ (t + h) - ρ' t * (t + h) - (ρ t - ρ' t * t) = ρ (t + h) - ρ t - ρ' t * h := by ring
    rwa [e, add_sub_cancel_left] at key

/-- The point at angle `θ` on the curve `e^σ Γ`, `Γ(θ) = e^{ρ(θ)} e^{iθ}`. -/
noncomputable def pt (ρ : ℝ → ℝ) (θ σ : ℝ) : Plane := polar (Real.exp (σ + ρ θ)) θ

/-- `i^{-k}`. -/
noncomputable def rot : Fin 4 → ℂ := ![1, -I, -1, I]

theorem norm_rot (k : Fin 4) : ‖rot k‖ = 1 := by fin_cases k <;> simp [rot]

/-- The displacement of the centre in units of the half-diagonal, for given levels. -/
noncomputable def om (ρ' : ℝ → ℝ) (φ : ℝ) (x : ℝ × ℝ × ℝ) : ℂ :=
  (((x.1 - x.2.2) / 2 : ℝ) + ((x.2.1 - (x.1 + x.2.2) / 2 : ℝ) : ℂ) * I) / (1 + (ρ' φ : ℂ) * I)

theorem den_norm (r : ℝ) : 1 ≤ ‖1 + (r : ℂ) * I‖ := by
  have := Complex.abs_re_le_norm (1 + (r : ℂ) * I)
  simpa using this

theorem den_ne (r : ℝ) : 1 + (r : ℂ) * I ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (den_norm r))

theorem om_norm (ρ' : ℝ → ℝ) (φ : ℝ) (x : ℝ × ℝ × ℝ) : ‖om ρ' φ x‖ ≤ 3 * ‖x‖ := by
  obtain ⟨h1, h2, h3⟩ := le_norm3 x
  rw [abs_le] at h1 h2 h3
  unfold om
  rw [norm_div, div_le_iff₀ (one_pos.trans_le (den_norm _))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 : |(x.1 - x.2.2) / 2| ≤ ‖x‖ := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |x.2.1 - (x.1 + x.2.2) / 2| ≤ 2 * ‖x‖ := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [den_norm (ρ' φ), norm_nonneg x]

/-- The levels of the four vertices to first order. -/
theorem om_lin (ρ' : ℝ → ℝ) (φ : ℝ) (x : ℝ × ℝ × ℝ) (k : Fin 4) :
    (rot k * om ρ' φ x).re - ρ' φ * (rot k * om ρ' φ x).im =
      (rot k * (((x.1 - x.2.2) / 2 : ℝ) + ((x.2.1 - (x.1 + x.2.2) / 2 : ℝ) : ℂ) * I)).re := by
  have h : (1 + (ρ' φ : ℂ) * I) * om ρ' φ x = ((x.1 - x.2.2) / 2 : ℝ) + ((x.2.1 - (x.1 + x.2.2) / 2 : ℝ) : ℂ) * I :=
    mul_div_cancel₀ _ (den_ne _)
  rw [← h]
  have : rot k * ((1 + (ρ' φ : ℂ) * I) * om ρ' φ x) = (1 + (ρ' φ : ℂ) * I) * (rot k * om ρ' φ x) := by ring
  rw [this]
  simp [Complex.mul_re]

/-- Angle and logarithmic radius of the vertices. -/
noncomputable def lg (ρ' : ℝ → ℝ) (k : Fin 4) (φ : ℝ) (x : ℝ × ℝ × ℝ) : ℂ := Complex.log (1 + rot k * om ρ' φ x)

/-- The squares near the centred squares of a fourfold symmetric curve. -/
theorem exists_family {ρ ρ' : ℝ → ℝ} (hd : ∀ t, HasDerivAt ρ (ρ' t) t) (hc : Continuous ρ') {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic ρ' p) :
    ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ T : Family s (1/40) 1 1, (∀ k φ x, T.A k φ x = (lg ρ' k φ x).im) ∧
      ∀ k φ x, T.L k φ x = (x.1 + x.2.2) / 2 + (lg ρ' k φ x).re - (ρ (φ + (lg ρ' k φ x).im) - ρ φ) := by
  obtain ⟨⟨M, hM0, hM⟩, α, hα, hlin⟩ := uniform_deriv hd hc hp hper (η := 1/480) (by norm_num)
  refine ⟨min (1 / (5760 * (1 + M))) (α / 12), by positivity, fun s hs hss => ?_⟩
  have s1 : s * (5760 * (1 + M)) ≤ 1 := by
    have := hss.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have s2 : 12 * s ≤ α := by have := hss.trans (min_le_right _ _); linarith
  have hω : ∀ k φ, ∀ x ∈ box (2 * s), ‖rot k * om ρ' φ x‖ ≤ 3 * ‖x‖ ∧ ‖rot k * om ρ' φ x‖ ≤ 6 * s := fun k φ x hx => by
    have h1 := om_norm ρ' φ x; have h2 := norm3 hx
    rw [norm_mul, norm_rot, one_mul]; exact ⟨h1, by linarith⟩
  have h6s : 6 * s ≤ 1 / 20 := by nlinarith
  have hlg : ∀ k φ, ∀ x ∈ box (2 * s), ‖lg ρ' k φ x - rot k * om ρ' φ x‖ ≤ 4 * ‖rot k * om ρ' φ x‖ ^ 2 ∧
      |(lg ρ' k φ x).im| ≤ 1 / 10 ∧ 1 + rot k * om ρ' φ x ∈ Complex.slitPlane := fun k φ x hx =>
    log_near ((hω k φ x hx).2.trans h6s)
  have cρ : Continuous ρ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have com : Continuous fun q : ℝ × (ℝ × ℝ × ℝ) => om ρ' q.1 q.2 := by
    unfold om
    refine Continuous.div (by fun_prop) (by fun_prop) fun q => den_ne _
  have clg : ∀ k, ContinuousOn (fun q : ℝ × (ℝ × ℝ × ℝ) => lg ρ' k q.1 q.2) (univ ×ˢ box (2 * s)) := fun k =>
    ContinuousOn.clog (by fun_prop) fun q hq => (hlg k q.1 q.2 hq.2).2.2
  have cim : ∀ k, ContinuousOn (fun q : ℝ × (ℝ × ℝ × ℝ) => (lg ρ' k q.1 q.2).im) (univ ×ˢ box (2 * s)) := fun k =>
    Complex.continuous_im.comp_continuousOn (clg k)
  have cre : ∀ k, ContinuousOn (fun q : ℝ × (ℝ × ℝ × ℝ) => (lg ρ' k q.1 q.2).re) (univ ×ˢ box (2 * s)) := fun k =>
    Complex.continuous_re.comp_continuousOn (clg k)
  -- first order expansion of the levels
  have main : ∀ k φ, ∀ x ∈ box (2 * s), |((x.1 + x.2.2) / 2 + (lg ρ' k φ x).re - (ρ (φ + (lg ρ' k φ x).im) - ρ φ)) -
      ((x.1 + x.2.2) / 2 + (rot k * (((x.1 - x.2.2) / 2 : ℝ) + ((x.2.1 - (x.1 + x.2.2) / 2 : ℝ) : ℂ) * I)).re)| ≤
      1 / 40 * ‖x‖ := by
    intro k φ x hx
    obtain ⟨h1, h2⟩ := hω k φ x hx
    obtain ⟨h3, -, -⟩ := hlg k φ x hx
    rw [← om_lin ρ' φ x k]
    set z := rot k * om ρ' φ x
    set w := lg ρ' k φ x
    have r1 := (Complex.abs_re_le_norm (w - z)).trans h3
    have r2 := (Complex.abs_im_le_norm (w - z)).trans h3
    rw [Complex.sub_re] at r1; rw [Complex.sub_im] at r2
    have z0 := norm_nonneg z
    have hz2 : 4 * ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith
    have r3 : |w.im| ≤ 2 * ‖z‖ := by
      have := abs_le.1 (Complex.abs_im_le_norm z); have := abs_le.1 r2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have r4 := hlin φ w.im (r3.trans (by linarith))
    have r5 : |ρ' φ * (w.im - z.im)| ≤ M * (4 * ‖z‖ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul (hM φ) r2 (abs_nonneg _) hM0
    have r6 : (1 + M) * (4 * ‖z‖ ^ 2) + 1 / 480 * (2 * ‖z‖) ≤ 1 / 40 * ‖x‖ := by
      have : (1 + M) * (4 * ‖z‖ ^ 2) ≤ 1 / 240 * ‖z‖ := by nlinarith
      linarith
    have q1 := abs_le.1 r1; have q4 := abs_le.1 (r4.trans (mul_le_mul_of_nonneg_left r3 (by norm_num)))
    have q5 := abs_le.1 r5
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨{ A := fun k φ x => (lg ρ' k φ x).im
            L := fun k φ x => (x.1 + x.2.2) / 2 + (lg ρ' k φ x).re - (ρ (φ + (lg ρ' k φ x).im) - ρ φ)
            w := fun _ _ => 1
            contA := cim
            contL := fun k => (ContinuousOn.add (by fun_prop) (cre k)).sub
              ((cρ.comp_continuousOn (continuous_fst.continuousOn.add (cim k))).sub (by fun_prop))
            small := fun k φ x hx => (hlg k φ x hx).2.1
            l0 := fun φ x hx => ?_
            l1 := fun φ x hx => ?_
            l2 := fun φ x hx => ?_
            l3 := fun φ x hx => ?_
            hw := fun _ _ => ⟨le_rfl, le_rfl⟩ }, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · have := main 0 φ x hx
    simp only [rot, Matrix.cons_val_zero, one_mul] at this
    convert this using 2
    simp; ring
  · have := main 1 φ x hx
    convert this using 2
    simp [rot]
  · have := main 2 φ x hx
    convert this using 2
    simp [rot]; ring
  · have := main 3 φ x hx
    convert this using 2
    simp [rot]; ring

/-- **Fourfold ring theorem.**  Let `ρ` be `C¹` with `ρ(θ + π/2) = ρ(θ)`.  For all small `s` the following holds.  Let a path with angle
`θ(t)` and level `σ(t)`, that is the path `e^{σ} Γ(θ)`, enter the ring `|σ| ≤ s` around `Γ` from outside and leave it on the inner
side.  Suppose that `|σ| ≤ s/4` for `c ≤ t ≤ d`, that `θ` never runs backwards by more than `ω`, that it advances by at most `ω` before
`c` and after `d`, and that it gains at least `7πN + 10` between `c` and `d`, `ω ≤ πN`.  Then the path contains the four vertices of a
non-degenerate square. -/
theorem fourfold_ring (hLS : ∀ d, LeraySchauderE E7 d) {ρ ρ' : ℝ → ℝ} (hd : ∀ t, HasDerivAt ρ (ρ' t) t)
    (hc : Continuous ρ') (hper : Function.Periodic ρ (Real.pi / 2)) :
    ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∀ {θ σ : ℝ → ℝ} {a b c d ω : ℝ} {N : ℕ},
      a ≤ c → c ≤ d → d ≤ b → ContinuousOn θ (Icc a b) → ContinuousOn σ (Icc a b) →
      (∀ t ∈ Icc a b, |σ t| ≤ s) → σ a = s → σ b = -s → (∀ t ∈ Icc c d, |σ t| ≤ s / 4) →
      (∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → θ t - θ t' ≤ ω) →
      (∀ t ∈ Icc a c, θ t ≤ θ a + ω) → (∀ t ∈ Icc d b, θ b - ω ≤ θ t) →
      ω ≤ Real.pi * N → 7 * (Real.pi * N) + 10 ≤ θ d - θ c →
      ∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, ∃ t₃ ∈ Icc a b, ∃ t₄ ∈ Icc a b,
        IsSquare4 (pt ρ (θ t₁) (σ t₁)) (pt ρ (θ t₂) (σ t₂)) (pt ρ (θ t₃) (σ t₃)) (pt ρ (θ t₄) (σ t₄)) := by
  have hper' : Function.Periodic ρ' (Real.pi / 2) := fun t => by
    have h1 := (hd (t + Real.pi / 2)).comp_add_const t (Real.pi / 2)
    have h2 : (fun x => ρ (x + Real.pi / 2)) = ρ := funext hper
    rw [h2] at h1
    exact h1.unique (hd t)
  obtain ⟨s₀, hs₀, H⟩ := exists_family hd hc (half_pos Real.pi_pos) hper'
  refine ⟨min s₀ (1 / 120), by positivity, fun s hs hss => ?_⟩
  intro θ σ a b c d ω N hac hcd hdb hθ hσ hring ha hb hthin hback hin hout hω hlong
  obtain ⟨T, hTA, hTL⟩ := H s hs (hss.trans (min_le_left _ _))
  have hs120 := hss.trans (min_le_right _ _)
  obtain ⟨φ, x, hx, t₁, m1, t₂, m2, t₃, m3, t₄, m4, ⟨f1, f2, f3, f4⟩, g1, g2, g3, g4⟩ :=
    swept_ring hLS (κ := 1 / 4) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) T hac hcd hdb hθ hσ hring ha hb
      (fun t ht => (hthin t ht).trans (by linarith)) hback hin hout hω hlong
  refine ⟨t₁, m1, t₂, m2, t₃, m3, t₄, m4, ?_⟩
  rw [hTA] at f1 f2 f3 f4
  rw [hTL] at g1 g2 g3 g4
  have hom : ‖om ρ' φ x‖ ≤ 1 / 20 := by linarith [om_norm ρ' φ x, norm3 hx]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp ((x.1 + x.2.2) / 2 + ρ φ) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have key : ∀ k, ((Real.exp ((x.1 + x.2.2) / 2 + (lg ρ' k φ x).re + ρ φ) : ℝ) : ℂ) * Complex.exp ((lg ρ' k φ x).im * I) =
      E * (1 + rot k * om ρ' φ x) := fun k => by
    have h1 : 1 + rot k * om ρ' φ x ≠ 0 :=
      Complex.slitPlane_ne_zero (log_near (by rw [norm_mul, norm_rot, one_mul]; exact hom)).2.2
    have h2 : Complex.exp (lg ρ' k φ x) = 1 + rot k * om ρ' φ x := Complex.exp_log h1
    rw [← h2, hE]
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    conv_rhs => rw [← Complex.re_add_im (lg ρ' k φ x)]
    push_cast; ring
  have rad : ∀ k, ∀ n : ℕ, ∀ u σ' : ℝ, u = φ + n * (Real.pi / 2) + (lg ρ' k φ x).im →
      σ' = (x.1 + x.2.2) / 2 + (lg ρ' k φ x).re - (ρ (φ + (lg ρ' k φ x).im) - ρ φ) →
      Real.exp (σ' + ρ u) = Real.exp ((x.1 + x.2.2) / 2 + (lg ρ' k φ x).re + ρ φ) := fun k n u σ' h1 h2 => by
    have h3 : ρ u = ρ (φ + (lg ρ' k φ x).im) := by
      rw [h1, show φ + n * (Real.pi / 2) + (lg ρ' k φ x).im = φ + (lg ρ' k φ x).im + n * (Real.pi / 2) by ring]
      exact hper.nat_mul n _
    rw [h3, h2]; congr 1; ring
  have r1 := rad 0 0 (θ t₁) (σ t₁) (by rw [f1]; push_cast; ring) g1
  have r2 := rad 1 (4 * N + 1) (θ t₂) (σ t₂) (by rw [f2]; push_cast; ring) g2
  have r3 := rad 2 (8 * N + 6) (θ t₃) (σ t₃) (by rw [f3]; push_cast; ring) g3
  have r4 := rad 3 (4 * N + 3) (θ t₄) (σ t₄) (by rw [f4]; push_cast; ring) g4
  unfold pt
  rw [r1, r2, r3, r4, f1, f2, f3, f4, polar_eq, polar_eq, polar_eq, polar_eq, exp2, exp3, exp4]
  have k0 := key 0; have k1 := key 1; have k2 := key 2; have k3 := key 3
  have e0 : Complex.exp (((φ + (lg ρ' 0 φ x).im : ℝ) : ℂ) * I) = Complex.exp (φ * I) * Complex.exp ((lg ρ' 0 φ x).im * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have q0 : rot 0 = 1 := rfl
  have q1 : rot 1 = -I := rfl
  have q2 : rot 2 = -1 := rfl
  have q3 : rot 3 = I := rfl
  rw [q0] at k0; rw [q1] at k1; rw [q2] at k2; rw [q3] at k3
  have hI := Complex.I_sq
  refine square_of_complex (w := Complex.exp (φ * I) * (E * (I - 1))) ?_ ?_ ?_ ?_
  · refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by exact_mod_cast hE0.ne') fun h => ?_)
    have := congrArg Complex.re h
    simp at this
  · rw [e0]
    linear_combination (Complex.exp (φ * I) * I) * k1 - Complex.exp (φ * I) * k0 -
      (Complex.exp (φ * I) * E * om ρ' φ x) * hI
  · rw [e0]
    linear_combination (-Complex.exp (φ * I)) * k2 - Complex.exp (φ * I) * k0 - (Complex.exp (φ * I) * E) * hI
  · rw [e0]
    linear_combination (-Complex.exp (φ * I) * I) * k3 - Complex.exp (φ * I) * k0 -
      (Complex.exp (φ * I) * E * (1 + om ρ' φ x)) * hI

end InscribedSquare.Tube
