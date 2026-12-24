module

public import Insertions
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Determinant

/-!
# The action filter (Theorem 17.4)

The only input from symplectic topology is the hypothesis `ActionBound`, the exact statement of Theorem 17.1: the image `γ`
of the unit circle under a compactly supported area-preserving diffeomorphism `φ` of the plane inscribes a square whose
action has distance at least `(π/2) c(φ)` from `πℤ`.  The action is the alternating sum at the four vertices of
the primitive `U(t) = ½ ∫₀ᵗ γ × dγ`; the values for all lifts of the four parameters are exactly the values modulo `π`.

* `limit_square`: the bound passes to uniform limits `(φ, U)` of such maps and primitives (Liouville regular curves), and
  the squares do not degenerate.
* `action_filter`: let `γ` be a square-free curve and let the `Γ_n → γ` be such limits, whose primitives differ from
  one fixed continuous function `W` only on the arcs of finitely many "kept" coils.  Then `Γ_n` has squares that shrink
  to a point, each with a vertex on a changed arc and with a vertex deep in a kept coil, and the index of this coil tends to infinity.
  Nothing is assumed about the size of the discs that contain the coils.
* `small_areas`, `finite_linkage`: the two cases in which this is impossible, so that `γ` has a square.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set
open scoped ContDiff

namespace InscribedSquare.Action

/-- The plane as `ℂ`. -/
def pl (z : ℂ) : Plane := (z.re, z.im)

/-- The unit circle. -/
noncomputable def circ (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- The function whose minimum over the unit sphere of `ℂ²` is `c(φ)`. -/
noncomputable def cost (φ : ℂ → ℂ) (p : ℂ × ℂ) : ℝ := ‖φ (p.1 + p.2) - φ (p.1 - p.2)‖ ^ 2 / 4 + 2 * ‖p.1‖ ^ 2

/-- The unit sphere of `ℂ²`. -/
def sph : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- `c(φ) = min_{|m|² + |d|² = 1} ( ¼ |φ(m+d) - φ(m-d)|² + 2|m|² )`. -/
noncomputable def spread (φ : ℂ → ℂ) : ℝ := sInf (cost φ '' sph)

/-- `U` is the primitive `½ ∫₀ᵗ Γ × dΓ` of the smooth curve `Γ`. -/
def IsPrim (Γ : ℝ → ℂ) (U : ℝ → ℝ) : Prop :=
  U 0 = 0 ∧ ∀ t, HasDerivAt U (((Γ t).re * (deriv Γ t).im - (Γ t).im * (deriv Γ t).re) / 2) t

/-- Compactly supported `C^∞` diffeomorphisms of the plane with Jacobian determinant `1`.  (An earlier version had
`ContDiff ℝ ⊤`, which means *analytic* in this version of Mathlib and is satisfied only by `φ = id`.) -/
structure IsAreaDiffeo (φ : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  inv : ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ
  area : ∀ z, LinearMap.det (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) = 1
  supp : ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → φ z = z

/-- `s` is another choice of the angles `t` modulo `2π`. -/
def Lift (t s : Fin 4 → ℝ) : Prop := ∀ k, ∃ n : ℤ, s k = t k + n * (2 * Real.pi)

/-- The alternating sum, that is the action of a square with vertices at `t 0, …, t 3`, up to sign. -/
def alt (U : ℝ → ℝ) (t : Fin 4 → ℝ) : ℝ := U (t 1) - U (t 0) + U (t 3) - U (t 2)

/-- The four points `γ (t k)` are the vertices of a non-degenerate square, in cyclic order. -/
def Sq (γ : ℝ → ℂ) (t : Fin 4 → ℝ) : Prop := IsSquare4 (pl (γ (t 0))) (pl (γ (t 1))) (pl (γ (t 2))) (pl (γ (t 3)))

/-- **Theorem 17.1**, as a hypothesis. -/
def ActionBound : Prop :=
  ∀ φ : ℂ → ℂ, IsAreaDiffeo φ → ∀ U : ℝ → ℝ, IsPrim (φ ∘ circ) U → ∃ t : Fin 4 → ℝ, Sq (φ ∘ circ) t ∧
    ∀ s, Lift t s → Real.pi / 2 * spread φ ≤ |alt U s|

/-- `(φ, U)` is a uniform limit of area-preserving diffeomorphisms and of the primitives of the image curves.  (So the
curve `φ ∘ circ` is Liouville regular with primitive `U`.) -/
def IsLimit (φ : ℂ → ℂ) (U : ℝ → ℝ) : Prop :=
  ∃ (f : ℕ → ℂ → ℂ) (V : ℕ → ℝ → ℝ), (∀ n, IsAreaDiffeo (f n) ∧ IsPrim (f n ∘ circ) (V n)) ∧
    TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2) ∧ ∀ R : ℝ, TendstoUniformlyOn V U atTop (Icc (-R) R)

/-! ## Elementary facts -/

theorem continuous_pl : Continuous pl := Complex.continuous_re.prodMk Complex.continuous_im

theorem pl_inj {z w : ℂ} (h : pl z = pl w) : z = w :=
  Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem continuous_circ : Continuous circ := by unfold circ; fun_prop

theorem norm_circ (t : ℝ) : ‖circ t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem circ_mem (t : ℝ) : circ t ∈ Metric.closedBall (0:ℂ) 2 := by simp [norm_circ]

theorem circ_eq {s t : ℝ} (h : circ s = circ t) : ∃ n : ℤ, s = t + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 : ((s:ℂ) - t - n * (2 * Real.pi)) * Complex.I = 0 := by
    have : (s:ℂ) * Complex.I = t * Complex.I + n * (2 * Real.pi * Complex.I) := hn
    linear_combination this
  have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
  have h3 : s - t - n * (2 * Real.pi) = 0 := by exact_mod_cast h2
  linarith

theorem circ_add (t : ℝ) (n : ℤ) : circ (t + n * (2 * Real.pi)) = circ t := by
  unfold circ
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- A limit of squares is a square or a point. -/
theorem square_limit {A B C D : ℕ → Plane} {a b c d : Plane} (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hC : Tendsto C atTop (𝓝 c)) (hD : Tendsto D atTop (𝓝 d)) (h : ∀ n, IsSquare4 (A n) (B n) (C n) (D n)) :
    IsSquare4 a b c d ∨ (a = b ∧ a = c ∧ a = d) := by
  have cl : ∀ {f g : ℕ → ℝ} {x y : ℝ}, Tendsto f atTop (𝓝 x) → Tendsto g atTop (𝓝 y) → (∀ n, f n = g n) → x = y :=
    fun hf hg e => tendsto_nhds_unique hf (by rw [funext e]; exact hg)
  have a1 := (continuous_fst.tendsto _).comp hA; have a2 := (continuous_snd.tendsto _).comp hA
  have b1 := (continuous_fst.tendsto _).comp hB; have b2 := (continuous_snd.tendsto _).comp hB
  have c1 := (continuous_fst.tendsto _).comp hC; have c2 := (continuous_snd.tendsto _).comp hC
  have d1 := (continuous_fst.tendsto _).comp hD; have d2 := (continuous_snd.tendsto _).comp hD
  have key : ∀ n, (C n).1 = (B n).1 - ((B n).2 - (A n).2) ∧ (C n).2 = (B n).2 + ((B n).1 - (A n).1) ∧
      (D n).1 = (A n).1 - ((B n).2 - (A n).2) ∧ (D n).2 = (A n).2 + ((B n).1 - (A n).1) := fun n => by
    obtain ⟨u, v, -, e1, e2, e3⟩ := h n
    rw [e1, e2, e3]; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have k1 := cl c1 (b1.sub (b2.sub a2)) fun n => (key n).1
  have k2 := cl c2 (b2.add (b1.sub a1)) fun n => (key n).2.1
  have k3 := cl d1 (a1.sub (b2.sub a2)) fun n => (key n).2.2.1
  have k4 := cl d2 (a2.add (b1.sub a1)) fun n => (key n).2.2.2
  by_cases hab : a = b
  · right
    subst hab
    refine ⟨rfl, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> linarith
  · left
    refine ⟨b.1 - a.1, b.2 - a.2, fun h0 => hab ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
      dsimp only at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    · exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
    · exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)
    · exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)

/-- Four parameters can be moved to `[0, 2π]`. -/
theorem reduce (t : Fin 4 → ℝ) : ∃ s, Lift t s ∧ ∀ k, s k ∈ Icc (0:ℝ) (2 * Real.pi) := by
  have h : ∀ x : ℝ, ∃ y ∈ Icc (0:ℝ) (2 * Real.pi), ∃ n : ℤ, y = x + n * (2 * Real.pi) := fun x => by
    refine ⟨toIcoMod Real.two_pi_pos 0 x, ?_, -toIcoDiv Real.two_pi_pos 0 x, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 x
      rw [zero_add] at this; exact ⟨this.1, this.2.le⟩
    · have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 x
      rw [zsmul_eq_mul] at this; push_cast; linarith
  choose f hf g hg using h
  exact ⟨fun k => f (t k), fun k => ⟨g (t k), hg (t k)⟩, fun k => hf (t k)⟩

theorem Lift.trans {t s r : Fin 4 → ℝ} (h : Lift t s) (h' : Lift s r) : Lift t r := fun k => by
  obtain ⟨n, hn⟩ := h k; obtain ⟨m, hm⟩ := h' k
  exact ⟨n + m, by rw [hm, hn]; push_cast; ring⟩

theorem Lift.symm {t s : Fin 4 → ℝ} (h : Lift t s) : Lift s t := fun k => by
  obtain ⟨n, hn⟩ := h k
  exact ⟨-n, by rw [hn]; push_cast; ring⟩

theorem Lift.sq {φ : ℂ → ℂ} {t s : Fin 4 → ℝ} (h : Lift t s) (hq : Sq (φ ∘ circ) t) : Sq (φ ∘ circ) s := by
  have : ∀ k, (φ ∘ circ) (s k) = (φ ∘ circ) (t k) := fun k => by
    obtain ⟨n, hn⟩ := h k; simp only [Function.comp, hn, circ_add]
  unfold Sq; rw [this, this, this, this]; exact hq

/-! ## The constant `c(φ)` -/

theorem sph_mem {p : ℂ × ℂ} (hp : p ∈ sph) :
    p.1 + p.2 ∈ Metric.closedBall (0:ℂ) 2 ∧ p.1 - p.2 ∈ Metric.closedBall (0:ℂ) 2 := by
  have h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
  have h1 : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
  have h2 : ‖p.2‖ ≤ 1 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
  constructor
  · simpa using (norm_add_le _ _).trans (by linarith : ‖p.1‖ + ‖p.2‖ ≤ 2)
  · simpa using (norm_sub_le _ _).trans (by linarith : ‖p.1‖ + ‖p.2‖ ≤ 2)

theorem isCompact_sph : IsCompact sph := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset fun p hp => ?_
  have h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by nlinarith [norm_nonneg p.1, norm_nonneg p.2]) (by nlinarith [norm_nonneg p.1, norm_nonneg p.2])

theorem sph_nonempty : sph.Nonempty := ⟨(1, 0), by simp [sph]⟩

theorem cost_nonneg (φ : ℂ → ℂ) (p : ℂ × ℂ) : 0 ≤ cost φ p := by unfold cost; positivity

theorem spread_le {φ : ℂ → ℂ} {p : ℂ × ℂ} (hp : p ∈ sph) : spread φ ≤ cost φ p :=
  csInf_le ⟨0, by rintro _ ⟨q, -, rfl⟩; exact cost_nonneg φ q⟩ ⟨p, hp, rfl⟩

theorem spread_nonneg (φ : ℂ → ℂ) : 0 ≤ spread φ :=
  le_csInf (sph_nonempty.image _) (by rintro _ ⟨q, -, rfl⟩; exact cost_nonneg φ q)

/-- `c(φ) > 0` for a continuous injective `φ`. -/
theorem spread_pos {φ : ℂ → ℂ} (hc : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2)) :
    0 < spread φ := by
  have hcost : ContinuousOn (cost φ) sph := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ => φ (p.1 + p.2)) sph :=
      hc.comp (continuous_fst.add continuous_snd).continuousOn fun p hp => (sph_mem hp).1
    have h2 : ContinuousOn (fun p : ℂ × ℂ => φ (p.1 - p.2)) sph :=
      hc.comp (continuous_fst.sub continuous_snd).continuousOn fun p hp => (sph_mem hp).2
    exact (((h1.sub h2).norm.pow 2).div_const 4).add (by fun_prop)
  obtain ⟨p, hp, hmin⟩ := isCompact_sph.exists_isMinOn sph_nonempty hcost
  have h1 : spread φ = cost φ p :=
    le_antisymm (spread_le hp) (le_csInf (sph_nonempty.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq))
  rw [h1]
  rcases (cost_nonneg φ p).eq_or_lt with h | h
  · exfalso
    unfold cost at h
    have e1 : ‖p.1‖ = 0 := by
      have : ‖p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖φ (p.1 + p.2) - φ (p.1 - p.2)‖]
      simpa using this
    have e2 : ‖φ (p.1 + p.2) - φ (p.1 - p.2)‖ = 0 := by
      have : ‖φ (p.1 + p.2) - φ (p.1 - p.2)‖ ^ 2 = 0 := by rw [e1] at h; linarith
      simpa using this
    have e3 := hi (sph_mem hp).1 (sph_mem hp).2 (sub_eq_zero.1 (norm_eq_zero.1 e2))
    have e4 : p.1 = 0 := norm_eq_zero.1 e1
    rw [e4, zero_add, zero_sub] at e3
    have e5 : p.2 = 0 := self_eq_neg.1 e3
    have : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
    rw [e4, e5] at this; simp at this
  · exact h

/-- `c` is lower semicontinuous (in fact continuous) for uniform convergence. -/
theorem spread_limit {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} (hc : ContinuousOn φ (Metric.closedBall 0 2))
    (hf : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, spread φ - η ≤ spread (f n) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ > 0, δ * M ≤ η ∧ 0 < δ := ⟨η / (M + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith, by positivity⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hf (δ / 2) (by positivity)] with n hn
  refine le_csInf (sph_nonempty.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨m1, m2⟩ := sph_mem hp
  have h1 := hn _ m1; have h2 := hn _ m2
  rw [dist_eq_norm] at h1 h2
  have h3 := spread_le (φ := φ) hp
  unfold cost at h3 ⊢
  set a := φ (p.1 + p.2); set b := φ (p.1 - p.2); set a' := f n (p.1 + p.2); set b' := f n (p.1 - p.2)
  have h4 : ‖a - b‖ ≤ ‖a' - b'‖ + δ := by
    have : a - b = (a' - b') + ((a - a') - (b - b')) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le (a - a') (b - b')]
  have h5 : ‖a - b‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hM _ m1, hM _ m2])
  have h6 : ‖a - b‖ ^ 2 - 4 * (δ * M) ≤ ‖a' - b'‖ ^ 2 := by
    rcases le_total ‖a - b‖ δ with h | h
    · nlinarith [norm_nonneg (a - b), sq_nonneg ‖a' - b'‖]
    · nlinarith [norm_nonneg (a - b), norm_nonneg (a' - b')]
  linarith [hδη.1]

/-! ## Passage to the limit -/

/-- Continuity of the limit of the maps and of the primitives. -/
theorem IsLimit.continuous {φ : ℂ → ℂ} {U : ℝ → ℝ} (h : IsLimit φ U) :
    ContinuousOn φ (Metric.closedBall 0 2) ∧ Continuous U := by
  obtain ⟨f, V, hf, h1, h2⟩ := h
  refine ⟨h1.continuousOn (Frequently.of_forall fun n => (hf n).1.smooth.continuous.continuousOn), ?_⟩
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hc : ∀ n, Continuous (V n) := fun n =>
    continuous_iff_continuousAt.2 fun t => ((hf n).2.2 t).continuousAt
  have h3 := (h2 (|t| + 1)).continuousOn (Frequently.of_forall fun n => (hc n).continuousOn)
  refine h3.continuousAt (Icc_mem_nhds ?_ ?_)
  · linarith [neg_abs_le t]
  · linarith [le_abs_self t]

theorem abs_alt_le {U : ℝ → ℝ} {t : Fin 4 → ℝ} {x : ℝ} (h : ∀ k, |U (t k)| ≤ x) : |alt U t| ≤ 4 * x := by
  have h0 := abs_le.1 (h 0); have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2); have h3 := abs_le.1 (h 3)
  unfold alt; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuous_alt {U : ℝ → ℝ} (hU : Continuous U) : Continuous (alt U) := by unfold alt; fun_prop

/-- The same lift applied to a second quadruple. -/
theorem lift_shift {t s : Fin 4 → ℝ} (h : Lift t s) (r : Fin 4 → ℝ) : Lift r (fun k => r k + (s k - t k)) := fun k => by
  obtain ⟨n, hn⟩ := h k
  exact ⟨n, by dsimp only; rw [hn]; ring⟩

/-- **The action bound for limits** (Corollary 17.3). -/
theorem limit_square (hA : ActionBound) {φ : ℂ → ℂ} {U : ℝ → ℝ} (h : IsLimit φ U)
    (hi : InjOn φ (Metric.closedBall 0 2)) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc (0:ℝ) (2 * Real.pi)) ∧ Sq (φ ∘ circ) t ∧
      ∀ s, Lift t s → Real.pi / 2 * spread φ ≤ |alt U s| := by
  obtain ⟨cφ, cU⟩ := h.continuous
  obtain ⟨f, V, hf, h1, h2⟩ := h
  have hex : ∀ n, ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc (0:ℝ) (2 * Real.pi)) ∧ Sq (f n ∘ circ) t ∧
      ∀ s, Lift t s → Real.pi / 2 * spread (f n) ≤ |alt (V n) s| := fun n => by
    obtain ⟨t, ht, hb⟩ := hA (f n) (hf n).1 (V n) (hf n).2
    obtain ⟨s, hs, hsI⟩ := reduce t
    exact ⟨s, hsI, hs.sq ht, fun r hr => hb r (hs.trans hr)⟩
  choose t htI hsq hb using hex
  obtain ⟨t₀, ht₀, ψ, hψ, hlim⟩ := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0:ℝ)) (b := 2 * Real.pi)).tendsto_subseq
    (x := t) fun n => fun k _ => htI n k
  have ht₀' : ∀ k, t₀ k ∈ Icc (0:ℝ) (2 * Real.pi) := fun k => ht₀ k (mem_univ k)
  have hk : ∀ k, Tendsto (fun n => t (ψ n) k) atTop (𝓝 (t₀ k)) := fun k => (tendsto_pi_nhds.1 hlim) k
  have hpt : ∀ k, Tendsto (fun n => (f (ψ n) ∘ circ) (t (ψ n) k)) atTop (𝓝 ((φ ∘ circ) (t₀ k))) := fun k => by
    have h3 : TendstoUniformlyOn (fun n => f (ψ n)) φ atTop (Metric.closedBall 0 2) :=
      fun u hu => hψ.tendsto_atTop.eventually (h1 u hu)
    exact h3.tendsto_comp (cφ _ (circ_mem _))
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_circ.tendsto _).comp (hk k)), Eventually.of_forall fun n => circ_mem _⟩)
  have hbound : ∀ s, Lift t₀ s → Real.pi / 2 * spread φ ≤ |alt U s| := fun s hs => by
    set r : ℕ → Fin 4 → ℝ := fun n k => t (ψ n) k + (s k - t₀ k)
    have hr : ∀ n, Lift (t (ψ n)) (r n) := fun n => lift_shift hs _
    have hrlim : ∀ k, Tendsto (fun n => r n k) atTop (𝓝 (s k)) := fun k => by
      have := (hk k).add_const (s k - t₀ k)
      rwa [add_sub_cancel] at this
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ k, |s k| + 1 ≤ R :=
      ⟨∑ k, (|s k| + 1), fun k => Finset.single_le_sum (f := fun k => |s k| + 1) (fun i _ => by positivity) (Finset.mem_univ k)⟩
    have hUk : ∀ k, Tendsto (fun n => V (ψ n) (r n k)) atTop (𝓝 (U (s k))) := fun k => by
      have h3 : TendstoUniformlyOn (fun n => V (ψ n)) U atTop (Icc (-R) R) :=
        fun u hu => hψ.tendsto_atTop.eventually (h2 R u hu)
      refine h3.tendsto_comp cU.continuousWithinAt (tendsto_nhdsWithin_iff.2 ⟨hrlim k, ?_⟩)
      have : Icc (-R) R ∈ 𝓝 (s k) := Icc_mem_nhds (by linarith [neg_abs_le (s k), hR k]) (by linarith [le_abs_self (s k), hR k])
      exact (hrlim k).eventually this
    have halt : Tendsto (fun n => |alt (V (ψ n)) (r n)|) atTop (𝓝 |alt U s|) := by
      unfold alt
      exact ((((hUk 1).sub (hUk 0)).add (hUk 3)).sub (hUk 2)).abs
    refine le_of_forall_pos_le_add fun η hη => ?_
    refine ge_of_tendsto (halt.add_const η) ?_
    filter_upwards [hψ.tendsto_atTop.eventually (spread_limit cφ h1 (η := η / Real.pi) (by positivity))] with n hn
    have h5 := hb (ψ n) (r n) (hr n)
    have h6 : Real.pi / 2 * (spread φ - η / Real.pi) ≤ Real.pi / 2 * spread (f (ψ n)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    have h7 : Real.pi / 2 * (spread φ - η / Real.pi) = Real.pi / 2 * spread φ - η / 2 := by field_simp
    linarith
  refine ⟨t₀, ht₀', ?_, hbound⟩
  have hp : ∀ k, Tendsto (fun n => pl ((f (ψ n) ∘ circ) (t (ψ n) k))) atTop (𝓝 (pl ((φ ∘ circ) (t₀ k)))) :=
    fun k => (continuous_pl.tendsto _).comp (hpt k)
  rcases square_limit (hp 0) (hp 1) (hp 2) (hp 3) fun n => hsq (ψ n) with h | ⟨e1, e2, e3⟩
  · exact h
  · exfalso
    have hc : ∀ {k}, pl ((φ ∘ circ) (t₀ 0)) = pl ((φ ∘ circ) (t₀ k)) → ∃ n : ℤ, t₀ 0 = t₀ k + n * (2 * Real.pi) :=
      fun e => circ_eq (hi (circ_mem _) (circ_mem _) (pl_inj e))
    have hl : Lift t₀ fun _ => t₀ 0 := by
      intro k; fin_cases k
      · exact ⟨0, by simp⟩
      · exact hc e1
      · exact hc e2
      · exact hc e3
    have := hbound _ hl
    have hz : alt U (fun _ => t₀ 0) = 0 := by unfold alt; ring
    rw [hz, abs_zero] at this
    have := mul_pos (half_pos Real.pi_pos) (spread_pos cφ hi)
    linarith

/-! ## The filter -/

/-- Squares on curves that converge to a square-free curve collapse, also in the parameter. -/
theorem collapse {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} (cφ : ContinuousOn φ (Metric.closedBall 0 2))
    (hi : InjOn φ (Metric.closedBall 0 2)) (hno : ∀ t, ¬ Sq (φ ∘ circ) t)
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc (0:ℝ) (2 * Real.pi)) → Sq (f n ∘ circ) t →
      ∃ s, Lift t s ∧ (∀ i j, |s i - s j| < δ) ∧ ∀ k, s k ∈ Icc (-(4 * Real.pi)) (4 * Real.pi) := by
  by_contra hcon
  obtain ⟨χ, hχ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at hbad
  choose t htI hsq hb using hbad
  obtain ⟨t₀, ht₀, ψ, hψ, hψlim⟩ := (isCompact_univ_pi fun _ : Fin 4 =>
    isCompact_Icc (a := (0:ℝ)) (b := 2 * Real.pi)).tendsto_subseq (x := t) fun n => fun k _ => htI n k
  have ht₀' : ∀ k, t₀ k ∈ Icc (0:ℝ) (2 * Real.pi) := fun k => ht₀ k (mem_univ k)
  have hk : ∀ k, Tendsto (fun n => t (ψ n) k) atTop (𝓝 (t₀ k)) := fun k => (tendsto_pi_nhds.1 hψlim) k
  have hp : ∀ k, Tendsto (fun n => pl ((f (χ (ψ n)) ∘ circ) (t (ψ n) k))) atTop (𝓝 (pl ((φ ∘ circ) (t₀ k)))) :=
    fun k => by
      refine (continuous_pl.tendsto _).comp ?_
      have h3 : TendstoUniformlyOn (fun n => f (χ (ψ n))) φ atTop (Metric.closedBall 0 2) :=
        fun u hu => (hχ.comp hψ).tendsto_atTop.eventually (hlim u hu)
      exact h3.tendsto_comp (cφ _ (circ_mem _))
        (tendsto_nhdsWithin_iff.2 ⟨((continuous_circ.tendsto _).comp (hk k)), Eventually.of_forall fun n => circ_mem _⟩)
  rcases square_limit (hp 0) (hp 1) (hp 2) (hp 3) fun n => hsq (ψ n) with h | ⟨e1, e2, e3⟩
  · exact hno _ h
  have hc : ∀ {k}, pl ((φ ∘ circ) (t₀ 0)) = pl ((φ ∘ circ) (t₀ k)) → ∃ n : ℤ, t₀ 0 = t₀ k + n * (2 * Real.pi) :=
    fun e => circ_eq (hi (circ_mem _) (circ_mem _) (pl_inj e))
  have hl : Lift t₀ fun _ => t₀ 0 := by
    intro k; fin_cases k
    · exact ⟨0, by simp⟩
    · exact hc e1
    · exact hc e2
    · exact hc e3
  have hs : ∀ k, Tendsto (fun n => t (ψ n) k + (t₀ 0 - t₀ k)) atTop (𝓝 (t₀ 0)) := fun k => by
    have := (hk k).add_const (t₀ 0 - t₀ k)
    rwa [add_sub_cancel] at this
  have hev : ∀ᶠ n in atTop, ∀ k, |t (ψ n) k + (t₀ 0 - t₀ k) - t₀ 0| < δ / 2 :=
    eventually_all.2 fun k => (Metric.tendsto_nhds.1 (hs k) (δ / 2) (by positivity))
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨k, hk'⟩ := hb (ψ n) (fun k => t (ψ n) k + (t₀ 0 - t₀ k)) (lift_shift hl _) fun i j => by
    have h1 := abs_lt.1 (hn i); have h2 := abs_lt.1 (hn j)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine hk' ⟨?_, ?_⟩
  · linarith [(htI (ψ n) k).1, (ht₀' 0).1, (ht₀' k).2, Real.pi_pos]
  · linarith [(htI (ψ n) k).2, (ht₀' 0).2, (ht₀' k).1, Real.pi_pos]

/-- **The action filter** (Theorem 17.4).  `φ ∘ circ` is a square-free curve.  The curves `f n ∘ circ → φ ∘ circ` are
Liouville regular; their primitives are `W + ∑_{k ∈ F n} S k`, where `W` is one fixed continuous function (the primitive of the
curve without coils) and `S k` is the partial area of the coil number `k`, whose parameters are in `I k`.  Off the coils
that are not in `F n`, `f n` agrees with `φ`.  Then for all large `n` there is a square on `f n ∘ circ`, as small as we like, with a
vertex on a changed coil and with a vertex on a coil `k ∈ F n`, not in a given finite set, where the partial area is at
least `ε/5`, `ε = (π/2) c(φ)`. -/
theorem action_filter (hA : ActionBound) {φ : ℂ → ℂ} {W : ℝ → ℝ} {S : ℕ → ℝ → ℝ} {I : ℕ → Set ℝ}
    {F : ℕ → Finset ℕ} {f : ℕ → ℂ → ℂ} (cφ : ContinuousOn φ (Metric.closedBall 0 2))
    (hi : InjOn φ (Metric.closedBall 0 2)) (hno : ∀ t, ¬ Sq (φ ∘ circ) t) (hW : Continuous W)
    (hS : ∀ k, Continuous (S k)) (hSI : ∀ k t, t ∉ I k → S k t = 0) (hI : ∀ j k, j ≠ k → Disjoint (I j) (I k))
    (hf : ∀ n, IsLimit (f n) fun t => W t + ∑ k ∈ F n, S k t) (hfi : ∀ n, InjOn (f n) (Metric.closedBall 0 2))
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
    (hold : ∀ n t, (∀ j, j ∉ F n → t ∉ I j) → f n (circ t) = φ (circ t)) {δ : ℝ} (hδ : 0 < δ) (K : Finset ℕ) :
    ∀ᶠ n in atTop, ∃ t : Fin 4 → ℝ, (∀ i j, |t i - t j| < δ) ∧ Sq (f n ∘ circ) t ∧ (∃ i, ∃ j, j ∉ F n ∧ t i ∈ I j) ∧
      ∃ i, ∃ k ∈ F n, k ∉ K ∧ t i ∈ I k ∧ Real.pi / 2 * spread φ / 5 ≤ |S k (t i)| := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.pi / 2 * spread φ := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ mul_pos (half_pos Real.pi_pos) (spread_pos cφ hi)
  rw [← hε]
  set J : Set ℝ := Icc (-(4 * Real.pi)) (4 * Real.pi)
  have hu : ∀ {g : ℝ → ℝ}, Continuous g → ∀ η > 0, ∃ δ' > 0, ∀ x ∈ J, ∀ y ∈ J, |x - y| < δ' → |g x - g y| < η :=
    fun hg η hη => by
      obtain ⟨δ', h1, h2⟩ := Metric.uniformContinuousOn_iff.1
        (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := J))) η hη
      exact ⟨δ', h1, fun x hx y hy hxy => h2 x hx y hy hxy⟩
  have hsum : Continuous fun t => |W t| := hW.abs
  obtain ⟨δ₁, hδ₁, hW1⟩ := hu hW (ε / 40) (by positivity)
  have hK : ∃ δ₂ > 0, ∀ k ∈ K, ∀ x ∈ J, ∀ y ∈ J, |x - y| < δ₂ → |S k x - S k y| < ε / (40 * (K.card + 1)) := by
    have hpos : 0 < ε / (40 * ((K.card : ℝ) + 1)) := by positivity
    choose d hd hd' using fun k => hu (hS k) _ hpos
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun k hk => absurd hk (Finset.notMem_empty k)⟩
    · refine ⟨K.inf' hne d, (Finset.lt_inf'_iff hne).2 fun k _ => hd k, fun k hk x hx y hy h => ?_⟩
      exact hd' k x hx y hy (h.trans_le (Finset.inf'_le d hk))
  obtain ⟨δ₂, hδ₂, hK1⟩ := hK
  filter_upwards [collapse cφ hi hno hlim (lt_min hδ (lt_min hδ₁ hδ₂)),
    spread_limit cφ hlim (η := ε / (10 * Real.pi)) (by positivity)] with n hcol hspread
  obtain ⟨t', ht'I, ht'sq, ht'b⟩ := limit_square hA (hf n) (hfi n)
  obtain ⟨t, hlift, hclose, htJ⟩ := hcol t' ht'I ht'sq
  have hsq := hlift.sq ht'sq
  have hb := ht'b t hlift
  have h1 : ε - ε / 20 ≤ Real.pi / 2 * spread (f n) := by
    have h2 := mul_le_mul_of_nonneg_left hspread (half_pos Real.pi_pos).le
    have h3 : Real.pi / 2 * (spread φ - ε / (10 * Real.pi)) = Real.pi / 2 * spread φ - ε / 20 := by field_simp; ring
    linarith
  refine ⟨t, fun i j => (hclose i j).trans_le (min_le_left _ _), hsq, ?_, ?_⟩
  · -- a vertex on a changed arc
    by_contra hcon
    push Not at hcon
    refine hno t ?_
    have h4 : ∀ i, (f n ∘ circ) (t i) = (φ ∘ circ) (t i) := fun i => hold n (t i) fun j hj hm => hcon i j hj hm
    unfold Sq at hsq ⊢
    rwa [h4, h4, h4, h4] at hsq
  · -- a deep vertex
    by_contra hcon
    push Not at hcon
    set R : ℝ → ℝ := fun x => ∑ k ∈ F n \ K, S k x
    have hR : ∀ i, |R (t i)| < ε / 5 := fun i => by
      by_cases hex : ∃ k ∈ F n \ K, t i ∈ I k
      · obtain ⟨k, hk, hm⟩ := hex
        have : R (t i) = S k (t i) := Finset.sum_eq_single_of_mem k hk fun j _ hjk =>
          hSI j _ fun hj => (Set.disjoint_left.1 (hI j k hjk)) hj hm
        rw [this]
        exact hcon i k (Finset.mem_sdiff.1 hk).1 (Finset.mem_sdiff.1 hk).2 hm
      · push Not at hex
        have : R (t i) = 0 := Finset.sum_eq_zero fun k hk => hSI k _ (hex k hk)
        rw [this, abs_zero]; positivity
    set B : ℝ → ℝ := fun x => ∑ k ∈ F n ∩ K, S k x
    have hBd : ∀ i j, |B (t i) - B (t j)| ≤ ε / 40 := fun i j => by
      have h5 : B (t i) - B (t j) = ∑ k ∈ F n ∩ K, (S k (t i) - S k (t j)) := (Finset.sum_sub_distrib _ _).symm
      rw [h5]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h6 : ∀ k ∈ F n ∩ K, |S k (t i) - S k (t j)| ≤ ε / (40 * (K.card + 1)) := fun k hk =>
        (hK1 k (Finset.mem_inter.1 hk).2 _ (htJ i) _ (htJ j)
          ((hclose i j).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
      refine (Finset.sum_le_card_nsmul _ _ _ h6).trans ?_
      rw [nsmul_eq_mul]
      have h7 : ((F n ∩ K).card : ℝ) ≤ K.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have h8 : (0:ℝ) ≤ K.card := Nat.cast_nonneg _
      calc ((F n ∩ K).card : ℝ) * (ε / (40 * (K.card + 1))) ≤ (K.card + 1) * (ε / (40 * (K.card + 1))) := by
            gcongr; linarith
        _ = ε / 40 := by field_simp
    have hWd : ∀ i j, |W (t i) - W (t j)| < ε / 40 := fun i j =>
      hW1 _ (htJ i) _ (htJ j) ((hclose i j).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hdec : ∀ x, W x + ∑ k ∈ F n, S k x = W x + B x + R x := fun x => by
      have := Finset.sum_inter_add_sum_sdiff (F n) K fun k => S k x
      simp only [B, R]; linarith
    have halt : |alt (fun x => W x + ∑ k ∈ F n, S k x) t| < ε - ε / 20 := by
      unfold alt
      dsimp only
      rw [hdec, hdec, hdec, hdec]
      have r0 := abs_lt.1 (hR 0); have r1 := abs_lt.1 (hR 1); have r2 := abs_lt.1 (hR 2); have r3 := abs_lt.1 (hR 3)
      have b1 := abs_le.1 (hBd 1 0); have b2 := abs_le.1 (hBd 3 2)
      have w1 := abs_lt.1 (hWd 1 0); have w2 := abs_lt.1 (hWd 3 2)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

/-- Corollary 17.5(b): if for infinitely many `n` no small square on `f n ∘ circ` links a changed coil with a deep vertex of a
kept coil, then the curve has a square. -/
theorem finite_linkage (hA : ActionBound) {φ : ℂ → ℂ} {W : ℝ → ℝ} {S : ℕ → ℝ → ℝ} {I : ℕ → Set ℝ}
    {F : ℕ → Finset ℕ} {f : ℕ → ℂ → ℂ} (cφ : ContinuousOn φ (Metric.closedBall 0 2))
    (hi : InjOn φ (Metric.closedBall 0 2)) (hW : Continuous W)
    (hS : ∀ k, Continuous (S k)) (hSI : ∀ k t, t ∉ I k → S k t = 0) (hI : ∀ j k, j ≠ k → Disjoint (I j) (I k))
    (hf : ∀ n, IsLimit (f n) fun t => W t + ∑ k ∈ F n, S k t) (hfi : ∀ n, InjOn (f n) (Metric.closedBall 0 2))
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
    (hold : ∀ n t, (∀ j, j ∉ F n → t ∉ I j) → f n (circ t) = φ (circ t)) {δ : ℝ} (hδ : 0 < δ) (K : Finset ℕ)
    (hlink : ∃ᶠ n in atTop, ∀ t : Fin 4 → ℝ, (∀ i j, |t i - t j| < δ) → Sq (f n ∘ circ) t →
      ∀ i j k l, j ∉ F n → t i ∈ I j → k ∈ F n → k ∉ K → t l ∈ I k → |S k (t l)| < Real.pi / 2 * spread φ / 5) :
    ∃ t, Sq (φ ∘ circ) t := by
  by_contra hno
  push Not at hno
  obtain ⟨n, h1, t, h2, h3, ⟨i, j, h4, h5⟩, l, k, h6, h7, h8, h9⟩ :=
    (hlink.and_eventually (action_filter hA cφ hi hno hW hS hSI hI hf hfi hlim hold hδ K)).exists
  exact absurd (h1 t h2 h3 i j k l h4 h5 h6 h7 h8) (not_lt.2 h9)

/-- Corollary 17.5(a): if the partial areas of all but finitely many coils are smaller than `ε/5`, the curve has a square. -/
theorem small_areas (hA : ActionBound) {φ : ℂ → ℂ} {W : ℝ → ℝ} {S : ℕ → ℝ → ℝ} {I : ℕ → Set ℝ}
    {F : ℕ → Finset ℕ} {f : ℕ → ℂ → ℂ} (cφ : ContinuousOn φ (Metric.closedBall 0 2))
    (hi : InjOn φ (Metric.closedBall 0 2)) (hW : Continuous W)
    (hS : ∀ k, Continuous (S k)) (hSI : ∀ k t, t ∉ I k → S k t = 0) (hI : ∀ j k, j ≠ k → Disjoint (I j) (I k))
    (hf : ∀ n, IsLimit (f n) fun t => W t + ∑ k ∈ F n, S k t) (hfi : ∀ n, InjOn (f n) (Metric.closedBall 0 2))
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
    (hold : ∀ n t, (∀ j, j ∉ F n → t ∉ I j) → f n (circ t) = φ (circ t)) (K : Finset ℕ)
    (hsmall : ∀ k, k ∉ K → ∀ t, |S k t| < Real.pi / 2 * spread φ / 5) : ∃ t, Sq (φ ∘ circ) t :=
  finite_linkage hA cφ hi hW hS hSI hI hf hfi hlim hold one_pos K
    (Frequently.of_forall fun _ _ _ _ _ _ k _ _ _ _ hk _ => hsmall k hk _)

/-- **The filter without discs.**  Let `f n ∘ circ → φ ∘ circ` be Liouville regular curves with primitives `V n`; nothing is
assumed on the way in which the limit fails to be Liouville regular.  If `φ ∘ circ` has no square, then for all large `n` the curve
`f n ∘ circ` has a square, as small as we like, whose action has distance at least `ε/2` from `πℤ`, `ε = (π/2) c(φ)`; and for every fixed `m` the difference of the
primitives `V n - V m` varies by at least `ε/5` between two of its vertices.  So the action is always carried by the area that was
added after stage `m`. -/
theorem universal_filter (hA : ActionBound) {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {V : ℕ → ℝ → ℝ}
    (cφ : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2)) (hno : ∀ t, ¬ Sq (φ ∘ circ) t)
    (hf : ∀ n, IsLimit (f n) (V n)) (hfi : ∀ n, InjOn (f n) (Metric.closedBall 0 2))
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2)) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ t : Fin 4 → ℝ, (∀ i j, |t i - t j| < δ) ∧ Sq (f n ∘ circ) t ∧
      (∀ s, Lift t s → Real.pi / 2 * spread φ / 2 ≤ |alt (V n) s|) ∧
      ∃ i j, Real.pi / 2 * spread φ / 5 ≤ |(V n (t i) - V m (t i)) - (V n (t j) - V m (t j))| := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.pi / 2 * spread φ := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ mul_pos (half_pos Real.pi_pos) (spread_pos cφ hi)
  rw [← hε]
  obtain ⟨δ', h1, h2⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := -(4 * Real.pi)) (b := 4 * Real.pi)
    ).uniformContinuousOn_of_continuous ((hf m).continuous.2.continuousOn)) (ε / 40) (by positivity)
  filter_upwards [collapse cφ hi hno hlim (lt_min hδ h1), spread_limit cφ hlim (η := ε / (10 * Real.pi)) (by positivity)]
    with n hcol hspread
  obtain ⟨t', ht'I, ht'sq, ht'b⟩ := limit_square hA (hf n) (hfi n)
  obtain ⟨t, hlift, hclose, htJ⟩ := hcol t' ht'I ht'sq
  have hb := ht'b t hlift
  have h3 : ε - ε / 20 ≤ Real.pi / 2 * spread (f n) := by
    have h4 := mul_le_mul_of_nonneg_left hspread (half_pos Real.pi_pos).le
    have h5 : Real.pi / 2 * (spread φ - ε / (10 * Real.pi)) = Real.pi / 2 * spread φ - ε / 20 := by field_simp; ring
    linarith
  refine ⟨t, fun i j => (hclose i j).trans_le (min_le_left _ _), hlift.sq ht'sq,
    fun s hs => by linarith [ht'b s (hlift.trans hs)], ?_⟩
  by_contra hcon
  push Not at hcon
  have hV : ∀ i j, |V m (t i) - V m (t j)| < ε / 40 := fun i j =>
    h2 _ (htJ i) _ (htJ j) ((hclose i j).trans_le (min_le_right _ _))
  have a := abs_lt.1 (hcon 1 0); have b := abs_lt.1 (hcon 3 2)
  have c := abs_lt.1 (hV 1 0); have d := abs_lt.1 (hV 3 2)
  have : |alt (V n) t| < ε - ε / 20 := by unfold alt; exact abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- **The missing lemma, as an implication.**  If `φ ∘ circ` has Liouville regular approximations of which infinitely many have no small
square whose action has distance at least `ε/2` from `πℤ`, then it has a square. -/
theorem square_of_quiet_approximation (hA : ActionBound) {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {V : ℕ → ℝ → ℝ}
    (cφ : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2))
    (hf : ∀ n, IsLimit (f n) (V n)) (hfi : ∀ n, InjOn (f n) (Metric.closedBall 0 2))
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2)) {δ : ℝ} (hδ : 0 < δ)
    (hq : ∃ᶠ n in atTop, ∀ t : Fin 4 → ℝ, (∀ i j, |t i - t j| < δ) → Sq (f n ∘ circ) t →
      ∃ s, Lift t s ∧ |alt (V n) s| < Real.pi / 2 * spread φ / 2) : ∃ t, Sq (φ ∘ circ) t := by
  by_contra hno
  push Not at hno
  obtain ⟨n, h1, t, h2, h3, h4, -⟩ := (hq.and_eventually (universal_filter hA cφ hi hno hf hfi hlim hδ 0)).exists
  obtain ⟨s, hs, h5⟩ := h1 t h2 h3
  exact absurd h5 (not_lt.2 (h4 s hs))

end InscribedSquare.Action
