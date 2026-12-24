module

public import AllShapes
public import StripGap
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Every continuous shape: from the leaves to the arcs of a curve

`AllShapes.lean` proves Steps 1 to 5 of Theorem `thm:allcont` of the manuscript: a rough shape has a *robust square*, for four functions that are close to
`log r - H(θ) - c k`.  This file adds the passage to arcs (the "remark on stable squares" for these squares) and the reduction, so that the theorem is proved up to two
classical or quoted inputs.

* `paths_meet`: two paths that cross a strip in the two directions meet.
* `arc_function`: for a path that crosses a strip near its axis there is a continuous function that is close to the second coordinate and vanishes only on the path.
* `RobustSquare.arcs`: a robust square persists for four paths near the leaves; they need not be graphs over the angle.
* `Packet`: the hypothesis `eq:packet`; `level_near`: a point near the curve `r = lam g(θ)` has a level near `log lam`.
* `packet_square`, `packet_steep`: if `log g` has steep pairs of both directions in every interval, every set that satisfies `eq:packet` for `g` contains a square.
* `no_fractal_packet`: no square-free Jordan curve satisfies `eq:packet` for the explicit shape `g = exp(∑ 2⁻ⁿ √|sin 3ⁿ θ|)`.
* `allcont`: Theorem `thm:allcont`, from the propagation lemma.

Assumed (typed hypotheses)
* Brouwer's fixed point theorem for boxes in `ℝ⁴` (`BrouwerBox 4`), in all results on squares.
* `Propagation`, only in `allcont`: the propagation lemma `lem:propag` in the special case that `log g` is a monotone function plus a linear one on some interval.  Its proof in
  the manuscript uses Theorem `thm:allshapes`; it is NOT formalized.

Differences from the text.  No mapping degree is used; the sign of the function in `arc_function` is defined with paths in the complement of the arc.
`Packet`, `packet_square` and `packet_steep` are about an arbitrary set in place of a Jordan curve, and the arcs in `Packet` need not be injective; both make the results
stronger.  An arc that winds twice is a path with continuous polar coordinates whose angle changes by at least `4π`; one turn and a bit more would be enough.

Examples.  `packet_leaves`: a countable union of closed curves satisfies `Packet` for any given `g`, so `packet_steep` is not vacuous.  No example of a Jordan curve with `Packet` is
constructed here; the results on Jordan curves say that there is none without squares for the shapes in question.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set Filter Topology
open InscribedSquare

namespace AllShapes

/-! ### A path across a strip separates its two sides -/

theorem dist_segment {q q' k : ℝ × ℝ} (h : k ∈ segment ℝ q q') : dist q k + dist k q' = dist q q' := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have e1 : q - (a • q + b • q') = b • (q - q') := by rw [← eq_sub_iff_add_eq] at hab; rw [hab]; module
  have e2 : a • q + b • q' - q' = a • (q - q') := by rw [← eq_sub_iff_add_eq'] at hab; rw [hab]; module
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← add_mul,
    add_comm b, hab, one_mul]

/-- Two paths that cross a strip in the two directions meet. -/
theorem paths_meet (hB : BrouwerBox 4) {u v h : ℝ} {φ y a b : ℝ → ℝ} (cφ : ContinuousOn φ (Icc 0 1)) (cy : ContinuousOn y (Icc 0 1))
    (ca : ContinuousOn a (Icc 0 1)) (cb : ContinuousOn b (Icc 0 1)) (h0 : φ 0 ≤ u) (h1 : v ≤ φ 1) (hy : ∀ s ∈ Icc (0:ℝ) 1, |y s| ≤ h)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, a t ∈ Icc u v) (hb0 : b 0 ≤ -h) (hb1 : h ≤ b 1) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, φ s = a t ∧ y s = b t := by
  have pr : ∀ i : Fin 4, ∀ x ∈ Icc (0 : Fin 4 → ℝ) 1, x i ∈ Icc (0:ℝ) 1 := fun i x hx => ⟨hx.1 i, hx.2 i⟩
  have cp : ∀ (i : Fin 4) {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → ContinuousOn (fun x : Fin 4 → ℝ => f (x i)) (Icc 0 1) :=
    fun i f hf => hf.comp (continuous_apply i).continuousOn (pr i)
  obtain ⟨x, hx, hz⟩ := Strip.poincare_miranda hB (F := fun x => ![φ (x 0) - a (x 1), b (x 1) - y (x 0), x 2 - 1 / 2, x 3 - 1 / 2])
    (continuousOn_pi.2 fun i => by
      fin_cases i
      · exact (cp 0 cφ).sub (cp 1 ca)
      · exact (cp 1 cb).sub (cp 0 cy)
      · exact Continuous.continuousOn (by simp; fun_prop)
      · exact Continuous.continuousOn (by simp; fun_prop))
    (fun x hx i e => by
      fin_cases i
      · have e : x 0 = 0 := e
        show φ (x 0) - a (x 1) ≤ 0
        rw [e]; linarith [(ha _ (pr 1 x hx)).1]
      · have e : x 1 = 0 := e
        show b (x 1) - y (x 0) ≤ 0
        rw [e]; linarith [(abs_le.1 (hy _ (pr 0 x hx))).1]
      · have e : x 2 = 0 := e
        show x 2 - 1 / 2 ≤ 0
        rw [e]; norm_num
      · have e : x 3 = 0 := e
        show x 3 - 1 / 2 ≤ 0
        rw [e]; norm_num)
    (fun x hx i e => by
      fin_cases i
      · have e : x 0 = 1 := e
        show 0 ≤ φ (x 0) - a (x 1)
        rw [e]; linarith [(ha _ (pr 1 x hx)).2]
      · have e : x 1 = 1 := e
        show 0 ≤ b (x 1) - y (x 0)
        rw [e]; linarith [(abs_le.1 (hy _ (pr 0 x hx))).2]
      · have e : x 2 = 1 := e
        show 0 ≤ x 2 - 1 / 2
        rw [e]; norm_num
      · have e : x 3 = 1 := e
        show 0 ≤ x 3 - 1 / 2
        rw [e]; norm_num)
  have e0 := congrFun hz 0
  have e1 := congrFun hz 1
  simp at e0 e1
  exact ⟨x 0, pr 0 x hx, x 1, pr 1 x hx, by linarith, by linarith⟩

/-- **A function for an arc.**  Let the path `(φ, y)` cross the strip `u ≤ θ ≤ v` within `|y| ≤ h`.  There is a continuous function `G` on the strip that differs from the
second coordinate by at most `3h` and vanishes only on the path.  (`G` is, up to a cut-off, the distance from the path with the sign of the side.) -/
theorem arc_function (hB : BrouwerBox 4) {u v h : ℝ} (huv : u ≤ v) (hh : 0 < h) {φ y : ℝ → ℝ} (cφ : ContinuousOn φ (Icc 0 1))
    (cy : ContinuousOn y (Icc 0 1)) (h0 : φ 0 ≤ u) (h1 : v ≤ φ 1) (hy : ∀ s ∈ Icc (0:ℝ) 1, |y s| ≤ h) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G {q | q.1 ∈ Icc u v} ∧ ∀ q : ℝ × ℝ, q.1 ∈ Icc u v →
      |G q - q.2| ≤ 3 * h ∧ (G q = 0 → ∃ s ∈ Icc (0:ℝ) 1, q = (φ s, y s)) := by
  classical
  set R : Set (ℝ × ℝ) := {q | q.1 ∈ Icc u v} with hR
  have cR : Convex ℝ R := (convex_Icc u v).is_linear_preimage (LinearMap.fst ℝ ℝ ℝ).isLinear
  set K : Set (ℝ × ℝ) := (fun s => (φ s, y s)) '' Icc 0 1 with hK
  have kK : IsCompact K := isCompact_Icc.image_of_continuousOn (cφ.prodMk cy)
  have nK : K.Nonempty := ⟨_, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩
  have yK : ∀ q ∈ K, |q.2| ≤ h := by rintro _ ⟨s, hs, rfl⟩; exact hy s hs
  set top : ℝ × ℝ := (u, 2 * h) with htop
  set P : ℝ × ℝ → Prop := fun q => JoinedIn (R \ K) q top with hP
  set D : ℝ × ℝ → ℝ := fun q => min (Metric.infDist q K) h with hD
  have D0 : ∀ q, 0 ≤ D q := fun q => le_min Metric.infDist_nonneg hh.le
  have Dh : ∀ q, D q ≤ h := fun q => min_le_right _ _
  have DL : ∀ q q', D q - D q' ≤ dist q q' := fun q q' => by
    have := Metric.infDist_le_infDist_add_dist (s := K) (x := q) (y := q')
    rcases le_total (Metric.infDist q' K) h with k | k
    · have e : D q' = Metric.infDist q' K := min_eq_left k
      have := min_le_left (Metric.infDist q K) h
      simp only [hD] at *; linarith
    · have e : D q' = h := min_eq_right k
      have := Dh q; have := dist_nonneg (x := q) (y := q'); linarith
  -- far from the axis
  have far : ∀ q : ℝ × ℝ, 2 * h ≤ |q.2| → D q = h := fun q hq => by
    refine min_eq_right ((Metric.le_infDist nK).2 fun k hk => ?_)
    have k1 := yK k hk
    have k2 : |q.2 - k.2| ≤ dist q k := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have k3 := abs_sub_abs_le_abs_sub q.2 k.2
    linarith
  have offK : ∀ q : ℝ × ℝ, 2 * h ≤ |q.2| → q ∉ K := fun q hq hk => by have := yK q hk; linarith
  have Ptop : ∀ q ∈ R, 2 * h ≤ q.2 → P q := fun q hq h2 => by
    refine JoinedIn.of_segment_subset ?_
    have cT : Convex ℝ (R ∩ {q : ℝ × ℝ | q.2 ∈ Ici (2 * h)}) :=
      cR.inter ((convex_Ici (2 * h)).is_linear_preimage (LinearMap.snd ℝ ℝ ℝ).isLinear)
    refine (cT.segment_subset ⟨hq, h2⟩ ⟨⟨le_rfl, huv⟩, le_rfl⟩).trans fun z hz => ⟨hz.1, offK z ?_⟩
    exact (show 2 * h ≤ z.2 from hz.2).trans (le_abs_self _)
  have Pbot : ∀ q ∈ R, q.2 ≤ -(2 * h) → ¬ P q := fun q hq h2 hj => by
    obtain ⟨γ, hγ⟩ := hj
    have cγ : Continuous γ.extend := γ.continuous_extend
    have mem : ∀ t ∈ Icc (0:ℝ) 1, γ.extend t ∈ R \ K := fun t ht => by rw [γ.extend_apply ht]; exact hγ _
    obtain ⟨s, hs, t, ht, e1, e2⟩ := paths_meet hB (a := fun t => (γ.extend t).1) (b := fun t => (γ.extend t).2) cφ cy
      cγ.fst.continuousOn cγ.snd.continuousOn h0 h1 hy (fun t ht => (mem t ht).1) (by simp; linarith) (by simp [htop]; linarith)
    exact (mem t ht).2 ⟨s, hs, Prod.ext e1 e2⟩
  set σ : ℝ × ℝ → ℝ := fun q => if P q then 1 else -1 with hσ
  have lip : ∀ q ∈ R, ∀ q' ∈ R, |σ q * D q - σ q' * D q'| ≤ dist q q' := fun q hq q' hq' => by
    by_cases hs : ∃ k ∈ segment ℝ q q', k ∈ K
    · obtain ⟨k, hk, hkK⟩ := hs
      have k1 := dist_segment hk
      have k2 : D q ≤ dist q k := (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hkK)
      have k3 : D q' ≤ dist k q' := by rw [dist_comm]; exact (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hkK)
      have k4 := D0 q; have k5 := D0 q'
      rw [abs_le]
      simp only [hσ]; constructor <;> split_ifs <;> linarith
    · push Not at hs
      have j : JoinedIn (R \ K) q q' := JoinedIn.of_segment_subset fun z hz => ⟨cR.segment_subset hq hq' hz, hs z hz⟩
      have e : σ q = σ q' := by
        have : P q ↔ P q' := ⟨fun k => j.symm.trans k, fun k => j.trans k⟩
        simp only [hσ, this]
      have k1 := DL q q'; have k2 := DL q' q
      rw [dist_comm q' q] at k2
      rw [e, abs_le]
      simp only [hσ]; constructor <;> split_ifs <;> linarith
  refine ⟨fun q => σ q * D q + max (q.2 - 2 * h) 0 - max (-q.2 - 2 * h) 0, ?_, fun q hq => ?_⟩
  · refine ContinuousOn.sub (ContinuousOn.add ?_ (Continuous.continuousOn (by fun_prop))) (Continuous.continuousOn (by fun_prop))
    refine Metric.continuousOn_iff.2 fun q hq ε hε => ⟨ε, hε, fun q' hq' hd => ?_⟩
    rw [Real.dist_eq]; exact (lip q' hq' q hq).trans_lt hd
  · have qh := D0 q; have qh' := Dh q
    rcases le_total (2 * h) q.2 with k | k
    · have e : σ q = 1 := ite_eq_left (Ptop q hq k)
      have eD := far q (k.trans (le_abs_self _))
      simp only [e, eD]
      rw [max_eq_left (by linarith : 0 ≤ q.2 - 2 * h), max_eq_right (by linarith : -q.2 - 2 * h ≤ 0)]
      refine ⟨by rw [abs_le]; constructor <;> linarith, fun h => by linarith⟩
    rcases le_total q.2 (-(2 * h)) with k' | k'
    · have e : σ q = -1 := ite_eq_right (Pbot q hq k')
      have eD := far q (by rw [abs_of_nonpos (by linarith)]; linarith)
      simp only [e, eD]
      rw [max_eq_right (by linarith : q.2 - 2 * h ≤ 0), max_eq_left (by linarith : 0 ≤ -q.2 - 2 * h)]
      refine ⟨by rw [abs_le]; constructor <;> linarith, fun h => by linarith⟩
    · simp only []
      rw [max_eq_right (by linarith : q.2 - 2 * h ≤ 0), max_eq_right (by linarith : -q.2 - 2 * h ≤ 0)]
      have hσ1 : σ q = 1 ∨ σ q = -1 := by simp only [hσ]; split_ifs <;> simp
      refine ⟨by rw [abs_le]; rcases hσ1 with e | e <;> rw [e] <;> constructor <;> linarith, fun hz => ?_⟩
      have hD0 : D q = 0 := by rcases hσ1 with e | e <;> rw [e] at hz <;> linarith
      have hi : Metric.infDist q K = 0 := by
        rcases min_choice (Metric.infDist q K) h with e | e
        · rw [← e]; exact hD0
        · have : D q = h := e
          linarith
      obtain ⟨s, hs, e⟩ := (kK.isClosed.mem_iff_infDist_zero nK).2 hi
      exact ⟨s, hs, e.symm⟩

/-! ### Robust squares and arcs -/

/-- **The remark on stable squares, for a robust square.**  There are levels `c 0, ..., c 3` and `ε > 0` such that any four paths
`r = e^{ρ_k(s)}`, `θ = φ_k(s)` that cross the sector `u ≤ θ ≤ v` in the `ε`-neighbourhoods of the leaves with the levels `c k` contain the
vertices of a square, one on each path.  The paths need not be graphs over the angle, and they may have common points. -/
theorem RobustSquare.arcs (hB : BrouwerBox 4) {H : ℝ → ℝ} (cH : Continuous H) {u v τ : ℝ} (huv : u ≤ v) (h : RobustSquare H u v τ) :
    ∃ c : Fin 4 → ℝ, (∀ k, c k ∈ Ioo 0 τ) ∧ ∃ ε > 0, ∀ ρ φ : Fin 4 → ℝ → ℝ, (∀ k, ContinuousOn (ρ k) (Icc 0 1)) →
      (∀ k, ContinuousOn (φ k) (Icc 0 1)) → (∀ k, φ k 0 ≤ u ∧ v ≤ φ k 1 ∨ φ k 1 ≤ u ∧ v ≤ φ k 0) →
      (∀ k, ∀ s ∈ Icc (0:ℝ) 1, |ρ k s - H (φ k s) - c k| ≤ ε) → ∃ s : Fin 4 → ℝ, (∀ k, s k ∈ Icc (0:ℝ) 1) ∧
        IsSquare4 (Spiral.polar (Real.exp (ρ 0 (s 0))) (φ 0 (s 0))) (Spiral.polar (Real.exp (ρ 1 (s 1))) (φ 1 (s 1)))
          (Spiral.polar (Real.exp (ρ 2 (s 2))) (φ 2 (s 2))) (Spiral.polar (Real.exp (ρ 3 (s 3))) (φ 3 (s 3))) := by
  obtain ⟨c, hc, ε, hε, h⟩ := h
  refine ⟨c, hc, ε / 3, by positivity, fun ρ φ cρ cφ cr hn => ?_⟩
  have G : ∀ k, ∃ G : ℝ × ℝ → ℝ, ContinuousOn G {q | q.1 ∈ Icc u v} ∧ ∀ q : ℝ × ℝ, q.1 ∈ Icc u v →
      |G q - q.2| ≤ ε ∧ (G q = 0 → ∃ s ∈ Icc (0:ℝ) 1, q = (φ k s, ρ k s - H (φ k s) - c k)) := fun k => by
    have cy : ContinuousOn (fun s => ρ k s - H (φ k s) - c k) (Icc 0 1) := ((cρ k).sub (cH.comp_continuousOn (cφ k))).sub continuousOn_const
    rcases cr k with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · obtain ⟨G, cG, hG⟩ := arc_function hB huv (by positivity : 0 < ε / 3) (cφ k) cy h0 h1 (hn k)
      exact ⟨G, cG, fun q hq => ⟨(hG q hq).1.trans (by linarith), (hG q hq).2⟩⟩
    · have m : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have cm : ContinuousOn (fun s : ℝ => 1 - s) (Icc 0 1) := Continuous.continuousOn (by fun_prop)
      obtain ⟨G, cG, hG⟩ := arc_function hB huv (by positivity : 0 < ε / 3) ((cφ k).comp cm m) (cy.comp cm m) (by simpa using h0) (by simpa using h1)
        fun s hs => hn k _ (m hs)
      refine ⟨G, cG, fun q hq => ⟨(hG q hq).1.trans (by linarith), fun e => ?_⟩⟩
      obtain ⟨s, hs, e⟩ := (hG q hq).2 e
      exact ⟨1 - s, m hs, e⟩
  choose G cG hG using G
  obtain ⟨z, hz, sq⟩ := h (fun k p => G k (p.2, p.1 - H p.2 - c k))
    (fun k => (cG k).comp (Continuous.continuousOn (by fun_prop)) fun p hp => hp.1) (fun k p hp => (hG k _ hp.1).1)
  have e : ∀ k, ∃ s ∈ Icc (0:ℝ) 1, φ k s = (z k).2 ∧ ρ k s = (z k).1 := fun k => by
    obtain ⟨s, hs, e⟩ := (hG k _ (hz k).1.1).2 (hz k).2
    rw [Prod.mk.injEq] at e
    refine ⟨s, hs, e.1.symm, ?_⟩
    have := e.2; rw [← e.1] at this; linarith
  choose s hs e1 e2 using e
  exact ⟨s, hs, by simp only [e1, e2]; exact sq⟩

/-! ### Homothetic packets on the scales of a set -/

/-- `S` is a similarity of the plane, `z ↦ w z + t` or `z ↦ w z̄ + t` with `w = a + b i ≠ 0`. -/
def IsSim (S : Plane → Plane) : Prop := ∃ a b e f : ℝ, a ^ 2 + b ^ 2 ≠ 0 ∧
  ((∀ p, S p = (a * p.1 - b * p.2 + e, b * p.1 + a * p.2 + f)) ∨ ∀ p, S p = (a * p.1 + b * p.2 + e, b * p.1 - a * p.2 + f))

/-- A similar copy of `X` contains a square only if `X` does. -/
theorem IsSim.inscribes {S : Plane → Plane} (hS : IsSim S) {X : Set Plane} (h : InscribesSquare (S '' X)) : InscribesSquare X := by
  obtain ⟨a, b, e, f, hn, hS⟩ := hS
  obtain ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, _, ⟨C, hC, rfl⟩, _, ⟨D, hD, rfl⟩, u, v, huv, h1, h2, h3⟩ := h
  have cancel : ∀ x y : ℝ, a * x - b * y = 0 → b * x + a * y = 0 → x = 0 ∧ y = 0 := fun x y k1 k2 => by
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_left hn; linear_combination a * k1 + b * k2
    · refine (mul_eq_zero.1 ?_).resolve_left hn; linear_combination a * k2 - b * k1
  rcases hS with hS | hS
  · simp only [hS, Prod.mk.injEq] at h1 h2 h3
    refine ⟨A, hA, B, hB, C, hC, D, hD, B.1 - A.1, B.2 - A.2, fun k => huv ?_, Prod.ext (by ring) (by ring), ?_, ?_⟩
    · simp only [Prod.mk.injEq] at k ⊢
      exact ⟨by linear_combination a * k.1 - b * k.2 - h1.1, by linear_combination b * k.1 + a * k.2 - h1.2⟩
    · obtain ⟨k1, k2⟩ := cancel (C.1 - (A.1 + (B.1 - A.1) - (B.2 - A.2))) (C.2 - (A.2 + (B.2 - A.2) + (B.1 - A.1)))
        (by linear_combination h2.1 - h1.1 + h1.2) (by linear_combination h2.2 - h1.2 - h1.1)
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
    · obtain ⟨k1, k2⟩ := cancel (D.1 - (A.1 - (B.2 - A.2))) (D.2 - (A.2 + (B.1 - A.1)))
        (by linear_combination h3.1 + h1.2) (by linear_combination h3.2 - h1.1)
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  · simp only [hS, Prod.mk.injEq] at h1 h2 h3
    refine ⟨A, hA, D, hD, C, hC, B, hB, D.1 - A.1, D.2 - A.2, fun k => huv ?_, Prod.ext (by ring) (by ring), ?_, ?_⟩
    · simp only [Prod.mk.injEq] at k ⊢
      exact ⟨by linear_combination b * k.1 - a * k.2 - h3.2, by linear_combination -a * k.1 - b * k.2 + h3.1⟩
    · obtain ⟨k1, k2⟩ := cancel (C.1 - (A.1 + (D.1 - A.1) - (D.2 - A.2))) (-(C.2 - (A.2 + (D.2 - A.2) + (D.1 - A.1))))
        (by linear_combination h2.1 - h3.1 - h3.2) (by linear_combination h2.2 - h3.2 + h3.1)
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
    · obtain ⟨k1, k2⟩ := cancel (B.1 - (A.1 - (D.2 - A.2))) (-(B.2 - (A.2 + (D.1 - A.1))))
        (by linear_combination h1.1 - h3.2) (by linear_combination h1.2 + h3.1)
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)

/-- `X` contains an arc in the `h`-neighbourhood of the curve `r = lam g(θ)` that winds twice around it: a path with continuous polar coordinates
`r(s) > 0`, `φ(s)`, `0 ≤ s ≤ 1`, whose angle changes by at least `4π` in one of the two directions. -/
def WindsTwice (X : Set Plane) (g : ℝ → ℝ) (lam h : ℝ) : Prop := ∃ r φ : ℝ → ℝ, ContinuousOn r (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
  (∀ s ∈ Icc (0:ℝ) 1, 0 < r s ∧ Spiral.polar (r s) (φ s) ∈ X ∧ ∃ θ, sqd (Spiral.polar (r s) (φ s)) (Spiral.polar (lam * g θ) θ) < h ^ 2) ∧
  4 * Real.pi ≤ |φ 1 - φ 0|

/-- **The hypothesis `eq:packet`** for a set `X`, maps `S n` (similarities in the applications) and a shape `g`: there is `τ > 0` such that for every finite set
`Λ ⊆ [1, 1 + τ]` and every `h > 0` there are infinitely many `n` for which `S n (X)` contains, for every `lam ∈ Λ`, an arc in the `h`-neighbourhood of the
curve `r = lam g(θ)` that winds twice around it. -/
def Packet (X : Set Plane) (S : ℕ → Plane → Plane) (g : ℝ → ℝ) : Prop := ∃ τ > 0, ∀ Λ : Finset ℝ, (∀ lam ∈ Λ, lam ∈ Icc 1 (1 + τ)) →
  ∀ h > 0, ∃ᶠ n in atTop, ∀ lam ∈ Λ, WindsTwice (S n '' X) g lam h

/-- `|z - w|² = (r - x)² + 2 r x (1 - cos (φ - θ))` in polar coordinates. -/
theorem sqd_polar (r x φ θ : ℝ) : sqd (Spiral.polar r φ) (Spiral.polar x θ) = (r - x) ^ 2 + 2 * r * x * (1 - Real.cos (φ - θ)) := by
  simp only [sqd, Spiral.polar, Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ + x ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Points near the curve `r = lam g(θ)` have a level close to `log lam`. -/
theorem level_near {g : ℝ → ℝ} (cg : Continuous g) (pos : ∀ θ, 0 < g θ) (per : Function.Periodic g (2 * Real.pi)) {lam ε : ℝ} (hl : 0 < lam)
    (hε : 0 < ε) : ∃ h > 0, ∀ r φ θ : ℝ, 0 < r → sqd (Spiral.polar r φ) (Spiral.polar (lam * g θ) θ) < h ^ 2 →
      |Real.log r - Real.log (g φ) - Real.log lam| ≤ ε := by
  have hpi := Real.pi_pos
  have red : ∀ φ : ℝ, ∃ n : ℤ, φ - n * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := fun φ => by
    refine ⟨toIcoDiv Real.two_pi_pos 0 φ, ?_⟩
    have := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 φ
    rw [zsmul_eq_mul, zero_add] at this
    exact ⟨this.1, this.2.le⟩
  -- bounds for `g`
  have ne : (Icc 0 (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨θ₁, -, h1⟩ := isCompact_Icc.exists_isMinOn ne cg.continuousOn
  obtain ⟨θ₂, -, h2⟩ := isCompact_Icc.exists_isMaxOn ne cg.continuousOn
  have lo : ∀ φ, g θ₁ ≤ g φ := fun φ => by obtain ⟨n, hn⟩ := red φ; have := h1 hn; rwa [mem_ofPred_eq, per.sub_int_mul_eq] at this
  have up : ∀ φ, g φ ≤ g θ₂ := fun φ => by obtain ⟨n, hn⟩ := red φ; have := h2 hn; rwa [mem_ofPred_eq, per.sub_int_mul_eq] at this
  set η := lam * g θ₁ * (min ε 1 / 2) with hη
  have η0 : 0 < η := mul_pos (mul_pos hl (pos _)) (by positivity)
  -- closeness of the radii
  obtain ⟨h, hh, hh1, key⟩ : ∃ h > 0, h ≤ 1 ∧ ∀ r ∈ Icc 0 (lam * g θ₂ + 1), ∀ φ ∈ Icc 0 (2 * Real.pi), ∀ θ ∈ Icc 0 (2 * Real.pi),
      sqd (Spiral.polar r φ) (Spiral.polar (lam * g θ) θ) < h ^ 2 → |r - lam * g φ| < η := by
    set E : Set (ℝ × ℝ × ℝ) := (Icc 0 (lam * g θ₂ + 1) ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) ∩ {p | η ≤ |p.1 - lam * g p.2.1|} with hE
    have kE : IsCompact E := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right (isClosed_le (by fun_prop) (by fun_prop))
    have cF : Continuous fun p : ℝ × ℝ × ℝ => sqd (Spiral.polar p.1 p.2.1) (Spiral.polar (lam * g p.2.2) p.2.2) := by
      simp only [sqd, Spiral.polar]; fun_prop
    rcases E.eq_empty_or_nonempty with e | e
    · refine ⟨1, one_pos, le_rfl, fun r hr φ hφ θ hθ _ => ?_⟩
      by_contra hc
      exact (e ▸ (⟨⟨hr, hφ, hθ⟩, not_lt.1 hc⟩ : (r, φ, θ) ∈ E) : (r, φ, θ) ∈ (∅ : Set (ℝ × ℝ × ℝ)))
    · obtain ⟨q, hq, hm⟩ := kE.exists_isMinOn e cF.continuousOn
      have d0 : 0 < sqd (Spiral.polar q.1 q.2.1) (Spiral.polar (lam * g q.2.2) q.2.2) := by
        obtain ⟨⟨hr, -, -⟩, hq⟩ := hq
        have x0 : 0 < lam * g q.2.2 := mul_pos hl (pos _)
        have c0 := Real.cos_le_one (q.2.1 - q.2.2)
        rw [sqd_polar]
        have t2 : 0 ≤ 2 * q.1 * (lam * g q.2.2) * (1 - Real.cos (q.2.1 - q.2.2)) :=
          mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hr.1) x0.le) (sub_nonneg.2 c0)
        by_contra hc
        push Not at hc
        have t1 : q.1 = lam * g q.2.2 := by nlinarith [sq_nonneg (q.1 - lam * g q.2.2)]
        have t3 : Real.cos (q.2.1 - q.2.2) = 1 := by
          rw [t1] at hc
          by_contra hne
          have : 0 < 1 - Real.cos (q.2.1 - q.2.2) := sub_pos.2 (lt_of_le_of_ne c0 hne)
          have := mul_pos (mul_pos (mul_pos two_pos x0) x0) this
          linarith [sq_nonneg (lam * g q.2.2 - lam * g q.2.2)]
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 t3
        have t4 : g q.2.1 = g q.2.2 := by rw [show q.2.1 = q.2.2 + n * (2 * Real.pi) by linarith, per.int_mul n]
        have hq : η ≤ |q.1 - lam * g q.2.1| := hq
        rw [t4, ← t1, sub_self, abs_zero] at hq
        linarith
      set d := sqd (Spiral.polar q.1 q.2.1) (Spiral.polar (lam * g q.2.2) q.2.2)
      refine ⟨min 1 √d, lt_min one_pos (Real.sqrt_pos.2 d0), min_le_left _ _, fun r hr φ hφ θ hθ hlt => ?_⟩
      by_contra hc
      have k : d ≤ sqd (Spiral.polar r φ) (Spiral.polar (lam * g θ) θ) := hm (⟨⟨hr, hφ, hθ⟩, not_lt.1 hc⟩ : (r, φ, θ) ∈ E)
      have k2 : (min 1 √d) ^ 2 ≤ √d ^ 2 := pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
      rw [Real.sq_sqrt d0.le] at k2
      linarith
  refine ⟨h, hh, fun r φ θ hr hd => ?_⟩
  obtain ⟨n, hn⟩ := red φ
  obtain ⟨j, hj⟩ := red θ
  have x0 : 0 < lam * g θ := mul_pos hl (pos _)
  have hr1 : r ≤ lam * g θ₂ + 1 := by
    rw [sqd_polar] at hd
    have t2 : 0 ≤ 2 * r * (lam * g θ) * (1 - Real.cos (φ - θ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hr.le) x0.le) (sub_nonneg.2 (Real.cos_le_one _))
    have t1 : (r - lam * g θ) ^ 2 < 1 ^ 2 := by nlinarith
    have := (abs_lt.1 (abs_lt_of_sq_lt_sq t1 zero_le_one)).2
    nlinarith [mul_le_mul_of_nonneg_left (up θ) hl.le]
  have k := key r ⟨hr.le, hr1⟩ _ hn _ hj (by
    rw [per.sub_int_mul_eq]
    simpa only [Spiral.polar, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi] using hd)
  rw [per.sub_int_mul_eq] at k
  -- closeness of the logarithms
  have y0 : 0 < lam * g φ := mul_pos hl (pos _)
  have e : Real.log r - Real.log (g φ) - Real.log lam = Real.log (r / (lam * g φ)) := by
    rw [Real.log_div hr.ne' y0.ne', Real.log_mul hl.ne' (pos φ).ne']; ring
  have ε1 : 0 < min ε 1 := by positivity
  have ε2 := min_le_left ε 1
  have ε3 := min_le_right ε 1
  have k1 : η ≤ lam * g φ * (min ε 1 / 2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lo φ) hl.le) (by positivity)
  obtain ⟨k2, k3⟩ := abs_lt.1 k
  have q1 : r / (lam * g φ) ≤ 1 + min ε 1 / 2 := by rw [div_le_iff₀ y0]; linarith
  have q2 : 1 - min ε 1 / 2 ≤ r / (lam * g φ) := by rw [le_div_iff₀ y0]; linarith
  have q0 : 0 < r / (lam * g φ) := div_pos hr y0
  rw [e, abs_le]
  constructor
  · have l1 := Real.one_sub_inv_le_log_of_pos q0
    have l2 : (r / (lam * g φ))⁻¹ ≤ 1 + min ε 1 := by
      rw [inv_le_comm₀ q0 (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    linarith
  · linarith [Real.log_le_sub_one_of_pos q0]

/-- An angle that changes by at least `4π` passes some translate of every interval of length at most `2π`. -/
theorem exists_shift {x y u v : ℝ} (huv : v ≤ u + 2 * Real.pi) (h : 4 * Real.pi ≤ |y - x|) :
    ∃ n : ℤ, x - n * (2 * Real.pi) ≤ u ∧ v ≤ y - n * (2 * Real.pi) ∨ y - n * (2 * Real.pi) ≤ u ∧ v ≤ x - n * (2 * Real.pi) := by
  have key : ∀ x : ℝ, ∃ n : ℤ, x - n * (2 * Real.pi) ≤ u ∧ u - 2 * Real.pi ≤ x - n * (2 * Real.pi) := fun x => by
    have := Real.pi_pos
    refine ⟨⌈(x - u) / (2 * Real.pi)⌉, ?_, ?_⟩
    · have := Int.le_ceil ((x - u) / (2 * Real.pi)); rw [div_le_iff₀ (by positivity)] at this; linarith
    · have k := (Int.ceil_lt_add_one ((x - u) / (2 * Real.pi))).le
      have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 2 * Real.pi)
      rw [add_mul, div_mul_cancel₀ _ (by positivity)] at this; linarith
  rcases le_abs.1 h with h | h
  · obtain ⟨n, h1, h2⟩ := key x; exact ⟨n, Or.inl ⟨h1, by linarith⟩⟩
  · obtain ⟨n, h1, h2⟩ := key y; exact ⟨n, Or.inr ⟨h1, by linarith⟩⟩

/-- **The passage to arcs.**  If `log g` has a robust square for every width `τ`, every set `X` that satisfies `eq:packet` for `g` contains a square. -/
theorem packet_square (hB : BrouwerBox 4) {g : ℝ → ℝ} (cg : Continuous g) (pos : ∀ θ, 0 < g θ) (per : Function.Periodic g (2 * Real.pi))
    (hr : ∀ τ > 0, ∃ u v, u < v ∧ v ≤ u + 1 ∧ RobustSquare (fun θ => Real.log (g θ)) u v τ) {X : Set Plane} {S : ℕ → Plane → Plane}
    (hS : ∀ n, IsSim (S n)) (hP : Packet X S g) : InscribesSquare X := by
  obtain ⟨τ, hτ, hP⟩ := hP
  obtain ⟨u, v, huv, huv1, hr⟩ := hr (Real.log (1 + τ)) (Real.log_pos (by linarith))
  obtain ⟨c, hc, ε, hε, hr⟩ := hr.arcs hB (cg.log fun θ => (pos θ).ne') huv.le
  have hl : ∀ k, ∃ h > 0, ∀ r φ θ : ℝ, 0 < r → sqd (Spiral.polar r φ) (Spiral.polar (Real.exp (c k) * g θ) θ) < h ^ 2 →
      |Real.log r - Real.log (g φ) - c k| ≤ ε := fun k => by
    simpa using level_near cg pos per (Real.exp_pos (c k)) hε
  choose h hh hl using hl
  set m := min (min (h 0) (h 1)) (min (h 2) (h 3)) with hm
  have m0 : 0 < m := lt_min (lt_min (hh 0) (hh 1)) (lt_min (hh 2) (hh 3))
  have mk : ∀ k, m ≤ h k := fun k => by
    fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n, hn⟩ := (hP (Finset.univ.image fun k => Real.exp (c k)) (fun lam hlam => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hlam
    refine ⟨Real.one_le_exp (hc k).1.le, ?_⟩
    rw [← Real.exp_log (by linarith : 0 < 1 + τ)]; exact Real.exp_le_exp.2 (hc k).2.le) m m0).exists
  have hn := fun k => hn (Real.exp (c k)) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  choose r φ cr cφ hrφ hw using hn
  have hpi := Real.pi_gt_three
  choose j hj using fun k => exists_shift (u := u) (v := v) (by linarith) (hw k)
  obtain ⟨s, hs, sq⟩ := hr (fun k s => Real.log (r k s)) (fun k s => φ k s - j k * (2 * Real.pi))
    (fun k => (cr k).log fun s hs => (hrφ k s hs).1.ne') (fun k => (cφ k).sub continuousOn_const) hj
    (fun k s hs => by
      obtain ⟨h1, -, θ, h2⟩ := hrφ k s hs
      show |Real.log (r k s) - Real.log (g (φ k s - j k * (2 * Real.pi))) - c k| ≤ ε
      rw [per.sub_int_mul_eq]
      exact hl k _ _ θ h1 (h2.trans_le (pow_le_pow_left₀ m0.le (mk k) 2)))
  refine (hS n).inscribes ⟨_, ?_, _, ?_, _, ?_, _, ?_, sq⟩ <;>
    · rw [Real.exp_log (hrφ _ _ (hs _)).1, Spiral.polar, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      exact (hrφ _ _ (hs _)).2.1

/-- **Rough shapes.**  If `log g` has in every interval pairs of both directions that are steeper than every given slope, every set that satisfies
`eq:packet` for `g` contains a square. -/
theorem packet_steep (hB : BrouwerBox 4) {g : ℝ → ℝ} (cg : Continuous g) (pos : ∀ θ, 0 < g θ) (per : Function.Periodic g (2 * Real.pi))
    (steep : ∀ u v, u < v → Steep (fun θ => Real.log (g θ)) u v 1 ∧ Steep (fun θ => Real.log (g θ)) u v (-1)) {X : Set Plane}
    {S : ℕ → Plane → Plane} (hS : ∀ n, IsSim (S n)) (hP : Packet X S g) : InscribesSquare X :=
  packet_square hB cg pos per (fun _ hτ => robust_square_all hB (cg.log fun θ => (pos θ).ne') (fun θ => by simp only [per θ]) steep hτ) hS hP

/-- **An explicit shape**: no square-free Jordan curve satisfies `eq:packet` for `g = exp(∑ 2⁻ⁿ √|sin 3ⁿ θ|)`. -/
theorem no_fractal_packet (hB : BrouwerBox 4) (γ : JordanCurve) (hγ : ¬ InscribesSquare (range γ.toFun)) {S : ℕ → Plane → Plane}
    (hS : ∀ n, IsSim (S n)) : ¬ Packet (range γ.toFun) S (fun θ => Real.exp (fractal θ)) := fun hP =>
  hγ (packet_square hB (Real.continuous_exp.comp continuous_fractal) (fun θ => Real.exp_pos _) (fun θ => by
    show Real.exp (fractal (θ + 2 * Real.pi)) = Real.exp (fractal θ); rw [periodic_fractal θ]) (fun τ hτ => by simpa using robust_square_fractal hB hτ) hS hP)

/-- **The propagation lemma `lem:propag`, as a hypothesis**, in the special case that is needed.  If a square-free Jordan curve satisfies `eq:packet` for a
continuous `2π`-periodic `g > 0`, and on some interval of positive length `log g` is a monotone function plus a linear one, then `g` is constant.  (The lemma of the
manuscript has the weaker assumption that `log g` has bounded variation on the interval.)  For a Jordan curve `Packet` implies `eq:packet` with injective arcs:
for two different `lam` and small `h` each path omits a point of the curve, so it runs in an arc, and the part of this arc between its ends turns by at least
`4π`. So this statement follows from the lemma of the manuscript.  It is NOT proved in Lean; its proof in the manuscript uses Theorem
`thm:allshapes`. -/
def Propagation : Prop := ∀ (γ : JordanCurve) (S : ℕ → Plane → Plane) (g : ℝ → ℝ), ¬ InscribesSquare (range γ.toFun) → (∀ n, IsSim (S n)) →
  Continuous g → (∀ θ, 0 < g θ) → Function.Periodic g (2 * Real.pi) → Packet (range γ.toFun) S g → ∀ u v, u < v →
  ((∃ K, AntitoneOn (fun θ => Real.log (g θ) - K * θ) (Icc u v)) ∨ ∃ K, MonotoneOn (fun θ => Real.log (g θ) + K * θ) (Icc u v)) →
  ∃ c, ∀ θ, g θ = c

/-- **Theorem `thm:allcont`** (all continuous shapes), from Brouwer's fixed point theorem and the propagation lemma: if a square-free Jordan curve satisfies
`eq:packet` for a continuous `2π`-periodic `g > 0`, then `g` is constant. -/
theorem allcont (hB : BrouwerBox 4) (hprop : Propagation) (γ : JordanCurve) (hγ : ¬ InscribesSquare (range γ.toFun)) {S : ℕ → Plane → Plane}
    (hS : ∀ n, IsSim (S n)) {g : ℝ → ℝ} (cg : Continuous g) (pos : ∀ θ, 0 < g θ) (per : Function.Periodic g (2 * Real.pi))
    (hP : Packet (range γ.toFun) S g) : ∃ c, ∀ θ, g θ = c := by
  by_contra hc
  refine hγ (packet_steep hB cg pos per (fun u v huv => ?_) hS hP)
  have k := hprop γ S g hγ hS cg pos per hP u v huv
  obtain ⟨k1, k2⟩ := steep_or (H := fun θ => Real.log (g θ)) (u := u) (v := v)
  exact ⟨k1.resolve_right fun h => hc (k (Or.inl h)), k2.resolve_right fun h => hc (k (Or.inr h))⟩

/-! ### Examples -/

/-- The union of the curves `r = q g(θ)`, `q > 0` rational. -/
def rationalLeaves (g : ℝ → ℝ) : Set Plane := {p | ∃ q : ℚ, 0 < q ∧ ∃ θ, p = Spiral.polar (q * g θ) θ}

theorem isSim_id : IsSim id := ⟨1, 0, 0, 0, by norm_num, Or.inl fun p => by simp⟩

/-- `Packet` holds for the countable union `rationalLeaves g`, for every shape `g`. -/
theorem packet_leaves {g : ℝ → ℝ} (cg : Continuous g) (pos : ∀ θ, 0 < g θ) : Packet (rationalLeaves g) (fun _ => id) g := by
  refine ⟨1, one_pos, fun Λ hΛ h hh => Frequently.of_forall fun _ lam hlam => ?_⟩
  have l1 := (hΛ lam hlam).1
  have hpi := Real.pi_pos
  obtain ⟨θ₂, -, h2⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, by positivity⟩ : (Icc 0 (4 * Real.pi)).Nonempty) cg.continuousOn
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show lam < lam + h / g θ₂ by have := div_pos hh (pos θ₂); linarith)
  have q0 : (0:ℝ) < q := by linarith
  refine ⟨fun s => q * g (4 * Real.pi * s), fun s => 4 * Real.pi * s, Continuous.continuousOn (by fun_prop), Continuous.continuousOn (by fun_prop),
    fun s hs => ⟨mul_pos q0 (pos _), ?_, 4 * Real.pi * s, ?_⟩, by simp [abs_of_pos hpi]⟩
  · rw [image_id]; exact ⟨q, by exact_mod_cast q0, _, rfl⟩
  · rw [sqd_polar, sub_self, Real.cos_zero, sub_self, mul_zero, add_zero]
    have k : g (4 * Real.pi * s) ≤ g θ₂ := h2 ⟨by have := hs.1; positivity, by nlinarith [hs.2]⟩
    have k0 := pos (4 * Real.pi * s)
    have k1 : (q - lam) * g θ₂ < h := by rw [← lt_div_iff₀ (pos θ₂)]; linarith
    have k2 : (q - lam) * g (4 * Real.pi * s) ≤ (q - lam) * g θ₂ := mul_le_mul_of_nonneg_left k (by linarith)
    rw [← sub_mul]
    exact pow_lt_pow_left₀ (by linarith) (mul_nonneg (by linarith) k0.le) two_ne_zero

/-- `packet_square` applies to the rational leaves of the shape `fractal`: they contain a square. -/
example (hB : BrouwerBox 4) : InscribesSquare (rationalLeaves fun θ => Real.exp (fractal θ)) :=
  packet_steep hB (Real.continuous_exp.comp continuous_fractal) (fun θ => Real.exp_pos _)
    (fun θ => by show Real.exp (fractal (θ + 2 * Real.pi)) = Real.exp (fractal θ); rw [periodic_fractal θ])
    (fun u v h => by simpa using ⟨steep_fractal h (Or.inl rfl), steep_fractal h (Or.inr rfl)⟩) (fun _ => isSim_id)
    (packet_leaves (Real.continuous_exp.comp continuous_fractal) fun θ => Real.exp_pos _)

/-- `paths_meet` for two segments. -/
example (hB : BrouwerBox 4) : ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, s = 1 / 3 ∧ (0:ℝ) = 2 * t - 1 :=
  paths_meet hB (u := 0) (v := 1) (h := 1) (φ := fun s => s) (y := fun _ => 0) (a := fun _ => 1 / 3) (b := fun t => 2 * t - 1)
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) le_rfl le_rfl (by simp) (fun _ _ => ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)

/-- `arc_function` for a path that runs back and forth: `φ(s) = s + sin(8πs)/2`, `y(s) = s/10`, across `[1/10, 9/10]`. -/
example (hB : BrouwerBox 4) : ∃ G : ℝ × ℝ → ℝ, ContinuousOn G {q | q.1 ∈ Icc (1 / 10 : ℝ) (9 / 10)} ∧ ∀ q : ℝ × ℝ, q.1 ∈ Icc (1 / 10 : ℝ) (9 / 10) →
    |G q - q.2| ≤ 3 * (1 / 10) ∧ (G q = 0 → ∃ s ∈ Icc (0:ℝ) 1, q = (s + Real.sin (8 * Real.pi * s) / 2, s / 10)) :=
  arc_function hB (by norm_num) (by norm_num) (φ := fun s => s + Real.sin (8 * Real.pi * s) / 2) (y := fun s => s / 10)
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) (by simp)
    (by
      have : Real.sin (8 * Real.pi * 1) = 0 := by
        rw [show 8 * Real.pi * 1 = ((8 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
      show (9 / 10 : ℝ) ≤ 1 + Real.sin (8 * Real.pi * 1) / 2
      rw [this]; norm_num)
    (fun s hs => by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])

/-- `RobustSquare.arcs` for the shape `fractal`: all hypotheses are satisfied by the leaves with the levels `c k` themselves. -/
example (hB : BrouwerBox 4) : ∃ c : Fin 4 → ℝ, (∀ k, c k ∈ Ioo 0 1) ∧ ∃ t : Fin 4 → ℝ,
    IsSquare4 (Spiral.polar (Real.exp (fractal (t 0) + c 0)) (t 0)) (Spiral.polar (Real.exp (fractal (t 1) + c 1)) (t 1))
      (Spiral.polar (Real.exp (fractal (t 2) + c 2)) (t 2)) (Spiral.polar (Real.exp (fractal (t 3) + c 3)) (t 3)) := by
  obtain ⟨u, v, huv, -, h⟩ := robust_square_fractal hB one_pos
  obtain ⟨c, hc, ε, hε, h⟩ := h.arcs hB continuous_fractal huv.le
  have cp : Continuous fun s : ℝ => u + s * (v - u) := by fun_prop
  obtain ⟨s, -, sq⟩ := h (fun k s => fractal (u + s * (v - u)) + c k) (fun _ s => u + s * (v - u))
    (fun k => ((continuous_fractal.comp cp).add continuous_const).continuousOn) (fun _ => cp.continuousOn)
    (fun _ => Or.inl ⟨by simp, by simp⟩) (fun k s _ => by simpa using hε.le)
  exact ⟨c, hc, fun k => u + s k * (v - u), sq⟩

end AllShapes

#print axioms AllShapes.paths_meet
#print axioms AllShapes.arc_function
#print axioms AllShapes.RobustSquare.arcs
#print axioms AllShapes.IsSim.inscribes
#print axioms AllShapes.level_near
#print axioms AllShapes.packet_square
#print axioms AllShapes.packet_steep
#print axioms AllShapes.no_fractal_packet
#print axioms AllShapes.allcont
#print axioms AllShapes.packet_leaves
