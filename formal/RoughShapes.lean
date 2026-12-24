module

public import ManyTurns
public import NonRoundRing
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Rough fourfold shapes: a peak and a valley give a small stable square

The core of Theorem `thm:peaks` ("rough shapes") of the manuscript.

* `four_climbers`: four functions `f_k` climb from `0` at `a_k` to `δ` at `b_k`, with values strictly between `0` and `δ` in
  between (`Climbers`; `b_k < a_k` is allowed).  If `a₀ + a₂ - a₁ - a₃ < 0 < b₀ + b₂ - b₁ - b₃`, then there are `s_k` between `a_k` and `b_k`
  and `c ∈ (0, δ)` with `f_k(s_k) = c` and `s₀ + s₂ = s₁ + s₃`.
* `four_climbers_robust`: the solution persists for all continuous functions of `(s, c)` that are uniformly close to
  `f_k(s_k) - c` and to `s₀ + s₂ - s₁ - s₃`.  `four_climbers_hyperplane`: for the first four, closeness on the hyperplane
  `s₀ + s₂ = s₁ + s₃` is enough.
* `rough_shape`: let `H` be continuous with period `π/2`, `r_n → 0`, `r_n/ω_n → 0`, and let `(H(s_n + r_n t) - H(s_n))/ω_n → h(t)` locally
  uniformly.  If `h` has a peak and a valley of the same height with floor `<` base and roof `<` top (`Peak`, `Valley`), then
  for every `τ > 0` there are four levels `c_k ∈ (0, τ)` and `ε > 0` such that any four continuous curves `r = e^{q_k(θ)}` with
  `|q_k - H - c_k| ≤ ε` contain the vertices of a square, one on each curve.
* `rough_shape_extrema`: it is enough that `h` has a strict local maximum and a strict local minimum.
* `rough_example`: the hypotheses of `rough_shape_extrema` can be satisfied.

Assumed: Brouwer's fixed point theorem for boxes in `ℝ⁵` (`BrouwerBox 5`, a typed hypothesis), used through the
Poincaré--Miranda theorem of `StripGap.lean`.  The manuscript uses the mapping degree instead.

Not formalised: the last step of `thm:peaks`, from complete graphs `r = e^{q(θ)}`, `θ ∈ ℝ`, to arbitrary arcs in a thin
neighbourhood of the leaves that wind twice, as in the hypothesis `eq:packet`; and Corollary `cor:fractal`.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set Topology Filter

namespace InscribedSquare.Rough

open Turns Spiral
open Complex (I)

/-! ### Four climbers -/

/-- Where a function that is positive except at `a` is small, the argument is near `a`. -/
theorem near_end {f : ℝ → ℝ} {S : Set ℝ} {a : ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hpos : ∀ s ∈ S, s ≠ a → 0 < f s) {η : ℝ} (hη : 0 < η) : ∃ μ > 0, ∀ s ∈ S, f s ≤ μ → |s - a| ≤ η := by
  have hc : IsCompact (S ∩ {s | η ≤ |s - a|}) := hS.inter_right (isClosed_le continuous_const (by fun_prop))
  rcases (S ∩ {s | η ≤ |s - a|}).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    by_contra hn
    exact (h ▸ (⟨hs, (not_le.1 hn).le⟩ : s ∈ S ∩ {s | η ≤ |s - a|}) : s ∈ (∅ : Set ℝ))
  · obtain ⟨m, hm, hmin⟩ := hc.exists_isMinOn h (hf.mono inter_subset_left)
    have p : 0 < f m := hpos m hm.1 fun e => by
      have := hm.2
      simp only [mem_ofPred_eq, e, sub_self, abs_zero] at this
      linarith
    refine ⟨f m / 2, by positivity, fun s hs hfs => ?_⟩
    by_contra hn
    have : f m ≤ f s := hmin ⟨hs, (not_le.1 hn).le⟩
    linarith

theorem abs_alt4_sub {x y : Fin 4 → ℝ} {η : ℝ} (h : ∀ k, |x k - y k| ≤ η) : |alt4 x - alt4 y| ≤ 4 * η := by
  have h0 := abs_le.1 (h 0); have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2); have h3 := abs_le.1 (h 3)
  unfold alt4
  rw [abs_le]; constructor <;> linarith

/-- The parameters: a point `s k` between `a k` and `b k` for each climber, and a height. -/
def Box (a b : Fin 4 → ℝ) (δ : ℝ) : Set ((Fin 4 → ℝ) × ℝ) :=
  {p | (∀ k, p.1 k ∈ uIcc (a k) (b k)) ∧ p.2 ∈ Icc 0 δ}

/-- `f k` climbs from `0` at `a k` to `δ` at `b k`, with values strictly between `0` and `δ` in between. -/
structure Climbers (f : Fin 4 → ℝ → ℝ) (a b : Fin 4 → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  cont : ∀ k, ContinuousOn (f k) (uIcc (a k) (b k))
  start : ∀ k, f k (a k) = 0
  finish : ∀ k, f k (b k) = δ
  between : ∀ k, ∀ s ∈ uIcc (a k) (b k), s ≠ a k → s ≠ b k → 0 < f k s ∧ f k s < δ

/-- **Four climbers, robust form.** -/
theorem four_climbers_robust (hB : BrouwerBox 5) {f : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ} {δ : ℝ}
    (hf : Climbers f a b δ) (ha : alt4 a < 0) (hb : 0 < alt4 b) :
    ∃ ε > 0, ∀ (G : Fin 4 → (Fin 4 → ℝ) × ℝ → ℝ) (M : (Fin 4 → ℝ) × ℝ → ℝ),
      (∀ k, ContinuousOn (G k) (Box a b δ)) → ContinuousOn M (Box a b δ) →
      (∀ p ∈ Box a b δ, ∀ k, |G k p - (f k (p.1 k) - p.2)| ≤ ε) → (∀ p ∈ Box a b δ, |M p - alt4 p.1| ≤ ε) →
      ∃ p ∈ Box a b δ, 0 < p.2 ∧ p.2 < δ ∧ (∀ k, G k p = 0) ∧ M p = 0 := by
  have hδ := hf.pos
  set g := min (-alt4 a) (alt4 b) with hg
  have g0 : 0 < g := lt_min (by linarith) hb
  have ga : g ≤ -alt4 a := min_le_left _ _
  have gb : g ≤ alt4 b := min_le_right _ _
  have lo : ∀ k, ∃ μ > 0, ∀ s ∈ uIcc (a k) (b k), f k s ≤ μ → |s - a k| ≤ g / 8 := fun k =>
    near_end isCompact_uIcc (hf.cont k) (fun s hs hne => by
      by_cases h : s = b k
      · rw [h, hf.finish]; exact hδ
      · exact (hf.between k s hs hne h).1) (by positivity)
  have hi : ∀ k, ∃ μ > 0, ∀ s ∈ uIcc (a k) (b k), δ - f k s ≤ μ → |s - b k| ≤ g / 8 := fun k =>
    near_end (f := fun s => δ - f k s) isCompact_uIcc (continuousOn_const.sub (hf.cont k)) (fun s hs hne => by
      by_cases h : s = a k
      · rw [h, hf.start]; linarith
      · linarith [(hf.between k s hs h hne).2]) (by positivity)
  choose μ hμ lo using lo
  choose ν hν hi using hi
  obtain ⟨c₀, c0, cδ, cμ, cν⟩ : ∃ c₀ > 0, 4 * c₀ ≤ δ ∧ (∀ k, 3 * c₀ ≤ μ k) ∧ ∀ k, 3 * c₀ ≤ ν k := by
    have key : ∀ x : Fin 4 → ℝ, (∀ k, 0 < x k) → ∃ y > 0, ∀ k, y ≤ x k := fun x hx =>
      ⟨min (min (x 0) (x 1)) (min (x 2) (x 3)), lt_min (lt_min (hx 0) (hx 1)) (lt_min (hx 2) (hx 3)), fun k => by
        fin_cases k <;> simp⟩
    obtain ⟨y, hy, hy'⟩ := key μ hμ
    obtain ⟨z, hz, hz'⟩ := key ν hν
    refine ⟨min (δ / 4) (min (y / 3) (z / 3)), by positivity, ?_, fun k => ?_, fun k => ?_⟩
    · linarith [min_le_left (δ / 4) (min (y / 3) (z / 3))]
    · linarith [(min_le_right (δ / 4) _).trans (min_le_left (y / 3) (z / 3)), hy' k]
    · linarith [(min_le_right (δ / 4) _).trans (min_le_right (y / 3) (z / 3)), hz' k]
  set B := ∑ k, (|a k| + |b k|) + 1 with hBd
  have B1 : 1 ≤ B := by
    have : 0 ≤ ∑ k, (|a k| + |b k|) := by positivity
    linarith
  refine ⟨min (min (c₀ / 2) (g / 4)) 1, by positivity, fun G M hG hM hGe hMe => ?_⟩
  have e1 : min (min (c₀ / 2) (g / 4)) 1 ≤ c₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : min (min (c₀ / 2) (g / 4)) 1 ≤ g / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : min (min (c₀ / 2) (g / 4)) 1 ≤ 1 := min_le_right _ _
  generalize min (min (c₀ / 2) (g / 4)) 1 = ε at *
  -- the sign of `M` where all climbers are near an end
  have Mlo : ∀ p ∈ Box a b δ, (∀ k, f k (p.1 k) ≤ 3 * c₀) → M p < 0 := fun p hp h => by
    have h1 := abs_le.1 (abs_alt4_sub fun k => lo k _ (hp.1 k) ((h k).trans (cμ k)))
    have h2 := abs_le.1 (hMe p hp)
    linarith [h1.2, h2.2]
  have Mhi : ∀ p ∈ Box a b δ, (∀ k, δ - f k (p.1 k) ≤ 3 * c₀) → 0 < M p := fun p hp h => by
    have h1 := abs_le.1 (abs_alt4_sub fun k => hi k _ (hp.1 k) ((h k).trans (cν k)))
    have h2 := abs_le.1 (hMe p hp)
    linarith [h1.1, h2.1]
  have Mb : ∀ p ∈ Box a b δ, |M p| ≤ B := fun p hp => by
    have h2 := abs_le.1 (hMe p hp)
    have h3 : ∀ k, |p.1 k| ≤ |a k| + |b k| := fun k => by
      have := hp.1 k
      rcases le_total (a k) (b k) with h | h
      · rw [uIcc_of_le h] at this
        exact abs_le.2 ⟨by linarith [this.1, neg_abs_le (a k), abs_nonneg (b k)],
          by linarith [this.2, le_abs_self (b k), abs_nonneg (a k)]⟩
      · rw [uIcc_of_ge h] at this
        exact abs_le.2 ⟨by linarith [this.1, neg_abs_le (b k), abs_nonneg (a k)],
          by linarith [this.2, le_abs_self (a k), abs_nonneg (b k)]⟩
    have h30 := abs_le.1 (h3 0); have h31 := abs_le.1 (h3 1); have h32 := abs_le.1 (h3 2); have h33 := abs_le.1 (h3 3)
    rw [hBd, Fin.sum_univ_four]
    unfold alt4 at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the parameters on the unit cube
  let P : (Fin 5 → ℝ) → (Fin 4 → ℝ) × ℝ := fun q => (fun k => a k + q k.castSucc * (b k - a k), δ * q (Fin.last 4))
  have hP : ∀ q ∈ Icc (0 : Fin 5 → ℝ) 1, P q ∈ Box a b δ := fun q hq => by
    refine ⟨fun k => ?_, ?_⟩
    · have q0 : 0 ≤ q k.castSucc := hq.1 _
      have q1 : q k.castSucc ≤ 1 := hq.2 _
      rcases le_total (a k) (b k) with h | h
      · rw [uIcc_of_le h]; constructor <;> simp only [P] <;> nlinarith
      · rw [uIcc_of_ge h]; constructor <;> simp only [P] <;> nlinarith
    · have q0 : 0 ≤ q (Fin.last 4) := hq.1 _
      have q1 : q (Fin.last 4) ≤ 1 := hq.2 _
      constructor <;> simp only [P] <;> nlinarith
  have cP : Continuous P := by simp only [P]; fun_prop
  let φ : ℝ → ℝ := fun c => max 0 (max (c₀ - c) (c - (δ - c₀)))
  have φ1 : ∀ c, c₀ - c ≤ φ c := fun c => (le_max_left _ _).trans (le_max_right _ _)
  have φ2 : ∀ c, c - (δ - c₀) ≤ φ c := fun c => (le_max_right _ _).trans (le_max_right _ _)
  have φ3 : ∀ c, 0 ≤ φ c := fun c => le_max_left _ _
  have φ4 : ∀ c ∈ Icc 0 δ, φ c ≤ c₀ := fun c hc =>
    max_le c0.le (max_le (by linarith [hc.1]) (by linarith [hc.2]))
  let Q : Fin 4 → (Fin 5 → ℝ) → ℝ := fun k q => G k (P q) + φ (P q).2 * (2 * q k.castSucc - 1)
  let F : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun q => Fin.lastCases (motive := fun _ => ℝ)
    (M (P q) + B / c₀ * (2 * q (Fin.last 4) - 1) * ∑ k, |Q k q|) (fun k => Q k q)
  have cQ : ∀ k, ContinuousOn (Q k) (Icc 0 1) := fun k => by
    refine ((hG k).comp cP.continuousOn hP).add (Continuous.continuousOn ?_)
    simp only [φ, P]
    fun_prop
  -- size of `Q`
  have Qb : ∀ q ∈ Icc (0 : Fin 5 → ℝ) 1, ∀ k, |f k ((P q).1 k) - (P q).2 - Q k q| ≤ c₀ + ε := fun q hq k => by
    have h1 := abs_le.1 (hGe _ (hP q hq) k)
    have q0 : 0 ≤ q k.castSucc := hq.1 _
    have q1 : q k.castSucc ≤ 1 := hq.2 _
    have h2 := φ4 _ (hP q hq).2
    have h3 := φ3 (P q).2
    have h4 : |φ (P q).2 * (2 * q k.castSucc - 1)| ≤ c₀ := by
      rw [abs_mul, abs_of_nonneg h3]
      calc _ ≤ φ (P q).2 * 1 := by gcongr; exact abs_le.2 ⟨by linarith, by linarith⟩
        _ ≤ c₀ := by linarith
    have h5 := abs_le.1 h4
    simp only [Q]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have big : ∀ q ∈ Icc (0 : Fin 5 → ℝ) 1, (¬ ∀ k, |Q k q| ≤ c₀) → |M (P q)| ≤ B / c₀ * ∑ k, |Q k q| := fun q hq h => by
    push Not at h
    obtain ⟨k, hk⟩ := h
    have : |Q k q| ≤ ∑ k, |Q k q| := Finset.single_le_sum (f := fun k => |Q k q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    calc _ ≤ B := Mb _ (hP q hq)
      _ = B / c₀ * c₀ := by field_simp
      _ ≤ _ := by gcongr; linarith
  obtain ⟨q, hq, hz⟩ := Strip.poincare_miranda hB (F := F) (continuousOn_pi.2 fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp only [F, Fin.lastCases_last]
        exact (hM.comp cP.continuousOn hP).add ((Continuous.continuousOn (by fun_prop)).mul
          (continuousOn_finsetSum _ fun k _ => (cQ k).abs))
      · simpa only [F, Fin.lastCases_castSucc] using cQ k)
    (fun q hq i => by
      refine Fin.lastCases (fun hi => ?_) (fun k hi => ?_) i
      · simp only [F, Fin.lastCases_last, hi]
        have e : (P q).2 = 0 := by simp only [P, hi, mul_zero]
        have S0 : 0 ≤ B / c₀ * ∑ k, |Q k q| := by positivity
        by_cases h : ∀ k, |Q k q| ≤ c₀
        · have := Mlo _ (hP q hq) fun k => by
            have h1 := abs_le.1 (Qb q hq k); have h2 := abs_le.1 (h k)
            rw [e] at h1
            linarith
          linarith
        · linarith [big q hq h, le_abs_self (M (P q))]
      · simp only [F, Fin.lastCases_castSucc, Q, hi]
        have h1 := abs_le.1 (hGe _ (hP q hq) k)
        have e : (P q).1 k = a k := by simp only [P, hi]; ring
        rw [e, hf.start] at h1
        linarith [φ1 (P q).2])
    (fun q hq i => by
      refine Fin.lastCases (fun hi => ?_) (fun k hi => ?_) i
      · simp only [F, Fin.lastCases_last, hi]
        have e : (P q).2 = δ := by simp only [P, hi, mul_one]
        have S0 : 0 ≤ B / c₀ * ∑ k, |Q k q| := by positivity
        by_cases h : ∀ k, |Q k q| ≤ c₀
        · have := Mhi _ (hP q hq) fun k => by
            have h1 := abs_le.1 (Qb q hq k); have h2 := abs_le.1 (h k)
            rw [e] at h1
            linarith
          linarith
        · linarith [big q hq h, neg_abs_le (M (P q))]
      · simp only [F, Fin.lastCases_castSucc, Q, hi]
        have h1 := abs_le.1 (hGe _ (hP q hq) k)
        have e : (P q).1 k = b k := by simp only [P, hi]; ring
        rw [e, hf.finish] at h1
        linarith [φ2 (P q).2])
  have z1 : ∀ k, Q k q = 0 := fun k => by
    have := congrFun hz k.castSucc
    simpa only [F, Fin.lastCases_castSucc, Pi.zero_apply] using this
  have z2 : M (P q) = 0 := by
    have := congrFun hz (Fin.last 4)
    simpa only [F, Fin.lastCases_last, Pi.zero_apply, z1, abs_zero, Finset.sum_const_zero, mul_zero, add_zero] using this
  have c1 : c₀ ≤ (P q).2 := by
    by_contra h
    have := Mlo _ (hP q hq) fun k => by
      have h1 := abs_le.1 (Qb q hq k)
      rw [z1] at h1
      linarith
    linarith
  have c2 : (P q).2 ≤ δ - c₀ := by
    by_contra h
    have := Mhi _ (hP q hq) fun k => by
      have h1 := abs_le.1 (Qb q hq k)
      rw [z1] at h1
      linarith
    linarith
  have φ0 : φ (P q).2 = 0 := max_eq_left (max_le (by linarith) (by linarith))
  refine ⟨P q, hP q hq, by linarith, by linarith, fun k => ?_, z2⟩
  have := z1 k
  simpa only [Q, φ0, zero_mul, add_zero] using this

/-- The same if the `G k` are only controlled on the hyperplane `s₀ + s₂ = s₁ + s₃`. -/
theorem four_climbers_hyperplane (hB : BrouwerBox 5) {f : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ} {δ : ℝ}
    (hf : Climbers f a b δ) (ha : alt4 a < 0) (hb : 0 < alt4 b) :
    ∃ ε > 0, ∀ G : Fin 4 → (Fin 4 → ℝ) × ℝ → ℝ, (∀ k, ContinuousOn (G k) (Box a b δ)) →
      (∀ p ∈ Box a b δ, alt4 p.1 = 0 → ∀ k, |G k p - (f k (p.1 k) - p.2)| ≤ ε) →
      ∃ p ∈ Box a b δ, 0 < p.2 ∧ p.2 < δ ∧ alt4 p.1 = 0 ∧ ∀ k, G k p = 0 := by
  obtain ⟨ε, hε, H⟩ := four_climbers_robust hB hf ha hb
  refine ⟨ε, hε, fun G hG hGe => ?_⟩
  have cf : ∀ k, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => f k (p.1 k) - p.2) (Box a b δ) := fun k =>
    ((hf.cont k).comp (f := fun p : (Fin 4 → ℝ) × ℝ => p.1 k) (s := Box a b δ) (by fun_prop) fun p hp => hp.1 k).sub (by fun_prop)
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := H
    (fun k p => max (f k (p.1 k) - p.2 - ε) (min (f k (p.1 k) - p.2 + ε) (G k p))) (fun p => alt4 p.1)
    (fun k => ((cf k).sub continuousOn_const).sup (((cf k).add continuousOn_const).inf (hG k)))
    (by unfold alt4; fun_prop)
    (fun p _ k => abs_le.2 ⟨by linarith [le_max_left (f k (p.1 k) - p.2 - ε) (min (f k (p.1 k) - p.2 + ε) (G k p))],
      by
        have := max_le (c := f k (p.1 k) - p.2 + ε) (by linarith : f k (p.1 k) - p.2 - ε ≤ _)
          (min_le_left (f k (p.1 k) - p.2 + ε) (G k p))
        linarith⟩)
    (fun p _ => by rw [sub_self, abs_zero]; exact hε.le)
  refine ⟨p, hp, h1, h2, h4, fun k => ?_⟩
  have h5 := abs_le.1 (hGe p hp h4 k)
  have h6 := h3 k
  rwa [min_eq_right (by linarith), max_eq_right (by linarith)] at h6

/-- **Four climbers** (first step of the proof of Theorem `thm:peaks`). -/
theorem four_climbers (hB : BrouwerBox 5) {f : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ} {δ : ℝ}
    (hf : Climbers f a b δ) (ha : alt4 a < 0) (hb : 0 < alt4 b) :
    ∃ s : Fin 4 → ℝ, ∃ c ∈ Ioo 0 δ, (∀ k, s k ∈ uIcc (a k) (b k) ∧ f k (s k) = c) ∧ s 0 + s 2 = s 1 + s 3 := by
  obtain ⟨ε, hε, H⟩ := four_climbers_hyperplane hB hf ha hb
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := H (fun k p => f k (p.1 k) - p.2) (fun k =>
    ((hf.cont k).comp (f := fun p : (Fin 4 → ℝ) × ℝ => p.1 k) (s := Box a b δ) (by fun_prop) fun p hp => hp.1 k).sub (by fun_prop))
    (fun p _ _ k => by rw [sub_self, abs_zero]; exact hε.le)
  exact ⟨p.1, p.2, ⟨h1, h2⟩, fun k => ⟨hp.1 k, by linarith [h4 k]⟩, by unfold alt4 at h3; linarith⟩

/-! ### Peaks and valleys -/

/-- A peak of height `δ` over the level `α`: `h` climbs from `α` to `α + δ` on `[a₂, b₂]` and descends from `α + δ` to `α` on
`[b₃, a₃]`, with values strictly between these on the open intervals.  Its base is `a₃ - a₂`, its roof `b₃ - b₂`. -/
structure Peak (h : ℝ → ℝ) (δ α a₂ b₂ b₃ a₃ : ℝ) : Prop where
  lt_left : a₂ < b₂
  le : b₂ ≤ b₃
  lt_right : b₃ < a₃
  base_left : h a₂ = α
  roof_left : h b₂ = α + δ
  roof_right : h b₃ = α + δ
  base_right : h a₃ = α
  left : ∀ s ∈ Ioo a₂ b₂, α < h s ∧ h s < α + δ
  right : ∀ s ∈ Ioo b₃ a₃, α < h s ∧ h s < α + δ

/-- A valley of depth `δ` with bottom level `α`: `h` descends from `α + δ` to `α` on `[b₁, a₁]` and climbs back on `[a₀, b₀]`.
Its top is `b₀ - b₁`, its floor `a₀ - a₁`. -/
structure Valley (h : ℝ → ℝ) (δ α b₁ a₁ a₀ b₀ : ℝ) : Prop where
  lt_left : b₁ < a₁
  le : a₁ ≤ a₀
  lt_right : a₀ < b₀
  top_left : h b₁ = α + δ
  floor_left : h a₁ = α
  floor_right : h a₀ = α
  top_right : h b₀ = α + δ
  left : ∀ s ∈ Ioo b₁ a₁, α < h s ∧ h s < α + δ
  right : ∀ s ∈ Ioo a₀ b₀, α < h s ∧ h s < α + δ

/-- The four climbers of a peak and a valley. -/
theorem climbers_of_peak_valley {h : ℝ → ℝ} (ch : Continuous h) {δ α a₂ b₂ b₃ a₃ α' b₁ a₁ a₀ b₀ : ℝ} (hδ : 0 < δ)
    (P : Peak h δ α a₂ b₂ b₃ a₃) (V : Valley h δ α' b₁ a₁ a₀ b₀) :
    Climbers (fun k s => h s - ![α', α', α, α] k) ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃] δ := by
  refine ⟨hδ, fun k => by fun_prop, fun k => ?_, fun k => ?_, fun k s hs h1 h2 => ?_⟩
  · fin_cases k <;> simp [P.base_left, P.base_right, V.floor_left, V.floor_right]
  · fin_cases k <;> simp [P.roof_left, P.roof_right, V.top_left, V.top_right]
  · have up : ∀ {a b : ℝ}, a < b → s ∈ uIcc a b → s ≠ a → s ≠ b → s ∈ Ioo a b := fun hab hs h1 h2 => by
      rw [uIcc_of_lt hab] at hs
      exact ⟨lt_of_le_of_ne hs.1 h1.symm, lt_of_le_of_ne hs.2 h2⟩
    have dn : ∀ {a b : ℝ}, b < a → s ∈ uIcc a b → s ≠ a → s ≠ b → s ∈ Ioo b a := fun hab hs h1 h2 => by
      rw [uIcc_of_gt hab] at hs
      exact ⟨lt_of_le_of_ne hs.1 h2.symm, lt_of_le_of_ne hs.2 h1⟩
    fin_cases k
    · have := V.right s (up V.lt_right hs h1 h2); simp; constructor <;> linarith [this.1, this.2]
    · have := V.left s (dn V.lt_left hs h1 h2); simp; constructor <;> linarith [this.1, this.2]
    · have := P.left s (up P.lt_left hs h1 h2); simp; constructor <;> linarith [this.1, this.2]
    · have := P.right s (dn P.lt_right hs h1 h2); simp; constructor <;> linarith [this.1, this.2]

/-! ### Small squares between four graphs -/

theorem log_small {κ : ℝ} (hκ : 0 < κ) : ∃ ρ > 0, ∀ z : ℂ, ‖z‖ ≤ ρ → ‖Complex.log (1 + z) - z‖ ≤ κ * ‖z‖ := by
  have h1 : HasStrictDerivAt (fun z : ℂ => 1 + z) 1 0 := (hasStrictDerivAt_id (0:ℂ)).const_add 1
  have h2 := Nonround.clog_deriv h1 (by simp)
  simp only [add_zero, div_one] at h2
  obtain ⟨ρ, hρ, h⟩ := Nonround.strict_small h2 hκ
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  simpa using h z 0 hz (by simpa using hρ.le)

/-- A point given by its logarithm `Λ + log ‖1 + i^{-k} w‖` and its angle `Φ + arg (1 + i^{-k} w) + kπ/2` is
`e^{Λ + iΦ} (i^k + w)`. -/
theorem vertex {w : ℂ} (k : Fin 4) (hw : 1 + rv k * w ≠ 0) (Λ Φ : ℝ) :
    ((Real.exp (Λ + Real.log ‖1 + rv k * w‖) : ℝ) : ℂ) *
      Complex.exp ((Φ + (1 + rv k * w).arg + ((k : ℕ) : ℝ) * (Real.pi / 2) : ℝ) * I) =
      Complex.exp (Λ + Φ * I) * (I ^ (k : ℕ) + w) := by
  have hI : I ^ (k : ℕ) * (1 + rv k * w) = I ^ (k : ℕ) + w := by
    fin_cases k <;> simp [rv, mul_add, ← mul_assoc]
  have e1 : Complex.exp ((((k : ℕ) : ℝ) * (Real.pi / 2) : ℝ) * I) = I ^ (k : ℕ) := by
    have e : I ^ (k : ℕ) = Complex.exp ((k : ℕ) * (Real.pi / 2 * I)) := by
      rw [Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]
    rw [e]
    congr 1
    push_cast; ring
  have key := Complex.norm_mul_exp_arg_mul_I (1 + rv k * w)
  rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 hw), ← hI, Complex.exp_add, ← e1]
  have e2 : ((Φ + (1 + rv k * w).arg + ((k : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I =
      Φ * I + (1 + rv k * w).arg * I + (((k : ℕ) : ℝ) * (Real.pi / 2) : ℝ) * I := by push_cast; ring
  rw [e2, Complex.exp_add, Complex.exp_add]
  push_cast at key ⊢
  linear_combination (Complex.exp Λ * Complex.exp (Φ * I) * Complex.exp ((k : ℕ) * (Real.pi / 2) * I)) * key

theorem square_of_vertices {D w : ℂ} (hD : D ≠ 0) {p : Fin 4 → ℂ} (h : ∀ k : Fin 4, p k = D * (I ^ (k : ℕ) + w)) :
    IsSquare4 ((p 0).re, (p 0).im) ((p 1).re, (p 1).im) ((p 2).re, (p 2).im) ((p 3).re, (p 3).im) := by
  have hI := Complex.I_sq
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  refine square_of_complex (w := D * (I - 1)) (mul_ne_zero hD fun h => ?_) ?_ ?_ ?_
  · have := congrArg Complex.re h
    simp at this
  · rw [h 0, h 1]; simp; ring
  · rw [h 0, h 2]; simp only [Fin.val_zero, Fin.val_two, pow_zero]; ring
  · rw [h 0, h 3]; simp only [Fin.val_zero, h3, pow_zero]; linear_combination (D * (I - 1)) * hI

/-- The centre of the square at the parameter `p`, in units of the half-diagonal: `r (x + i y)`. -/
noncomputable def ctr (r : ℝ) (s : Fin 4 → ℝ) : ℂ := (r : ℂ) * (((s 3 - s 1) / 2 : ℝ) + ((s 0 - s 2) / 2 : ℝ) * I)

theorem ctr_im {r : ℝ} {s : Fin 4 → ℝ} (h : alt4 s = 0) (k : Fin 4) :
    r * ((s 0 + s 2) / 2) + (rv k * ctr r s).im = r * s k := by
  unfold alt4 at h
  fin_cases k <;> simp [rv, ctr] <;> first | linear_combination (r / 2) * h | ring

theorem norm_ctr {r A : ℝ} {s : Fin 4 → ℝ} (h : ∀ k, |s k| ≤ A) (k : Fin 4) : ‖rv k * ctr r s‖ ≤ 2 * A * |r| := by
  have h0 := abs_le.1 (h 0); have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2); have h3 := abs_le.1 (h 3)
  have e1 : |(s 3 - s 1) / 2| ≤ A := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |(s 0 - s 2) / 2| ≤ A := abs_le.2 ⟨by linarith, by linarith⟩
  rw [norm_mul, norm_rv, one_mul, ctr, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- **Rough shapes** (Theorem `thm:peaks`) for four complete graphs `r = e^{q(θ)}`, `θ ∈ ℝ`, close to the leaves at every angle. -/
theorem rough_shape (hB : BrouwerBox 5) {H : ℝ → ℝ} (cH : Continuous H) (pH : Function.Periodic H (Real.pi / 2))
    {s r ω : ℕ → ℝ} (r0 : ∀ n, r n ≠ 0) (ω0 : ∀ n, ω n ≠ 0) (hr : Tendsto r atTop (𝓝 0))
    (hrω : Tendsto (fun n => r n / ω n) atTop (𝓝 0)) {h : ℝ → ℝ}
    (hlim : TendstoLocallyUniformly (fun n t => (H (s n + r n * t) - H (s n)) / ω n) h atTop)
    {δ α a₂ b₂ b₃ a₃ α' b₁ a₁ a₀ b₀ : ℝ} (hδ : 0 < δ) (P : Peak h δ α a₂ b₂ b₃ a₃) (V : Valley h δ α' b₁ a₁ a₀ b₀)
    (floor_lt_base : a₀ - a₁ < a₃ - a₂) (roof_lt_top : b₃ - b₂ < b₀ - b₁) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : Fin 4 → ℝ, (∀ k, c k ∈ Ioo 0 τ) ∧ ∃ ε > 0, ∀ q : Fin 4 → ℝ → ℝ, (∀ k, Continuous (q k)) →
      (∀ k t, |q k t - H t - c k| ≤ ε) → ∃ t : Fin 4 → ℝ,
        IsSquare4 (polar (Real.exp (q 0 (t 0))) (t 0)) (polar (Real.exp (q 1 (t 1))) (t 1))
          (polar (Real.exp (q 2 (t 2))) (t 2)) (polar (Real.exp (q 3 (t 3))) (t 3)) := by
  have ch : Continuous h := hlim.continuous (Frequently.of_forall fun n => by fun_prop)
  have C := climbers_of_peak_valley ch hδ P V
  obtain ⟨ε, hε, main⟩ := four_climbers_hyperplane hB C (by simp [alt4]; linarith) (by simp [alt4]; linarith)
  -- a bound for the parameters
  obtain ⟨A, hA, Aa, Ab⟩ : ∃ A ≥ (1:ℝ), (∀ k, |![a₀, a₁, a₂, a₃] k| ≤ A) ∧ ∀ k, |![b₀, b₁, b₂, b₃] k| ≤ A := by
    have p : ∀ x : ℝ, 0 ≤ |x| := abs_nonneg
    refine ⟨1 + (|a₀| + |a₁| + |a₂| + |a₃|) + (|b₀| + |b₁| + |b₂| + |b₃|), ?_, fun k => ?_, fun k => ?_⟩
    · have : 0 ≤ (|a₀| + |a₁| + |a₂| + |a₃|) + (|b₀| + |b₁| + |b₂| + |b₃|) := by positivity
      linarith
    · fin_cases k <;> simp <;> linarith [p a₀, p a₁, p a₂, p a₃, p b₀, p b₁, p b₂, p b₃]
    · fin_cases k <;> simp <;> linarith [p a₀, p a₁, p a₂, p a₃, p b₀, p b₁, p b₂, p b₃]
  have bA : ∀ p ∈ Box ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃] δ, ∀ k, |p.1 k| ≤ A := fun p hp k => by
    have h1 := abs_le.1 (Aa k); have h2 := abs_le.1 (Ab k)
    exact abs_le.2 ((uIcc_subset_Icc ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩) (hp.1 k))
  -- moduli
  obtain ⟨η, hη, mη⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -A - 1) (b := A + 1)).uniformContinuousOn_of_continuous ch.continuousOn) (ε / 4) (by positivity)
  set κ := min 1 (min 1 (η / 2) / (2 * A)) with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 := min_le_left _ _
  have κ2 : κ * (2 * A) ≤ min 1 (η / 2) := by
    have : κ ≤ min 1 (η / 2) / (2 * A) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨ρ, hρ, lρ⟩ := log_small κ0
  -- the scale
  have ev1 : ∀ᶠ n in atTop, ∀ t ∈ Icc (-A - 1) (A + 1), |h t - (H (s n + r n * t) - H (s n)) / ω n| < ε / 4 := by
    have := (tendstoLocallyUniformly_iff_forall_isCompact.1 hlim) _ (isCompact_Icc (a := -A - 1) (b := A + 1))
    simpa only [Real.dist_eq] using Metric.tendstoUniformlyOn_iff.1 this (ε / 4) (by positivity)
  have ev2 : ∀ᶠ n in atTop, 4 * A * |r n / ω n| < ε / 4 := by
    have : Tendsto (fun n => 4 * A * |r n / ω n|) atTop (𝓝 (4 * A * |0|)) := hrω.abs.const_mul _
    rw [abs_zero, mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  have ev3 : ∀ᶠ n in atTop, 2 * A * |r n| < min ρ (1 / 2) := by
    have : Tendsto (fun n => 2 * A * |r n|) atTop (𝓝 (2 * A * |0|)) := hr.abs.const_mul _
    rw [abs_zero, mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  set ℓ := |α| + |α'| + 1 with hℓ
  have ℓ0 : 0 < ℓ := by positivity
  have ev4 : ∀ᶠ n in atTop, |ω n| * ℓ < τ / 2 := by
    -- `ω n → 0`, because `h` is not constant
    obtain ⟨m, hm, um⟩ := Nonround.periodic_uc (by positivity) cH pH (κ := δ * τ / (8 * ℓ)) (by positivity)
    have e1 : ∀ᶠ n in atTop, |r n * (b₂ - a₂)| < m := by
      have : Tendsto (fun n => |r n * (b₂ - a₂)|) atTop (𝓝 |0 * (b₂ - a₂)|) := (hr.mul_const _).abs
      rw [zero_mul, abs_zero] at this
      exact this.eventually_lt_const hm
    have pt : ∀ t, Tendsto (fun n => (H (s n + r n * t) - H (s n)) / ω n) atTop (𝓝 (h t)) := fun t =>
      (tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ t)
    have e2 := ((pt b₂).sub (pt a₂)).eventually_const_lt (u := δ / 2) (by rw [P.roof_left, P.base_left]; linarith)
    filter_upwards [e1, e2] with n h1 h2
    have h3 := um (s n + r n * a₂) (s n + r n * b₂) (by
      rw [show s n + r n * b₂ - (s n + r n * a₂) = r n * (b₂ - a₂) by ring]; exact h1.le)
    rw [← sub_div, sub_sub_sub_cancel_right] at h2
    have h4 : δ / 2 < |H (s n + r n * b₂) - H (s n + r n * a₂)| / |ω n| := by
      rw [← abs_div]; exact h2.trans_le (le_abs_self _)
    rw [lt_div_iff₀ (abs_pos.2 (ω0 n))] at h4
    have h5 : δ / 2 * |ω n| < δ * τ / (8 * ℓ) := h4.trans_le h3
    rw [lt_div_iff₀ (by positivity)] at h5
    have h6 : δ * (4 * (|ω n| * ℓ)) < δ * τ := by linarith
    have := lt_of_mul_lt_mul_left h6 hδ.le
    linarith [mul_nonneg (abs_nonneg (ω n)) ℓ0.le]
  obtain ⟨n, h1, h2, h3, h4⟩ := (ev1.and (ev2.and (ev3.and ev4))).exists
  have h3a := h3.trans_le (min_le_left _ _)
  have h3b := h3.trans_le (min_le_right _ _)
  have r0 := r0 n
  have ω0 := ω0 n
  generalize s n = S at *
  generalize r n = r at *
  generalize ω n = ω at *
  have ωp : 0 < |ω| := abs_pos.2 ω0
  have rp : 0 < |r| := abs_pos.2 r0
  set lv : Fin 4 → ℝ := ![α', α', α, α] with hlv
  have lvb : ∀ k, |ω * lv k| < τ / 2 := fun k => by
    rw [abs_mul]
    refine lt_of_le_of_lt ?_ h4
    gcongr
    fin_cases k <;> simp [hlv, hℓ] <;> linarith [abs_nonneg α, abs_nonneg α']
  refine ⟨fun k => τ / 2 - ω * lv k, fun k => ?_, |ω| * (ε / 4), by positivity, fun q cq hq => ?_⟩
  · have := abs_lt.1 (lvb k); constructor <;> linarith
  -- the closing equations
  let Ψ : Fin 4 → (Fin 4 → ℝ) × ℝ → ℝ := fun k p =>
    S + r * ((p.1 0 + p.1 2) / 2) + (1 + rv k * ctr r p.1).arg + ((k : ℕ) : ℝ) * (Real.pi / 2)
  have small : ∀ p ∈ Box ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃] δ, ∀ k, ‖rv k * ctr r p.1‖ ≤ 2 * A * |r| := fun p hp k =>
    norm_ctr (bA p hp) k
  have rpos : ∀ p ∈ Box ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃] δ, ∀ k, 0 < (1 + rv k * ctr r p.1).re := fun p hp k =>
    (re_pos ((small p hp k).trans h3b.le) (by norm_num)).2
  have ne0 : ∀ p ∈ Box ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃] δ, ∀ k, 1 + rv k * ctr r p.1 ≠ 0 := fun p hp k e => by
    have := rpos p hp k
    rw [e] at this
    exact lt_irrefl _ this
  have cz : ∀ k, Continuous fun p : (Fin 4 → ℝ) × ℝ => 1 + rv k * ctr r p.1 := fun k => by unfold ctr; fun_prop
  have cΨ : ∀ k, ContinuousOn (Ψ k) (Box ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃] δ) := fun k => by
    refine ContinuousOn.add (ContinuousOn.add (Continuous.continuousOn (by fun_prop)) fun p hp => ?_) continuousOn_const
    exact (ContinuousAt.comp (f := fun p : (Fin 4 → ℝ) × ℝ => 1 + rv k * ctr r p.1)
      (Complex.continuousAt_arg (Or.inl (rpos p hp k))) (cz k).continuousAt).continuousWithinAt
  obtain ⟨p, hp, -, -, p0, hz⟩ := main
    (fun k p => (q k (Ψ k p) - H S - τ / 2 - Real.log ‖1 + rv k * ctr r p.1‖) / ω - p.2)
    (fun k => by
      refine ((((cq k).comp_continuousOn (cΨ k)).sub continuousOn_const |>.sub continuousOn_const).sub ?_).div_const _
        |>.sub (by fun_prop)
      exact (cz k).norm.continuousOn.log fun p hp => norm_ne_zero_iff.2 (ne0 p hp k))
    (fun p hp p0 k => by
      -- the angle of the `k`-th vertex is close to `S + r s_k`
      set z := rv k * ctr r p.1 with hz
      have nz := small p hp k
      have l1 := lρ z (nz.trans h3a.le)
      have l2 : |(1 + z).arg - z.im| ≤ κ * (2 * A) * |r| := by
        have := (Complex.abs_im_le_norm _).trans l1
        rw [Complex.sub_im, Complex.log_im] at this
        exact this.trans (by rw [mul_assoc]; gcongr)
      have l3 : |Real.log ‖1 + z‖| ≤ 4 * A * |r| := by
        have h5 := (Complex.abs_re_le_norm _).trans l1
        rw [Complex.sub_re, Complex.log_re] at h5
        have h6 := Complex.abs_re_le_norm z
        have h7 : κ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
        rw [abs_le] at h5 h6 ⊢
        constructor <;> linarith
      set u := (p.1 0 + p.1 2) / 2 + (1 + z).arg / r with hu
      have us : |u - p.1 k| ≤ min 1 (η / 2) := by
        have e : r * (u - p.1 k) = (1 + z).arg - z.im := by
          have := ctr_im (r := r) p0 k
          rw [← hz] at this
          rw [hu, mul_sub, ← this]; field_simp; ring
        rw [← e, abs_mul, mul_comm] at l2
        exact (le_of_mul_le_mul_right l2 rp).trans κ2
      have pk := abs_le.1 (bA p hp k)
      have us' := abs_le.1 (us.trans (min_le_left _ _))
      have uI : u ∈ Icc (-A - 1) (A + 1) := ⟨by linarith, by linarith⟩
      have g1 := h1 u uI
      have g2 := mη u uI (p.1 k) ⟨by linarith, by linarith⟩ (by
        rw [Real.dist_eq]; linarith [us.trans (min_le_right _ _)])
      rw [Real.dist_eq] at g2
      have eH : H (Ψ k p) = H (S + r * u) := by
        have : Ψ k p = S + r * u + ((k : ℕ) : ℝ) * (Real.pi / 2) := by
          simp only [Ψ, hu, ← hz]; field_simp; ring
        rw [this]; exact pH.nat_mul _ _
      have g3 := hq k (Ψ k p)
      rw [eH] at g3
      have g4 : |(q k (Ψ k p) - H (S + r * u) - (τ / 2 - ω * lv k)) / ω| ≤ ε / 4 := by
        rw [abs_div, div_le_iff₀ ωp, mul_comm (ε / 4)]; exact g3
      have g5 : |Real.log ‖1 + z‖ / ω| ≤ ε / 4 := by
        rw [abs_div, div_le_iff₀ ωp]
        rw [abs_div, ← mul_div_assoc, div_lt_iff₀ ωp] at h2
        linarith
      have e : (q k (Ψ k p) - H S - τ / 2 - Real.log ‖1 + z‖) / ω - p.2 - (h (p.1 k) - lv k - p.2) =
          (q k (Ψ k p) - H (S + r * u) - (τ / 2 - ω * lv k)) / ω - Real.log ‖1 + z‖ / ω
            - (h u - (H (S + r * u) - H S) / ω) + (h u - h (p.1 k)) := by
        field_simp; ring
      rw [e]
      rw [abs_le] at g4 g5 ⊢
      rw [abs_lt] at g1 g2
      constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g4.1, g4.2, g5.1, g5.2])
  refine ⟨fun k => Ψ k p, ?_⟩
  have val : ∀ k, q k (Ψ k p) = (H S + τ / 2 + ω * p.2) + Real.log ‖1 + rv k * ctr r p.1‖ := fun k => by
    have := hz k
    rw [sub_eq_zero, div_eq_iff ω0] at this
    linarith
  simp only [polar_eq, val]
  exact square_of_vertices (Complex.exp_ne_zero _) (p := fun k =>
    ((Real.exp ((H S + τ / 2 + ω * p.2) + Real.log ‖1 + rv k * ctr r p.1‖) : ℝ) : ℂ) * Complex.exp ((Ψ k p : ℝ) * I))
    fun k => vertex k (ne0 p hp k) _ _

/-! ### Strict extrema -/

theorem descend_right {h : ℝ → ℝ} (ch : Continuous h) {m η δ : ℝ} (hη : 0 < η)
    (hlt : ∀ s, m < s → s ≤ m + η → h s < h m) (hδ : 0 < δ) (hδ' : δ ≤ h m - h (m + η)) :
    ∃ a, m < a ∧ h a = h m - δ ∧ ∀ s ∈ Ioo m a, h m - δ < h s ∧ h s < h m := by
  have hc : IsCompact (Icc m (m + η) ∩ {s | h s ≤ h m - δ}) :=
    isCompact_Icc.inter_right (isClosed_le ch continuous_const)
  obtain ⟨a, ⟨ha, ha'⟩, hmin⟩ := hc.exists_isLeast ⟨m + η, ⟨by linarith, le_rfl⟩, by simp only [mem_ofPred_eq]; linarith⟩
  simp only [mem_ofPred_eq] at ha'
  have hma : m < a := lt_of_le_of_ne ha.1 fun e => by rw [← e] at ha'; linarith
  have low : ∀ s ∈ Ioo m a, h m - δ < h s := fun s hs => by
    by_contra hn
    exact absurd (hmin ⟨⟨hs.1.le, hs.2.le.trans ha.2⟩, not_lt.1 hn⟩) (not_le.2 hs.2)
  refine ⟨a, hma, ?_, fun s hs => ⟨low s hs, hlt s hs.1 (hs.2.le.trans ha.2)⟩⟩
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' hma.le ch.continuousOn (show h m - δ ∈ Icc (h a) (h m) from ⟨ha', by linarith⟩)
  rcases eq_or_lt_of_le hs.2 with e' | e'
  · rw [← e', e]
  · rcases eq_or_lt_of_le hs.1 with e'' | e''
    · rw [← e''] at e; linarith
    · linarith [low s ⟨e'', e'⟩]

/-- At a strict local maximum there are peaks with roof `0` of all small heights. -/
theorem peak_of_max {h : ℝ → ℝ} (ch : Continuous h) {m : ℝ} (hm : ∀ᶠ s in 𝓝[≠] m, h s < h m) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ a₂ a₃, Peak h δ (h m - δ) a₂ m m a₃ := by
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hm)
  have H' : ∀ s, s ≠ m → |s - m| ≤ η / 2 → h s < h m := fun s h1 h2 =>
    H (by rw [Real.dist_eq]; linarith) h1
  have r1 := H' (m + η / 2) (by linarith) (by rw [add_sub_cancel_left, abs_of_pos (by positivity)])
  have r2 := H' (m - η / 2) (by linarith) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)])
  refine ⟨min (h m - h (m + η / 2)) (h m - h (m - η / 2)), lt_min (by linarith) (by linarith), fun δ hδ hδ' => ?_⟩
  obtain ⟨a₃, h1, h2, h3⟩ := descend_right ch (m := m) (η := η / 2) (by positivity)
    (fun s h1 h2 => H' s h1.ne' (by rw [abs_of_pos (by linarith)]; linarith)) hδ (hδ'.trans (min_le_left _ _))
  obtain ⟨a, g1, g2, g3⟩ := descend_right (h := fun s => h (-s)) (by fun_prop) (m := -m) (η := η / 2) (by positivity)
    (fun s h1 h2 => by
      rw [neg_neg]
      exact H' (-s) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)) hδ
    (by rw [neg_neg, show -(-m + η / 2) = m - η / 2 by ring]; exact hδ'.trans (min_le_right _ _))
  rw [neg_neg] at g2
  refine ⟨-a, a₃, by linarith, le_rfl, h1, g2, by ring, by ring, h2, fun s hs => ?_, fun s hs => ?_⟩
  · have := g3 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [neg_neg, neg_neg] at this
    exact ⟨this.1, by linarith [this.2]⟩
  · have := h3 s hs
    exact ⟨this.1, by linarith [this.2]⟩

/-- At a strict local minimum there are valleys with floor `0` of all small depths. -/
theorem valley_of_min {h : ℝ → ℝ} (ch : Continuous h) {m : ℝ} (hm : ∀ᶠ s in 𝓝[≠] m, h m < h s) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ b₁ b₀, Valley h δ (h m) b₁ m m b₀ := by
  obtain ⟨δ₀, h0, H⟩ := peak_of_max (h := fun s => -h s) (by fun_prop) (m := m) (hm.mono fun s hs => neg_lt_neg hs)
  refine ⟨δ₀, h0, fun δ h1 h2 => ?_⟩
  obtain ⟨b₁, b₀, P⟩ := H δ h1 h2
  refine ⟨b₁, b₀, P.lt_left, le_rfl, P.lt_right, by linarith [P.base_left], rfl, rfl, by linarith [P.base_right],
    fun s hs => ?_, fun s hs => ?_⟩
  · have := P.left s hs; constructor <;> linarith [this.1, this.2]
  · have := P.right s hs; constructor <;> linarith [this.1, this.2]

/-- **Rough shapes, last sentence**: it is enough that the limit `h` has a strict local maximum and a strict local minimum. -/
theorem rough_shape_extrema (hB : BrouwerBox 5) {H : ℝ → ℝ} (cH : Continuous H)
    (pH : Function.Periodic H (Real.pi / 2)) {s r ω : ℕ → ℝ} (r0 : ∀ n, r n ≠ 0) (ω0 : ∀ n, ω n ≠ 0)
    (hr : Tendsto r atTop (𝓝 0)) (hrω : Tendsto (fun n => r n / ω n) atTop (𝓝 0)) {h : ℝ → ℝ}
    (hlim : TendstoLocallyUniformly (fun n t => (H (s n + r n * t) - H (s n)) / ω n) h atTop)
    {M m : ℝ} (hM : ∀ᶠ t in 𝓝[≠] M, h t < h M) (hm : ∀ᶠ t in 𝓝[≠] m, h m < h t) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : Fin 4 → ℝ, (∀ k, c k ∈ Ioo 0 τ) ∧ ∃ ε > 0, ∀ q : Fin 4 → ℝ → ℝ, (∀ k, Continuous (q k)) →
      (∀ k t, |q k t - H t - c k| ≤ ε) → ∃ t : Fin 4 → ℝ,
        IsSquare4 (polar (Real.exp (q 0 (t 0))) (t 0)) (polar (Real.exp (q 1 (t 1))) (t 1))
          (polar (Real.exp (q 2 (t 2))) (t 2)) (polar (Real.exp (q 3 (t 3))) (t 3)) := by
  have ch : Continuous h := hlim.continuous (Frequently.of_forall fun n => by fun_prop)
  obtain ⟨δ₁, h1, H1⟩ := peak_of_max ch hM
  obtain ⟨δ₂, h2, H2⟩ := valley_of_min ch hm
  obtain ⟨a₂, a₃, P⟩ := H1 (min δ₁ δ₂) (lt_min h1 h2) (min_le_left _ _)
  obtain ⟨b₁, b₀, V⟩ := H2 (min δ₁ δ₂) (lt_min h1 h2) (min_le_right _ _)
  exact rough_shape hB cH pH r0 ω0 hr hrω hlim (lt_min h1 h2) P V (by linarith [P.lt_left, P.lt_right])
    (by linarith [V.lt_left, V.lt_right]) hτ

/-! ### An example -/

/-- The powers of `4`. -/
noncomputable def pow4 : Set ℝ := range fun n : ℤ => (4:ℝ) ^ n

/-- The distance from the set of the powers of `4`; it satisfies `gapFun (4 s) = 4 gapFun s`. -/
noncomputable def gapFun (s : ℝ) : ℝ := Metric.infDist s pow4

theorem pow4_ne : pow4.Nonempty := ⟨_, 0, rfl⟩

theorem gapFun_four (s : ℝ) : gapFun (4 * s) = 4 * gapFun s := by
  refine le_antisymm ?_ ?_
  · have : gapFun (4 * s) / 4 ≤ gapFun s := (Metric.le_infDist pow4_ne).2 fun {e} he => by
      obtain ⟨n, rfl⟩ := he
      have := Metric.infDist_le_dist_of_mem (x := 4 * s) (show (4:ℝ) ^ (n + 1) ∈ pow4 from ⟨n + 1, rfl⟩)
      rw [Real.dist_eq, zpow_add_one₀ (by norm_num), show 4 * s - (4:ℝ) ^ n * 4 = 4 * (s - 4 ^ n) by ring, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 4)] at this
      rw [Real.dist_eq]
      unfold gapFun
      linarith
    linarith
  · refine (Metric.le_infDist pow4_ne).2 fun {e} he => ?_
    obtain ⟨n, rfl⟩ := he
    have := Metric.infDist_le_dist_of_mem (x := s) (show (4:ℝ) ^ (n - 1) ∈ pow4 from ⟨n - 1, rfl⟩)
    rw [Real.dist_eq, zpow_sub_one₀ (by norm_num)] at this
    rw [Real.dist_eq, show 4 * s - (4:ℝ) ^ n = 4 * (s - 4 ^ n * 4⁻¹) by ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
    unfold gapFun
    linarith

theorem gapFun_pow (n : ℕ) (s : ℝ) : gapFun (4 ^ n * s) = 4 ^ n * gapFun s := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, gapFun_four, ih]; ring

theorem pow4_gap {e : ℝ} (he : e ∈ pow4) : e = 1 ∨ e ≤ 1 / 4 ∨ 4 ≤ e := by
  obtain ⟨n, rfl⟩ := he
  rcases lt_trichotomy n 0 with h | h | h
  · right; left
    calc (4:ℝ) ^ n ≤ 4 ^ (-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  · left; simp [h]
  · right; right
    calc (4:ℝ) = 4 ^ (1:ℤ) := by norm_num
      _ ≤ 4 ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The hypotheses of `rough_shape_extrema` can be satisfied: `H(θ) = √(gapFun (sin 4θ))`, blown up at `0`, with
`r_n = 4^{-n}/4` and `ω_n = 2^{-n}`; the limit is `h = √gapFun`, with a strict minimum at `1` and a strict maximum at `5/2`. -/
theorem rough_example : ∃ H : ℝ → ℝ, ∃ s r ω : ℕ → ℝ, ∃ h : ℝ → ℝ, ∃ M m : ℝ, Continuous H ∧
    Function.Periodic H (Real.pi / 2) ∧ (∀ n, r n ≠ 0) ∧ (∀ n, ω n ≠ 0) ∧ Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun n => r n / ω n) atTop (𝓝 0) ∧
    TendstoLocallyUniformly (fun n t => (H (s n + r n * t) - H (s n)) / ω n) h atTop ∧
    (∀ᶠ t in 𝓝[≠] M, h t < h M) ∧ ∀ᶠ t in 𝓝[≠] m, h m < h t := by
  have cg : Continuous gapFun := Metric.continuous_infDist_pt _
  have g0 : ∀ s, 0 ≤ gapFun s := fun s => Metric.infDist_nonneg
  have ch : Continuous fun t => √(gapFun t) := by fun_prop
  refine ⟨fun t => √(gapFun (Real.sin (4 * t))), fun _ => 0, fun n => (1 / 4) ^ n / 4, fun n => (1 / 2) ^ n,
    fun t => √(gapFun t), 5 / 2, 1, by fun_prop, fun t => ?_, fun n => by positivity, fun n => by positivity, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp only
    rw [show 4 * (t + Real.pi / 2) = 4 * t + 2 * Real.pi by ring, Real.sin_add_two_pi]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).div_const 4
  · have e : (fun n : ℕ => (1 / 4 : ℝ) ^ n / 4 / (1 / 2) ^ n) = fun n => (1 / 2) ^ n / 4 := funext fun n => by
      rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]; field_simp
    rw [e]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).div_const 4
  · -- exact self-similarity, up to the difference of `sin x` and `x`
    have z0 : gapFun 0 = 0 := by
      have := gapFun_four 0
      rw [mul_zero] at this
      linarith
    have e : ∀ (n : ℕ) (t : ℝ), (√(gapFun (Real.sin (4 * (0 + (1 / 4) ^ n / 4 * t)))) - √(gapFun (Real.sin (4 * 0)))) /
        (1 / 2) ^ n = √(gapFun (4 ^ n * Real.sin ((1 / 4) ^ n * t))) := fun n t => by
      rw [mul_zero, Real.sin_zero, z0, Real.sqrt_zero, sub_zero, gapFun_pow,
        show (4:ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), show 4 * (0 + (1 / 4 : ℝ) ^ n / 4 * t) = (1 / 4) ^ n * t by ring,
        div_eq_iff (by positivity)]
      have h2 : (2:ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-√(gapFun (Real.sin ((1 / 4) ^ n * t)))) * h2
    simp only [e]
    refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    obtain ⟨η, hη, mη⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := -(|x| + 2)) (b := |x| + 2)).uniformContinuousOn_of_continuous
      ch.continuousOn) ε hε
    have κ0 : 0 < min 1 (η / 2) / (|x| + 1) := by positivity
    have ds := (hasDerivAt_iff_isLittleO.1 (Real.hasDerivAt_sin 0)).def κ0
    have t0 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n * (|x| + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (|x| + 1)
    obtain ⟨ρ, hρ, ds'⟩ := Metric.eventually_nhds_iff.1 ds
    filter_upwards [t0.eventually_lt_const hρ] with n hn t ht
    have ht' : |t| ≤ |x| + 1 := by
      have h1 := abs_le.1 (show |t - x| ≤ 1 from (Metric.mem_ball.1 ht).le)
      rw [abs_le]
      constructor <;> linarith [neg_abs_le x, le_abs_self x]
    have q0 : 0 < (1 / 4 : ℝ) ^ n := by positivity
    have h1 := @ds' ((1 / 4) ^ n * t) (by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos q0]
      exact lt_of_le_of_lt (by gcongr) hn)
    simp only [Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul, mul_one, Real.norm_eq_abs] at h1
    rw [abs_mul, abs_of_pos q0] at h1
    have h2 : |4 ^ n * Real.sin ((1 / 4) ^ n * t) - t| ≤ min 1 (η / 2) := by
      have h3 : (4:ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
      have h4 : 4 ^ n * Real.sin ((1 / 4) ^ n * t) - t = 4 ^ n * (Real.sin ((1 / 4) ^ n * t) - (1 / 4) ^ n * t) := by
        linear_combination t * h3
      rw [h4, abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ 4 ^ n * (min 1 (η / 2) / (|x| + 1) * ((1 / 4) ^ n * |t|)) := by gcongr
        _ = (4 ^ n * (1 / 4) ^ n) * (min 1 (η / 2) / (|x| + 1) * |t|) := by ring
        _ ≤ 1 * (min 1 (η / 2) / (|x| + 1) * (|x| + 1)) := by rw [h3]; gcongr
        _ = _ := by field_simp
    have h5 := abs_le.1 (h2.trans (min_le_left _ _))
    have h6 := abs_le.1 ht'
    exact mη t ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ (by
      rw [dist_comm, Real.dist_eq]; linarith [h2.trans (min_le_right _ _)])
  · -- the maximum at `5/2`
    have v : 3 / 2 ≤ gapFun (5 / 2) := (Metric.le_infDist pow4_ne).2 fun {e} he => by
      rw [Real.dist_eq, le_abs]
      rcases pow4_gap he with h | h | h
      · left; linarith
      · left; linarith
      · right; linarith
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [Ioo_mem_nhds (show (1:ℝ) < 5 / 2 by norm_num) (show (5 / 2 : ℝ) < 4 by norm_num)] with t ht hne
    refine Real.sqrt_lt_sqrt (g0 t) (lt_of_lt_of_le ?_ v)
    have m1 : (1:ℝ) ∈ pow4 := ⟨0, by simp⟩
    have m4 : (4:ℝ) ∈ pow4 := ⟨1, by simp⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem m1) ?_
      rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith
    · refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem m4) ?_
      rw [Real.dist_eq, abs_of_neg (by linarith [ht.2])]; linarith
  · -- the minimum at `1`
    have m1 : gapFun 1 = 0 := Metric.infDist_zero_of_mem ⟨0, by simp⟩
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num)] with t ht hne
    refine Real.sqrt_lt_sqrt (g0 1) (lt_of_lt_of_le (b := min |t - 1| (1 / 4)) ?_ ?_)
    · rw [m1]; exact lt_min (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
    · refine (Metric.le_infDist pow4_ne).2 fun {e} he => ?_
      rw [Real.dist_eq]
      rcases pow4_gap he with h | h | h
      · rw [h]; exact min_le_left _ _
      · refine (min_le_right _ _).trans (le_abs.2 (Or.inl ?_)); linarith [ht.1]
      · refine (min_le_right _ _).trans (le_abs.2 (Or.inr ?_)); linarith [ht.2]

end InscribedSquare.Rough
