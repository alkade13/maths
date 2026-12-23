module

public import SinkCheck
public import Coil
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The odd-index square sink, with and without coils

`T` is multiplication by `μ = (15 + 5i)/17`.  `E₁` is the segment from `1` to `μ`, `E₂` the segment from
`ω = (-4 + 3i)/5` to `ωμ`, and `D₁` the closed disc of radius `1/50` about the midpoint of `E₁`.

* `sink_free`: let `X k ⊆ E₁ ∪ D₁` be any sets without squares.  Then
  `{0} ∪ ⋃ₖ Tᵏ(X k) ∪ ⋃ₖ Tᵏ(E₂)` contains no square.  The discs `10·Tᵏ(D₁)` are not disjoint.
* `coil_sink_free`: this applies to the coils of `Coil.lean` with arbitrary numbers `t k` of turns, so there is a
  square-free sink that is not Liouville regular.

The finite part is checked by the kernel.  No `sorry`; only `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set

namespace InscribedSquare.Sink

/-! ### Data -/

/-- `(15 + 5i)^k`. -/
def pw : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (15 * (pw k).1 - 5 * (pw k).2, 5 * (pw k).1 + 15 * (pw k).2)

/-- `17^M μ^k`, for `k ≤ M`. -/
def vi (M k : ℕ) : ℤ × ℤ := (Int.ofNat (Nat.pow 17 (M - k)) * (pw k).1, Int.ofNat (Nat.pow 17 (M - k)) * (pw k).2)

/-- An upper bound for `160·17^M |μ|^k / q`. -/
def rad (M k q : ℕ) : ℤ := Int.ofNat (Nat.div (160 * Nat.pow 17 M * Nat.pow 4651 k) (q * Nat.pow 5000 k) + 1)

def tail (M : ℕ) : Pc := ⟨0, 0, 0, 0, rad M M 1, 0, M, false⟩

/-- Level `k` of the first arm: the two parts of the edge outside the disc, and the disc (four boxes). -/
def fine (M k : ℕ) : List Pc :=
  let v := vi M k
  let w := vi M (k + 1)
  let h := rad M k 100
  let e := (70 * (w.1 - v.1), 70 * (w.2 - v.2))
  let m := (80 * (v.1 + w.1), 80 * (v.2 + w.2))
  [⟨160 * v.1, 160 * v.2, e.1, e.2, 0, 1, k, false⟩,
   ⟨160 * w.1, 160 * w.2, -e.1, -e.2, 0, 1, k, false⟩,
   ⟨m.1 - h, m.2 - h, 0, 0, h, 1, k, true⟩, ⟨m.1 - h, m.2 + h, 0, 0, h, 1, k, true⟩,
   ⟨m.1 + h, m.2 - h, 0, 0, h, 1, k, true⟩, ⟨m.1 + h, m.2 + h, 0, 0, h, 1, k, true⟩]

/-- The whole edge of the first arm with an error that covers the disc. -/
def thick (M k : ℕ) : Pc :=
  ⟨160 * (vi M k).1, 160 * (vi M k).2, 160 * ((vi M (k+1)).1 - (vi M k).1),
    160 * ((vi M (k+1)).2 - (vi M k).2), rad M k 50, 1, k, true⟩

/-- The edge of the second arm. -/
def second (M k : ℕ) : Pc :=
  let v := vi M k
  let w := vi M (k + 1)
  ⟨32 * (-4 * v.1 - 3 * v.2), 32 * (3 * v.1 - 4 * v.2),
    32 * (-4 * (w.1 - v.1) - 3 * (w.2 - v.2)), 32 * (3 * (w.1 - v.1) - 4 * (w.2 - v.2)), 0, 2, k, false⟩

/-- Levels `0, …, n - 1` and the disc that contains all deeper ones. -/
def coarse (M : ℕ) : ℕ → List Pc
  | 0 => [tail M]
  | n + 1 => thick M n :: second M n :: coarse M n

def kids (M : ℕ) (p : Pc) : List Pc := bif Nat.beq p.arm 1 then fine M p.k else [p]

/-- All vertices belong to one edge with its disc, or to two consecutive edges without discs. -/
def closeW : Rule := fun a b dl cl =>
  (b :: (dl ++ cl)).all (fun p => Nat.beq p.arm a.arm && Nat.beq p.k a.k) ||
    (!a.disc && (b :: (dl ++ cl)).all fun p => Nat.beq p.arm a.arm && !p.disc && Nat.ble p.k (a.k + 1))

/-- Coarse pieces that survive are replaced by fine ones. -/
def closeH (M : ℕ) : Rule := fun a b dl cl =>
  let dd := dl.flatMap (kids M)
  let cc := cl.flatMap (kids M)
  (kids M a).all fun a' => (kids M b).all fun b' => run closeW a' b' 31 ⟨0, Q, 0, Q⟩ dd cc

def star (M : ℕ) (a : Pc) : Bool :=
  (coarse M M).all fun b => run (closeH M) a b 1 ⟨0, Q, 0, Q⟩ (coarse M M) (coarse M M)

set_option maxRecDepth 100000 in
theorem star_thick : star 21 (thick 21 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem star_second : star 21 (second 21 0) = true := by decide +kernel

/-! ### Geometry -/

/-- Multiplication by `μ`. -/
noncomputable def T : Plane → Plane := rotScale (15/17) (5/17)

theorem T_iter (k : ℕ) (z : Plane) :
    T^[k] z = (((pw k).1 * z.1 - (pw k).2 * z.2) / 17 ^ k, ((pw k).2 * z.1 + (pw k).1 * z.2) / 17 ^ k) := by
  induction k with
  | zero => simp [pw]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [T, rotScale, pw]
    push_cast
    refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp <;> ring

theorem pw_sq (k : ℕ) : ((pw k).1 : ℝ) ^ 2 + ((pw k).2 : ℝ) ^ 2 = 250 ^ k := by
  induction k with
  | zero => simp [pw]
  | succ k ih =>
    simp only [pw]; push_cast
    rw [pow_succ (250:ℝ), ← ih]; ring

def E₁ : Set Plane := {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - 2 * t / 17, 5 * t / 17)}
def E₂ : Set Plane := {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (-4/5 - 7 * t / 85, 3/5 - 26 * t / 85)}
def D₁ : Set Plane := {z | (z.1 - 16/17) ^ 2 + (z.2 - 5/34) ^ 2 ≤ (1/50) ^ 2}

theorem rad_ge (M k q : ℕ) (hq : 0 < q) : 160 * 17 ^ M * (4651/5000 : ℝ) ^ k / q ≤ rad M k q := by
  have h0 : 0 < q * Nat.pow 5000 k := Nat.mul_pos hq (Nat.pow_pos (by norm_num))
  have h := Nat.lt_mul_div_succ (160 * Nat.pow 17 M * Nat.pow 4651 k) h0
  have h' : ((160 * Nat.pow 17 M * Nat.pow 4651 k : ℕ) : ℝ) <
      ((q * Nat.pow 5000 k * (160 * Nat.pow 17 M * Nat.pow 4651 k / (q * Nat.pow 5000 k) + 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  have e : (rad M k q : ℝ) = ((160 * Nat.pow 17 M * Nat.pow 4651 k / (q * Nat.pow 5000 k) + 1 : ℕ) : ℝ) := rfl
  rw [e, div_pow]
  rw [Nat.cast_mul (q * Nat.pow 5000 k)] at h'
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hq']
  have e1 : ((160 * Nat.pow 17 M * Nat.pow 4651 k : ℕ) : ℝ) = 160 * 17 ^ M * 4651 ^ k := by
    rw [Nat.cast_mul, Nat.cast_mul]; simp only [Nat.pow_eq]; push_cast; rfl
  have e2 : ((q * Nat.pow 5000 k : ℕ) : ℝ) = q * 5000 ^ k := by
    rw [Nat.cast_mul]; simp only [Nat.pow_eq]; push_cast; rfl
  rw [e1, e2] at h'
  have : (0:ℝ) < 5000 ^ k := by positivity
  rw [mul_div_assoc', div_le_iff₀ this]
  linarith

/-- `|μ|^k ≤ 0.9302^k`, for the coordinates of `Tᵏ u`. -/
theorem small (k : ℕ) {u1 u2 R : ℝ} (hR : 0 ≤ R) (hu : u1 ^ 2 + u2 ^ 2 ≤ R ^ 2) :
    |((pw k).1 * u1 - (pw k).2 * u2) / 17 ^ k| ≤ (4651/5000 : ℝ) ^ k * R ∧
      |((pw k).2 * u1 + (pw k).1 * u2) / 17 ^ k| ≤ (4651/5000 : ℝ) ^ k * R := by
  have h1 := pw_sq k
  have h2 : (250:ℝ) ^ k ≤ ((4651/5000 : ℝ) ^ k) ^ 2 * (17 ^ k) ^ 2 := by
    rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h3 : (0:ℝ) < 17 ^ k := by positivity
  have h4 : (0:ℝ) < (4651/5000) ^ k := by positivity
  have h5 : ((pw k).1 * u1 - (pw k).2 * u2) ^ 2 + ((pw k).2 * u1 + (pw k).1 * u2) ^ 2 ≤
      ((4651/5000 : ℝ) ^ k * R * 17 ^ k) ^ 2 := by
    calc ((pw k).1 * u1 - (pw k).2 * u2) ^ 2 + ((pw k).2 * u1 + (pw k).1 * u2) ^ 2
        = (((pw k).1:ℝ) ^ 2 + ((pw k).2:ℝ) ^ 2) * (u1 ^ 2 + u2 ^ 2) := by ring
      _ ≤ (((4651/5000 : ℝ) ^ k) ^ 2 * (17 ^ k) ^ 2) * R ^ 2 := by
          rw [h1]; exact mul_le_mul h2 hu (by positivity) (by positivity)
      _ = _ := by ring
  constructor
  · rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((pw k).2 * u1 + (pw k).1 * u2)]) (by positivity)
  · rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((pw k).1 * u1 - (pw k).2 * u2)]) (by positivity)

/-- The scale of the integer data. -/
noncomputable def sc (M : ℕ) : ℝ := 160 * 17 ^ M

/-- `z` is represented by a coarse piece and one of its children, with the labels `s`, `k`. -/
def Loc (M s k : ℕ) (z : Plane) : Prop :=
  ∃ c ∈ coarse M M, c.Has (sc M * z.1) (sc M * z.2) ∧ (k = 0 → s = 1 → c = thick M 0) ∧
    (k = 0 → s = 2 → c = second M 0) ∧ ∃ p ∈ kids M c, p.Has (sc M * z.1) (sc M * z.2) ∧
    p.arm = s ∧ p.k = k ∧ (p.disc = false → s = 1 → z ∈ T^[k] '' E₁)

theorem mem_coarse (M : ℕ) : ∀ n k, k < n → thick M k ∈ coarse M n ∧ second M k ∈ coarse M n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · obtain ⟨h1, h2⟩ := mem_coarse M n k h
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem mem_tail (M : ℕ) : ∀ n, tail M ∈ coarse M n
  | 0 => List.mem_cons_self
  | n + 1 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_tail M n))

theorem vi_cast {M k : ℕ} (h : k ≤ M) :
    ((vi M k).1 : ℝ) = 17 ^ M * ((pw k).1 / 17 ^ k) ∧ ((vi M k).2 : ℝ) = 17 ^ M * ((pw k).2 / 17 ^ k) := by
  have e : ((Int.ofNat (Nat.pow 17 (M - k)) : ℤ) : ℝ) = 17 ^ M / 17 ^ k := by
    have : (17:ℝ) ^ M = 17 ^ (M - k) * 17 ^ k := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [this, mul_div_assoc, div_self (by positivity), mul_one]
    simp
  simp only [vi]
  push_cast at e ⊢
  rw [e]
  constructor <;> ring

/-- Coordinates of the scaled vertices of level `k + 1` in terms of level `k`. -/
theorem vi_succ {M k : ℕ} (h : k < M) :
    ((vi M (k+1)).1 : ℝ) = 17 ^ M * ((15 * (pw k).1 - 5 * (pw k).2) / 17 ^ k / 17) ∧
      ((vi M (k+1)).2 : ℝ) = 17 ^ M * ((5 * (pw k).1 + 15 * (pw k).2) / 17 ^ k / 17) := by
  obtain ⟨h1, h2⟩ := vi_cast (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one] at h1 h2
  rw [h1, h2]; simp only [pw]; push_cast
  constructor <;> (rw [pow_succ]; field_simp)

theorem loc_second {M k : ℕ} (h : k < M) {x : Plane} (hx : x ∈ E₂) : Loc M 2 k (T^[k] x) := by
  obtain ⟨t, t0, t1, rfl⟩ := hx
  obtain ⟨a1, a2⟩ := vi_cast h.le
  obtain ⟨b1, b2⟩ := vi_succ h
  have key : (second M k).Has (sc M * (T^[k] (-4/5 - 7 * t / 85, 3/5 - 26 * t / 85)).1)
      (sc M * (T^[k] (-4/5 - 7 * t / 85, 3/5 - 26 * t / 85)).2) := by
    refine ⟨t, 0, 0, t0, t1, by simp [second], by simp [second], ?_, ?_⟩
    all_goals
      rw [T_iter]; simp only [second, sc]; push_cast; simp only [a1, a2, b1, b2]
      field_simp; ring
  refine ⟨second M k, (mem_coarse M M k h).2, key, fun _ h => absurd h (by norm_num), fun h0 _ => by rw [h0],
    second M k, ?_, key, rfl, rfl, fun _ h => absurd h (by norm_num)⟩
  simp [kids, second]

theorem loc_first {M k : ℕ} (h : k < M) {x : Plane} (hx : x ∈ E₁ ∪ D₁) : Loc M 1 k (T^[k] x) := by
  obtain ⟨a1, a2⟩ := vi_cast h.le
  obtain ⟨b1, b2⟩ := vi_succ h
  have M0 : (0:ℝ) < 17 ^ M := by positivity
  have k0 : (0:ℝ) < 17 ^ k := by positivity
  -- points of the disc
  have disc : x ∈ D₁ → Loc M 1 k (T^[k] x) := by
    intro hd
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = x.1 - 16/17 := ⟨_, rfl⟩
    obtain ⟨u2, hu2⟩ : ∃ u2, u2 = x.2 - 5/34 := ⟨_, rfl⟩
    have hu : u1 ^ 2 + u2 ^ 2 ≤ (1/50) ^ 2 := by rw [hu1, hu2]; exact hd
    obtain ⟨s1, s2⟩ := small k (by norm_num) hu
    obtain ⟨f, hf⟩ : ∃ f, f = sc M * (((pw k).1 * u1 - (pw k).2 * u2) / 17 ^ k) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = sc M * (((pw k).2 * u1 + (pw k).1 * u2) / 17 ^ k) := ⟨_, rfl⟩
    have sc0 : 0 < sc M := by unfold sc; positivity
    have r1 := rad_ge M k 100 (by norm_num)
    have r2 := rad_ge M k 50 (by norm_num)
    push_cast at r1 r2
    have hf1 : |f| ≤ sc M * ((4651/5000) ^ k * (1/50)) := by
      rw [hf, abs_mul, abs_of_pos sc0]; exact mul_le_mul_of_nonneg_left s1 sc0.le
    have hg1 : |g| ≤ sc M * ((4651/5000) ^ k * (1/50)) := by
      rw [hg, abs_mul, abs_of_pos sc0]; exact mul_le_mul_of_nonneg_left s2 sc0.le
    have e : sc M * ((4651/5000) ^ k * (1/50)) = 2 * (160 * 17 ^ M * (4651/5000 : ℝ) ^ k / 100) := by
      unfold sc; ring
    rw [e] at hf1 hg1
    have X1 : sc M * (T^[k] x).1 = 80 * ((vi M k).1 + (vi M (k+1)).1) + f := by
      rw [T_iter, hf, a1, b1, hu1, hu2]; unfold sc; field_simp; ring
    have X2 : sc M * (T^[k] x).2 = 80 * ((vi M k).2 + (vi M (k+1)).2) + g := by
      rw [T_iter, hg, a2, b2, hu1, hu2]; unfold sc; field_simp; ring
    refine ⟨thick M k, (mem_coarse M M k h).1, ⟨1/2, f, g, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩,
      fun h0 _ => by rw [h0], fun _ h => absurd h (by norm_num), ?_⟩
    · simp only [thick]; linarith
    · simp only [thick]; linarith
    · rw [X1]; simp only [thick]; push_cast; ring
    · rw [X2]; simp only [thick]; push_cast; ring
    · have hk : kids M (thick M k) = fine M k := rfl
      rw [hk]
      have F := abs_le.1 hf1
      have G := abs_le.1 hg1
      rcases le_total f 0 with f0 | f0 <;> rcases le_total g 0 with g0 | g0
      · refine ⟨_, show _ ∈ fine M k from .tail _ (.tail _ (.head _)), ⟨0, f + rad M k 100, g + rad M k 100, le_rfl, zero_le_one, ?_, ?_, ?_, ?_⟩, rfl, rfl,
          fun h => absurd h (by simp)⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · rw [X1]; push_cast; ring
        · rw [X2]; push_cast; ring
      · refine ⟨_, show _ ∈ fine M k from .tail _ (.tail _ (.tail _ (.head _))), ⟨0, f + rad M k 100, g - rad M k 100, le_rfl, zero_le_one, ?_, ?_, ?_, ?_⟩, rfl, rfl,
          fun h => absurd h (by simp)⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · rw [X1]; push_cast; ring
        · rw [X2]; push_cast; ring
      · refine ⟨_, show _ ∈ fine M k from .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), ⟨0, f - rad M k 100, g + rad M k 100, le_rfl, zero_le_one, ?_, ?_, ?_, ?_⟩, rfl, rfl,
          fun h => absurd h (by simp)⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · rw [X1]; push_cast; ring
        · rw [X2]; push_cast; ring
      · refine ⟨_, show _ ∈ fine M k from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), ⟨0, f - rad M k 100, g - rad M k 100, le_rfl, zero_le_one, ?_, ?_, ?_, ?_⟩, rfl, rfl,
          fun h => absurd h (by simp)⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · rw [X1]; push_cast; ring
        · rw [X2]; push_cast; ring
  rcases hx with hx | hx
  · obtain ⟨t, t0, t1, rfl⟩ := hx
    have hE : ((1 - 2 * t / 17, 5 * t / 17) : Plane) ∈ E₁ := ⟨t, t0, t1, rfl⟩
    have hth : (thick M k).Has (sc M * (T^[k] (1 - 2 * t / 17, 5 * t / 17)).1)
        (sc M * (T^[k] (1 - 2 * t / 17, 5 * t / 17)).2) := by
      have r2 := rad_ge M k 50 (by norm_num)
      have : (0:ℝ) ≤ rad M k 50 := le_trans (by positivity) r2
      refine ⟨t, 0, 0, t0, t1, by simpa [thick] using this, by simpa [thick] using this, ?_, ?_⟩
      all_goals
        rw [T_iter]; simp only [thick, sc]; push_cast; simp only [a1, a2, b1, b2]
        field_simp; ring
    rcases le_total t (7/16) with c1 | c1
    · refine ⟨thick M k, (mem_coarse M M k h).1, hth, fun h0 _ => by rw [h0], fun _ h => absurd h (by norm_num),
        _, show _ ∈ fine M k from .head _, ⟨t * (16/7), 0, 0, by positivity, by linarith, by simp, by simp, ?_, ?_⟩,
        rfl, rfl, fun _ _ => ⟨_, hE, rfl⟩⟩
      all_goals
        rw [T_iter]; simp only [sc]; push_cast; simp only [a1, a2, b1, b2]
        field_simp; ring
    · rcases le_total (9/16) t with c2 | c2
      · refine ⟨thick M k, (mem_coarse M M k h).1, hth, fun h0 _ => by rw [h0], fun _ h => absurd h (by norm_num),
          _, show _ ∈ fine M k from .tail _ (.head _), ⟨(1 - t) * (16/7), 0, 0, by nlinarith, by linarith, by simp, by simp, ?_, ?_⟩,
          rfl, rfl, fun _ _ => ⟨_, hE, rfl⟩⟩
        all_goals
          rw [T_iter]; simp only [sc]; push_cast; simp only [a1, a2, b1, b2]
          field_simp; ring
      · refine disc ?_
        change (1 - 2 * t / 17 - 16/17) ^ 2 + (5 * t / 17 - 5/34) ^ 2 ≤ (1/50) ^ 2
        have : (1 - 2 * t / 17 - 16/17) ^ 2 + (5 * t / 17 - 5/34) ^ 2 = 29/289 * (t - 1/2) ^ 2 := by ring
        rw [this]
        nlinarith
  · exact disc hx

theorem E₂_norm {x : Plane} (hx : x ∈ E₂) : x.1 ^ 2 + x.2 ^ 2 ≤ 1 ^ 2 := by
  obtain ⟨t, t0, t1, rfl⟩ := hx
  dsimp only; nlinarith

theorem E₁_norm {x : Plane} (hx : x ∈ E₁ ∪ D₁) : x.1 ^ 2 + x.2 ^ 2 ≤ 1 ^ 2 := by
  rcases hx with ⟨t, t0, t1, rfl⟩ | hx
  · dsimp only; nlinarith
  · have hx : (x.1 - 16/17) ^ 2 + (x.2 - 5/34) ^ 2 ≤ (1/50) ^ 2 := hx
    nlinarith [sq_nonneg (5 * (x.1 - 16/17) - 32 * (x.2 - 5/34)), sq_nonneg (32 * (x.1 - 16/17) + 5 * (x.2 - 5/34) - 13/20)]

theorem loc_tail_of {M : ℕ} (hM : M ≠ 0) {z : Plane} (h1 : |sc M * z.1| ≤ rad M M 1) (h2 : |sc M * z.2| ≤ rad M M 1) :
    Loc M 0 M z := by
  have key : (tail M).Has (sc M * z.1) (sc M * z.2) :=
    ⟨0, _, _, le_rfl, zero_le_one, h1, h2, by simp [tail], by simp [tail]⟩
  exact ⟨tail M, mem_tail M M, key, fun h => absurd h hM, fun h => absurd h hM, tail M, by simp [kids, tail], key,
    rfl, rfl, fun _ h => absurd h (by norm_num)⟩

theorem loc_zero {M : ℕ} (hM : M ≠ 0) : Loc M 0 M (0, 0) := by
  have r := rad_ge M M 1 one_pos
  have : (0:ℝ) ≤ rad M M 1 := le_trans (by positivity) r
  exact loc_tail_of hM (by simpa using this) (by simpa using this)

theorem loc_deep {M k : ℕ} (hM : M ≠ 0) (h : M ≤ k) {x : Plane} (hx : x.1 ^ 2 + x.2 ^ 2 ≤ 1 ^ 2) :
    Loc M 0 M (T^[k] x) := by
  obtain ⟨s1, s2⟩ := small k zero_le_one hx
  have r := rad_ge M M 1 one_pos
  have sc0 : 0 < sc M := by unfold sc; positivity
  have mono : (4651/5000 : ℝ) ^ k ≤ (4651/5000) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have r' : sc M * (4651/5000 : ℝ) ^ M ≤ rad M M 1 := by
    unfold sc; push_cast at r; linarith
  have r'' := mul_le_mul_of_nonneg_left mono sc0.le
  rw [mul_one] at s1 s2
  refine loc_tail_of hM ?_ ?_
  · rw [abs_mul, abs_of_pos sc0, T_iter]
    linarith [mul_le_mul_of_nonneg_left s1 sc0.le]
  · rw [abs_mul, abs_of_pos sc0, T_iter]
    linarith [mul_le_mul_of_nonneg_left s2 sc0.le]

/-! ### Angles -/

theorem _root_.InscribedSquare.IsSquare4.rot {A B C D : Plane} (h : IsSquare4 A B C D) : IsSquare4 B C D A := by
  obtain ⟨u, v, h0, rfl, rfl, rfl⟩ := h
  refine ⟨-v, u, ?_, ?_, ?_, ?_⟩
  · intro h; apply h0
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext h2 (by dsimp only; linarith)
  all_goals refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The union of two rays from `w` with linearly independent directions `p`, `q`. -/
def Angle (w p q : Plane) : Set Plane :=
  {z | ∃ s : ℝ, 0 ≤ s ∧ (z = (w.1 + s * p.1, w.2 + s * p.2) ∨ z = (w.1 + s * q.1, w.2 + s * q.2))}

/-- **An angle contains no square** (the local model of a corner, and the geometric core of index zero at
points that look like a corner). -/
theorem angle_no_square {w p q : Plane} (hpq : p.1 * q.2 - p.2 * q.1 ≠ 0) {A B C D : Plane} (hA : A ∈ Angle w p q)
    (hB : B ∈ Angle w p q) (hC : C ∈ Angle w p q) (hD : D ∈ Angle w p q) : ¬ IsSquare4 A B C D := by
  -- two consecutive vertices on one ray
  have adj : ∀ {p q : Plane}, p.1 * q.2 - p.2 * q.1 ≠ 0 → ∀ {A B C D : Plane}, IsSquare4 A B C D →
      (∃ s : ℝ, A = (w.1 + s * p.1, w.2 + s * p.2)) → (∃ s : ℝ, B = (w.1 + s * p.1, w.2 + s * p.2)) →
      C ∈ Angle w p q → D ∈ Angle w p q → False := by
    rintro p q hpq A B C D ⟨u, v, h0, e1, e2, e3⟩ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, -, hc⟩ ⟨d, -, hd⟩
    have h1 := congrArg Prod.fst e1; have h2 := congrArg Prod.snd e1
    dsimp only at h1 h2 e2 e3
    have u1 : u = (b - a) * p.1 := by linarith
    have v1 : v = (b - a) * p.2 := by linarith
    have hs : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases eq_or_ne p.1 0 with h | h
      · rcases eq_or_ne p.2 0 with h' | h'
        · rw [h, h'] at hpq; simp at hpq
        · positivity
      · positivity
    have hba : b - a ≠ 0 := fun h => h0 (by rw [u1, v1, h]; simp)
    have off : ∀ x y z : ℝ, w.1 + z * p.1 = w.1 + x * p.1 - v → w.2 + z * p.2 = w.2 + x * p.2 + u → False := by
      intro x y z k1 k2
      have : (b - a) * (p.1 ^ 2 + p.2 ^ 2) = 0 := by
        have k1' : v = (x - z) * p.1 := by linarith
        have k2' : u = (z - x) * p.2 := by linarith
        have : u * p.1 + v * p.2 = 0 := by rw [k1', k2']; ring
        rw [u1, v1] at this; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hba h
      · exact hs.ne' h
    rcases hc with hc | hc
    · rw [hc] at e2
      have k1 := congrArg Prod.fst e2; have k2 := congrArg Prod.snd e2
      dsimp only at k1 k2
      exact off b 0 c (by linarith) (by linarith)
    rcases hd with hd | hd
    · rw [hd] at e3
      have k1 := congrArg Prod.fst e3; have k2 := congrArg Prod.snd e3
      dsimp only at k1 k2
      exact off a 0 d (by linarith) (by linarith)
    rw [hc] at e2; rw [hd] at e3
    have k1 := congrArg Prod.fst e2; have k2 := congrArg Prod.snd e2
    have k3 := congrArg Prod.fst e3; have k4 := congrArg Prod.snd e3
    dsimp only at k1 k2 k3 k4
    have m1 : (c - d) * q.1 = (b - a) * p.1 := by linarith
    have m2 : (c - d) * q.2 = (b - a) * p.2 := by linarith
    have : (b - a) * (p.1 * q.2 - p.2 * q.1) = 0 := by linear_combination q.1 * m2 - q.2 * m1
    rcases mul_eq_zero.1 this with h | h
    · exact hba h
    · exact hpq h
  have swap : Angle w p q = Angle w q p := by
    ext z; constructor <;> (rintro ⟨s, hs, h | h⟩ <;> exact ⟨s, hs, by tauto⟩)
  have hqp : q.1 * p.2 - q.2 * p.1 ≠ 0 := fun h => hpq (by linarith)
  intro h
  have key : ∀ {A B C D : Plane}, IsSquare4 A B C D → A ∈ Angle w p q → B ∈ Angle w p q → C ∈ Angle w p q →
      D ∈ Angle w p q → (∃ s : ℝ, 0 ≤ s ∧ A = (w.1 + s * p.1, w.2 + s * p.2)) → False := by
    rintro A B C D h hA hB hC hD ⟨a, a0, ha⟩
    have hB' := hB; have hC' := hC; have hD' := hD
    obtain ⟨b, b0, hb | hb⟩ := hB'
    · exact adj hpq h ⟨a, ha⟩ ⟨b, hb⟩ hC hD
    obtain ⟨d, d0, hd | hd⟩ := hD'
    · exact adj hpq h.rot.rot.rot ⟨d, hd⟩ ⟨a, ha⟩ hB hC
    obtain ⟨c, c0, hc | hc⟩ := hC'
    · -- opposite vertices on each ray
      obtain ⟨u, v, h0, e1, e2, e3⟩ := h
      rw [ha] at e1 e2 e3; rw [hb] at e1; rw [hc] at e2; rw [hd] at e3
      have i1 := congrArg Prod.fst e1; have i2 := congrArg Prod.snd e1
      have k1 := congrArg Prod.fst e2; have k2 := congrArg Prod.snd e2
      have k3 := congrArg Prod.fst e3; have k4 := congrArg Prod.snd e3
      dsimp only at i1 i2 k1 k2 k3 k4
      have m1 : (a + c) * p.1 = (b + d) * q.1 := by linarith
      have m2 : (a + c) * p.2 = (b + d) * q.2 := by linarith
      have n1 : (a + c) * (p.1 * q.2 - p.2 * q.1) = 0 := by linear_combination q.2 * m1 - q.1 * m2
      have n2 : (b + d) * (p.1 * q.2 - p.2 * q.1) = 0 := by linear_combination p.2 * m1 - p.1 * m2
      have n1 := (mul_eq_zero.1 n1).resolve_right hpq
      have n2 := (mul_eq_zero.1 n2).resolve_right hpq
      have a0 : a = 0 := by linarith
      have b0 : b = 0 := by linarith
      rw [a0, b0] at i1 i2
      exact h0 (Prod.ext (by dsimp only; linarith) (by dsimp only; linarith))
    · exact adj hqp h.rot ⟨b, hb⟩ ⟨c, hc⟩ (swap ▸ hD) (swap ▸ hA)
  obtain ⟨a, a0, ha | ha⟩ := hA
  · exact key h ⟨a, a0, Or.inl ha⟩ hB hC hD ⟨a, a0, ha⟩
  · obtain ⟨b, b0, hb | hb⟩ := hB
    · exact key h.rot ⟨b, b0, Or.inl hb⟩ hC hD ⟨a, a0, Or.inr ha⟩ ⟨b, b0, hb⟩
    · exact adj hqp h ⟨a, ha⟩ ⟨b, hb⟩ (swap ▸ hC) (swap ▸ hD)

/-! ### The main theorem -/

theorem corner₁ {z : Plane} (h : z ∈ E₁ ∨ z ∈ T '' E₁) :
    z ∈ Angle (15/17, 5/17) (2, -5) (-55, 65) := by
  rcases h with ⟨t, t0, t1, rfl⟩ | ⟨_, ⟨t, t0, t1, rfl⟩, rfl⟩
  · exact ⟨(1 - t) / 17, by linarith, Or.inl (Prod.ext (by dsimp only; ring) (by dsimp only; ring))⟩
  · refine ⟨t / 289, by linarith, Or.inr (Prod.ext ?_ ?_)⟩ <;> (simp only [T, rotScale]; ring)

theorem corner₂ {z : Plane} (h : z ∈ E₂ ∨ z ∈ T '' E₂) :
    z ∈ Angle (-15/17, 5/17) (7, 26) (5, -85) := by
  rcases h with ⟨t, t0, t1, rfl⟩ | ⟨_, ⟨t, t0, t1, rfl⟩, rfl⟩
  · exact ⟨(1 - t) / 85, by linarith, Or.inl (Prod.ext (by dsimp only; ring) (by dsimp only; ring))⟩
  · refine ⟨t / 289, by linarith, Or.inr (Prod.ext ?_ ?_)⟩ <;> (simp only [T, rotScale]; ring)

theorem star_core {s : ℕ} (hs : s = 1 ∨ s = 2) {A B C D : Plane} (h : IsSquare4 A B C D) {sB kB sC kC sD kD : ℕ}
    (hA : Loc 21 s 0 A) (hB : Loc 21 sB kB B) (hC : Loc 21 sC kC C) (hD : Loc 21 sD kD D) :
    ((sB = s ∧ kB = 0) ∧ (sC = s ∧ kC = 0) ∧ sD = s ∧ kD = 0) ∨
      ((sB = s ∧ kB ≤ 1) ∧ (sC = s ∧ kC ≤ 1) ∧ (sD = s ∧ kD ≤ 1) ∧ (s = 1 → A ∈ T^[0] '' E₁ ∧
        B ∈ T^[kB] '' E₁ ∧ C ∈ T^[kC] '' E₁ ∧ D ∈ T^[kD] '' E₁)) := by
  obtain ⟨a, -, ha, a1, a2, a', ha', hpa, sa, ka, da⟩ := hA
  obtain ⟨b, hb, hpb0, -, -, b', hb', hpb, sb, kb, db⟩ := hB
  obtain ⟨c, hc, hpc0, -, -, c', hc', hpc, sc', kc, dc⟩ := hC
  obtain ⟨d, hd, hpd0, -, -, d', hd', hpd, sd, kd, dd⟩ := hD
  have hstar : star 21 a = true := by
    rcases hs with h | h
    · rw [a1 rfl h]; exact star_thick
    · rw [a2 rfl h]; exact star_second
  obtain ⟨u, v, -, e1, e2, e3⟩ := h
  have f1 : sc 21 * D.1 = sc 21 * A.1 - (sc 21 * B.2 - sc 21 * A.2) := by rw [e1, e3]; ring
  have f2 : sc 21 * D.2 = sc 21 * A.2 + (sc 21 * B.1 - sc 21 * A.1) := by rw [e1, e3]; ring
  have f3 : sc 21 * C.1 = sc 21 * B.1 - (sc 21 * B.2 - sc 21 * A.2) := by rw [e1, e2]; ring
  have f4 : sc 21 * C.2 = sc 21 * B.2 + (sc 21 * B.1 - sc 21 * A.1) := by rw [e1, e2]; ring
  rw [f1, f2] at hpd hpd0
  rw [f3, f4] at hpc hpc0
  obtain ⟨dl, cl, hcl, mD, mC⟩ := run_square (List.all_eq_true.1 hstar b hb) ha hpb0 hd hpd0 hc hpc0
  have hrun := List.all_eq_true.1 (List.all_eq_true.1 hcl a' ha') b' hb'
  obtain ⟨dl', cl', hcl', mD', mC'⟩ := run_square hrun hpa hpb (List.mem_flatMap.2 ⟨d, mD, hd'⟩) hpd
    (List.mem_flatMap.2 ⟨c, mC, hc'⟩) hpc
  unfold closeW at hcl'
  rw [Bool.or_eq_true] at hcl'
  have iB : b' ∈ b' :: (dl' ++ cl') := List.mem_cons_self
  have iC : c' ∈ b' :: (dl' ++ cl') := List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr mC'))
  have iD : d' ∈ b' :: (dl' ++ cl') := List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl mD'))
  rcases hcl' with h | h
  · left
    have g : ∀ p ∈ b' :: (dl' ++ cl'), p.arm = s ∧ p.k = 0 := fun p hp => by
      have := List.all_eq_true.1 h p hp
      rw [Bool.and_eq_true] at this
      exact ⟨(Nat.eq_of_beq_eq_true this.1).trans sa, (Nat.eq_of_beq_eq_true this.2).trans ka⟩
    have gB := g _ iB; have gC := g _ iC; have gD := g _ iD
    rw [sb, kb] at gB; rw [sc', kc] at gC; rw [sd, kd] at gD
    exact ⟨gB, gC, gD⟩
  · right
    rw [Bool.and_eq_true] at h
    have g : ∀ p ∈ b' :: (dl' ++ cl'), p.arm = s ∧ p.disc = false ∧ p.k ≤ 1 := fun p hp => by
      have := List.all_eq_true.1 h.2 p hp
      rw [Bool.and_eq_true, Bool.and_eq_true] at this
      refine ⟨(Nat.eq_of_beq_eq_true this.1.1).trans sa, by simpa using this.1.2, ?_⟩
      have := Nat.le_of_ble_eq_true this.2
      rwa [ka] at this
    have gB := g _ iB; have gC := g _ iC; have gD := g _ iD
    have qa : a'.disc = false := by simpa using h.1
    refine ⟨⟨sb ▸ gB.1, kb ▸ gB.2.2⟩, ⟨sc' ▸ gC.1, kc ▸ gC.2.2⟩, ⟨sd ▸ gD.1, kd ▸ gD.2.2⟩, fun h1 => ?_⟩
    exact ⟨da qa h1, db gB.2.1 (sb ▸ gB.1 ▸ h1), dc gC.2.1 (sc' ▸ gC.1 ▸ h1), dd gD.2.1 (sd ▸ gD.1 ▸ h1)⟩

/-- The germ with the sets `X k` on the first arm. -/
noncomputable def germ (X : ℕ → Set Plane) : Set Plane := {(0, 0)} ∪ ((⋃ k, T^[k] '' X k) ∪ ⋃ k, T^[k] '' E₂)

theorem T_iter_zero (k : ℕ) : T^[k] (0, 0) = (0, 0) := by rw [T_iter]; simp

theorem T_square {A B C D : Plane} (h : IsSquare4 (T A) (T B) (T C) (T D)) : IsSquare4 A B C D := by
  have hab : ((15/17 : ℝ), (5/17 : ℝ)) ≠ (0, 0) := fun h => by have := congrArg Prod.fst h; norm_num at this
  have := h.rotScale (α := (15/17) / ((15/17) ^ 2 + (5/17) ^ 2)) (β := -(5/17) / ((15/17) ^ 2 + (5/17) ^ 2))
    (by simpa using inv_ne hab (-1) (by norm_num))
  unfold T at this
  rwa [rotScale_inv hab, rotScale_inv hab, rotScale_inv hab, rotScale_inv hab] at this

theorem T_iter_square (k : ℕ) : ∀ {A B C D : Plane}, IsSquare4 (T^[k] A) (T^[k] B) (T^[k] C) (T^[k] D) → IsSquare4 A B C D := by
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    intro A B C D h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply'] at h
    exact ih (T_square h)

/-- `z` lies on the arm `s` (`1` or `2`) at level `k`. -/
def On (X : ℕ → Set Plane) (s k : ℕ) (z : Plane) : Prop :=
  (s = 1 ∧ z ∈ T^[k] '' X k) ∨ (s = 2 ∧ z ∈ T^[k] '' E₂)

theorem on_or_zero {X : ℕ → Set Plane} {z : Plane} (h : z ∈ germ X) : z = (0, 0) ∨ ∃ s k, On X s k z := by
  rcases h with h | h | h
  · exact Or.inl h
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact Or.inr ⟨1, k, Or.inl ⟨rfl, hk⟩⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact Or.inr ⟨2, k, Or.inr ⟨rfl, hk⟩⟩

/-- A square whose vertex `A` has the lowest level is impossible. -/
theorem first_vertex {X : ℕ → Set Plane} (hX : ∀ k, X k ⊆ E₁ ∪ D₁)
    (hfree : ∀ k, ∀ A ∈ X k, ∀ B ∈ X k, ∀ C ∈ X k, ∀ D ∈ X k, ¬ IsSquare4 A B C D) {A B C D : Plane} {n s : ℕ}
    (hA : On X s n A) (hB : B = (0, 0) ∨ ∃ s k, n ≤ k ∧ On X s k B) (hC : C = (0, 0) ∨ ∃ s k, n ≤ k ∧ On X s k C)
    (hD : D = (0, 0) ∨ ∃ s k, n ≤ k ∧ On X s k D) (h : IsSquare4 A B C D) : False := by
  -- divide by `μ^n`
  have key : ∀ {z : Plane}, (z = (0, 0) ∨ ∃ s k, n ≤ k ∧ On X s k z) → ∃ y s k, z = T^[n] y ∧ Loc 21 s k y ∧
      ((s = 1 → k ≤ 1 → ∃ x ∈ X (n + k), y = T^[k] x) ∧ (s = 2 → ∃ x ∈ E₂, y = T^[k] x)) := by
    rintro z (rfl | ⟨s, k, hk, ⟨rfl, x, hx, rfl⟩ | ⟨rfl, x, hx, rfl⟩⟩)
    · exact ⟨(0, 0), 0, 21, (T_iter_zero n).symm, loc_zero (by norm_num), fun h => absurd h (by norm_num),
        fun h => absurd h (by norm_num)⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rcases lt_or_ge j 21 with hj | hj
      · exact ⟨T^[j] x, 1, j, by rw [← Function.iterate_add_apply], loc_first hj (hX _ hx),
          fun _ _ => ⟨x, hx, rfl⟩, fun h => absurd h (by norm_num)⟩
      · exact ⟨T^[j] x, 0, 21, by rw [← Function.iterate_add_apply], loc_deep (by norm_num) hj (E₁_norm (hX _ hx)),
          fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rcases lt_or_ge j 21 with hj | hj
      · exact ⟨T^[j] x, 2, j, by rw [← Function.iterate_add_apply], loc_second hj hx,
          fun h => absurd h (by norm_num), fun _ => ⟨x, hx, rfl⟩⟩
      · exact ⟨T^[j] x, 0, 21, by rw [← Function.iterate_add_apply], loc_deep (by norm_num) hj (E₂_norm hx),
          fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  obtain ⟨B', sB, kB, rfl, lB, xB, yB⟩ := key hB
  obtain ⟨C', sC, kC, rfl, lC, xC, yC⟩ := key hC
  obtain ⟨D', sD, kD, rfl, lD, xD, yD⟩ := key hD
  have c1 : ((2:ℝ), (-5:ℝ)).1 * ((-55:ℝ), (65:ℝ)).2 - ((2:ℝ), (-5:ℝ)).2 * ((-55:ℝ), (65:ℝ)).1 ≠ 0 := by norm_num
  have c2 : ((7:ℝ), (26:ℝ)).1 * ((5:ℝ), (-85:ℝ)).2 - ((7:ℝ), (26:ℝ)).2 * ((5:ℝ), (-85:ℝ)).1 ≠ 0 := by norm_num
  have two : ∀ {z : Plane} {k : ℕ} {S : Set Plane}, k ≤ 1 → z ∈ T^[k] '' S → z ∈ S ∨ z ∈ T '' S := by
    intro z k S hk hz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · left; simpa using hz
    · right; simpa using hz
  rcases hA with ⟨rfl, A', hA', rfl⟩ | ⟨rfl, A', hA', rfl⟩
  · have h' := T_iter_square n h
    have lA : Loc 21 1 0 A' := loc_first (k := 0) (by norm_num) (hX _ hA')
    rcases star_core (Or.inl rfl) h' lA lB lC lD with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨r1, r2, r3, h2⟩
    · obtain ⟨x, hx, rfl⟩ := xB rfl (by norm_num)
      obtain ⟨y, hy, rfl⟩ := xC rfl (by norm_num)
      obtain ⟨z, hz, rfl⟩ := xD rfl (by norm_num)
      exact hfree n A' hA' _ hx _ hy _ hz h'
    · obtain ⟨u1, u2, u3, u4⟩ := h2 rfl
      exact angle_no_square c1 (corner₁ (two (Nat.zero_le _) u1)) (corner₁ (two r1.2 u2)) (corner₁ (two r2.2 u3))
        (corner₁ (two r3.2 u4)) h'
  · have h' := T_iter_square n h
    have lA : Loc 21 2 0 A' := loc_second (k := 0) (by norm_num) hA'
    have fin : (sB = 2 ∧ kB ≤ 1) ∧ (sC = 2 ∧ kC ≤ 1) ∧ sD = 2 ∧ kD ≤ 1 := by
      rcases star_core (Or.inr rfl) h' lA lB lC lD with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ | ⟨h1, h2, h3, -⟩
      · exact ⟨⟨h1, h2 ▸ zero_le_one⟩, ⟨h3, h4 ▸ zero_le_one⟩, h5, h6 ▸ zero_le_one⟩
      · exact ⟨h1, h2, h3⟩
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := fin
    obtain ⟨x, hx, rfl⟩ := yB h1
    obtain ⟨y, hy, rfl⟩ := yC h3
    obtain ⟨z, hz, rfl⟩ := yD h5
    exact angle_no_square c2 (corner₂ (Or.inl hA')) (corner₂ (two h2 ⟨x, hx, rfl⟩)) (corner₂ (two h4 ⟨y, hy, rfl⟩))
      (corner₂ (two h6 ⟨z, hz, rfl⟩)) h'

/-- **Sinks with arbitrary insertions.**  If the sets `X k ⊆ E₁ ∪ D₁` contain no squares, neither does the germ. -/
theorem sink_free {X : ℕ → Set Plane} (hX : ∀ k, X k ⊆ E₁ ∪ D₁)
    (hfree : ∀ k, ∀ A ∈ X k, ∀ B ∈ X k, ∀ C ∈ X k, ∀ D ∈ X k, ¬ IsSquare4 A B C D) {A B C D : Plane}
    (hA : A ∈ germ X) (hB : B ∈ germ X) (hC : C ∈ germ X) (hD : D ∈ germ X) : ¬ IsSquare4 A B C D := by
  intro h
  classical
  have hex : ∃ n, ∃ s, On X s n A ∨ On X s n B ∨ On X s n C ∨ On X s n D := by
    rcases on_or_zero hA with a | ⟨s, k, a⟩
    · rcases on_or_zero hB with b | ⟨s, k, b⟩
      · exfalso
        obtain ⟨u, v, h0, e, -, -⟩ := h
        rw [a, b] at e
        have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
        dsimp only at e1 e2
        exact h0 (Prod.ext (by dsimp only; linarith) (by dsimp only; linarith))
      · exact ⟨k, s, Or.inr (Or.inl b)⟩
    · exact ⟨k, s, Or.inl a⟩
  obtain ⟨n, ⟨s, hs⟩, hmin⟩ : ∃ n, (∃ s, On X s n A ∨ On X s n B ∨ On X s n C ∨ On X s n D) ∧
      ∀ m, (∃ s, On X s m A ∨ On X s m B ∨ On X s m C ∨ On X s m D) → n ≤ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩
  have up : ∀ {z : Plane}, z ∈ germ X → (∀ s k, On X s k z → n ≤ k) → z = (0, 0) ∨ ∃ s k, n ≤ k ∧ On X s k z :=
    fun hz hk => (on_or_zero hz).imp id fun ⟨s, k, hh⟩ => ⟨s, k, hk s k hh, hh⟩
  have uA := up hA fun s k hh => hmin k ⟨s, Or.inl hh⟩
  have uB := up hB fun s k hh => hmin k ⟨s, Or.inr (Or.inl hh)⟩
  have uC := up hC fun s k hh => hmin k ⟨s, Or.inr (Or.inr (Or.inl hh))⟩
  have uD := up hD fun s k hh => hmin k ⟨s, Or.inr (Or.inr (Or.inr hh))⟩
  rcases hs with hs | hs | hs | hs
  · exact first_vertex hX hfree hs uB uC uD h
  · exact first_vertex hX hfree hs uC uD uA h.rot
  · exact first_vertex hX hfree hs uD uA uB h.rot.rot
  · exact first_vertex hX hfree hs uA uB uC h.rot.rot.rot

theorem E₁_free {A B C D : Plane} (hA : A ∈ E₁) (hB : B ∈ E₁) (hC : C ∈ E₁) (hD : D ∈ E₁) : ¬ IsSquare4 A B C D :=
  angle_no_square (w := (15/17, 5/17)) (p := (2, -5)) (q := (-55, 65)) (by norm_num) (corner₁ (Or.inl hA))
    (corner₁ (Or.inl hB)) (corner₁ (Or.inl hC)) (corner₁ (Or.inl hD))

/-- **The sink of the paper is square-free** (Theorem 13.8, first part). -/
theorem plain_sink_free {A B C D : Plane} (hA : A ∈ germ fun _ => E₁) (hB : B ∈ germ fun _ => E₁)
    (hC : C ∈ germ fun _ => E₁) (hD : D ∈ germ fun _ => E₁) : ¬ IsSquare4 A B C D :=
  sink_free (fun _ => subset_union_left) (fun _ _ hA _ hB _ hC _ hD => E₁_free hA hB hC hD) hA hB hC hD

/-- The similarity that maps the horizontal axis to the line through `E₁` and the origin to its midpoint;
it scales by `√29/310 < 1/57`, so that the coil lies in `D₁`. -/
noncomputable def place (z : Plane) : Plane := (16/17 + (-2 * z.1 - 5 * z.2) / 310, 5/34 + (5 * z.1 - 2 * z.2) / 310)

theorem place_square {A B C D : Plane} (h : IsSquare4 (place A) (place B) (place C) (place D)) : IsSquare4 A B C D := by
  obtain ⟨u, v, h0, e1, e2, e3⟩ := h
  simp only [place, Prod.mk.injEq] at e1 e2 e3
  refine ⟨310 * (-2 * u + 5 * v) / 29, 310 * (-5 * u - 2 * v) / 29, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact h0 (Prod.ext (by dsimp only; linarith) (by dsimp only; linarith))
  all_goals refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith

/-- The edge `E₁` with the coil of `Coil.lean`, `t` radians of rotation, inserted in the disc `D₁`. -/
noncomputable def coilEdge (t : ℝ) : Set Plane := place '' Coil.coil t ∩ (E₁ ∪ D₁)

/-- **A square-free sink with coils.**  Every edge of the first arm carries a coil of relative radius about `1/57`,
the `k`-th one with `t k` radians of rotation.  The number of turns is arbitrary, so the germ need not be Liouville
regular, and the discs `10·Tᵏ(D₁)` overlap. -/
theorem coil_sink_free {t : ℕ → ℝ} (ht : ∀ k, 0 < t k) {A B C D : Plane}
    (hA : A ∈ germ fun k => coilEdge (t k)) (hB : B ∈ germ fun k => coilEdge (t k))
    (hC : C ∈ germ fun k => coilEdge (t k)) (hD : D ∈ germ fun k => coilEdge (t k)) : ¬ IsSquare4 A B C D := by
  refine sink_free (fun _ => inter_subset_right) ?_ hA hB hC hD
  rintro k _ ⟨⟨a, ha, rfl⟩, -⟩ _ ⟨⟨b, hb, rfl⟩, -⟩ _ ⟨⟨c, hc, rfl⟩, -⟩ _ ⟨⟨d, hd, rfl⟩, -⟩ h
  exact Coil.coil_square_free (ht k) ha hb hc hd (place_square h)

/-- Nothing is cut off by the intersection with `E₁ ∪ D₁` near `E₁`: a point of the coil in the disc
`|z|² ≤ 101/100`, where the coil differs from the axis, is mapped to `D₁`. -/
theorem place_disc {z : Plane} (h : z.1 ^ 2 + z.2 ^ 2 ≤ 101/100) : place z ∈ D₁ := by
  change (16/17 + (-2 * z.1 - 5 * z.2) / 310 - 16/17) ^ 2 + (5/34 + (5 * z.1 - 2 * z.2) / 310 - 5/34) ^ 2 ≤ (1/50) ^ 2
  have : (16/17 + (-2 * z.1 - 5 * z.2) / 310 - 16/17) ^ 2 + (5/34 + (5 * z.1 - 2 * z.2) / 310 - 5/34) ^ 2 =
      29 / 310 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
  rw [this]; nlinarith

end InscribedSquare.Sink
