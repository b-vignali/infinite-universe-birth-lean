/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.EventCount
public import UniverseBirth.Threshold.Birth.Mixtures

/-!
# One step of the descent for existence
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth.Near

open Finset

variable {d : ℕ} (U : Reg d)

/-- The small quantity at the scale `y`. -/
noncomputable def q (y : ℝ) : ℝ := Real.exp (-(y / 4))

lemma q_pos (y : ℝ) : 0 < q y := Real.exp_pos _

lemma q_step (y : ℝ) : 117 / 100 * q y ≤ q (y - Real.log 2) := by
  have h : q (y - Real.log 2) = Real.exp (Real.log 2 / 4) * q y := by
    rw [q, q, ← Real.exp_add]; congr 1; ring
  rw [h]
  refine mul_le_mul_of_nonneg_right ?_ (q_pos y).le
  linarith [Real.add_one_le_exp (Real.log 2 / 4), Real.log_two_gt_d9]

lemma exp_half (y : ℝ) : Real.exp (y - Real.log 2) = Real.exp y / 2 := by
  rw [Real.exp_sub, Real.exp_log two_pos]

/-- The numerical conditions on the scale. -/
structure Num (C a y : ℝ) : Prop where
  big : 128 ≤ y
  q_le : q y ≤ 1 / 40
  cub : (y + C) ^ 3 ≤ (y - Real.log 2) ^ 4
  old_le : U.v U.η₁ ≤ y + C
  nonneg : 0 ≤ (y - Real.log 2) ^ 4 / 2 - y ^ 3
  time_le : y + C - U.v 0 ≤ U.g₀ * ((y - Real.log 2) ^ 4 / 2 - y ^ 3)
  early : -(y ^ 4 / 2) < U.η₁
  loss : (1 + 1 / (2 * a)) * q y ≤ 1

lemma eventually_num (C : ℝ) (a : ℝ) : ∀ᶠ y : ℝ in atTop, Num U C a y := by
  have hg := U.g₀_pos
  have hq : Tendsto q atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  have hq2 : Tendsto (fun y => (1 + 1 / (2 * a)) * q y) atTop (𝓝 0) := by
    simpa using hq.const_mul (1 + 1 / (2 * a))
  filter_upwards [eventually_ge_atTop 128, hq.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 40),
    hq2.eventually_le_const one_pos, eventually_ge_atTop |C|, eventually_ge_atTop (U.v U.η₁ - C),
    eventually_ge_atTop (|C - U.v 0| / U.g₀), eventually_ge_atTop (1 / U.g₀),
    eventually_gt_atTop (|U.η₁|)] with y h1 h2 h3 h4 h5 h6 h7 h8
  have hL := Real.log_two_lt_d9
  have h0 : (0 : ℝ) < y := by linarith
  have hhalf : y / 2 ≤ y - Real.log 2 := by linarith
  have h9 : y ^ 4 / 16 ≤ (y - Real.log 2) ^ 4 := by
    calc y ^ 4 / 16 = (y / 2) ^ 4 := by ring
      _ ≤ _ := by gcongr
  have h10 : 128 * y ^ 3 ≤ y ^ 4 := by
    rw [show y ^ 4 = y * y ^ 3 by ring]; gcongr
  have h11 : 0 < y ^ 3 := by positivity
  have h12 : 2 * y ≤ y ^ 3 := by nlinarith [mul_pos h0 h0]
  refine ⟨h1, h2, ?_, by linarith, by linarith, ?_, ?_, h3⟩
  · have h13 : (y + C) ^ 3 ≤ (2 * y) ^ 3 := by
      have := neg_abs_le C
      exact pow_le_pow_left₀ (by linarith) (by linarith [le_abs_self C]) 3
    calc _ ≤ (2 * y) ^ 3 := h13
      _ = 8 * y ^ 3 := by ring
      _ ≤ _ := by linarith
  · rw [div_le_iff₀ hg] at h6 h7
    have h14 : y + C - U.v 0 ≤ U.g₀ * y ^ 2 * 2 := by
      have := le_abs_self (C - U.v 0)
      nlinarith [mul_pos hg h0, mul_le_mul_of_nonneg_left h7 h0.le,
        mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ y) (mul_pos hg h0).le]
    refine h14.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    nlinarith [mul_pos h0 h0]
  · have := neg_abs_le U.η₁
    nlinarith [mul_pos h0 h0]

/-- The far region at the scale `y`. -/
def farS (d : ℕ) (y : ℝ) : Set (Mink d) := {z | y ^ 4 / 2 ≤ ‖z.x‖ + z.t}

lemma farS_upper (y : ℝ) : IsUpperSet (farS d y) := by
  intro z z' h hz
  have h : ‖z'.x - z.x‖ ≤ z'.t - z.t := h
  have hz : y ^ 4 / 2 ≤ ‖z.x‖ + z.t := hz
  change y ^ 4 / 2 ≤ ‖z'.x‖ + z'.t
  have := norm_le_norm_add_norm_sub z'.x z.x
  linarith

variable {S : Set (Mink d)}

/-- `D` is under the ceiling of the scale `y`. -/
def Under (c y : ℝ) (D : Finset S) : Prop :=
  ∀ z ∈ D, ‖(z : Mink d).x‖ ≤ y ^ 4 → U.score c z ≤ y + 1 / y

open Classical in
/-- The state of the descent at the scale `y`. -/
def State (c a b : ℝ) (D : Finset S) (y : ℝ) : Prop :=
  ∃ (𝒜 : Finset (Finset S)) (w : Finset S → ℝ), (∀ A, 0 ≤ w A) ∧ ∑ A ∈ 𝒜, w A ≤ 1 ∧
    1 - 6 * (1 + 1 / (2 * a)) * q y ≤ ∑ A ∈ 𝒜, w A ∧ WordsLe 𝒜 w D ∧
    (∀ A ∈ 𝒜, IsLowerSet (A : Set S) ∧ a * (1 - 20 * q y) * Real.exp y ≤ #A ∧
      #A ≤ b * (1 + 20 * q y) * Real.exp y ∧ Under U c y A ∧ U.Far y A) ∧
    ∑ A ∈ 𝒜, w A * (#(A.filter fun z : S => (z : Mink d) ∈ farS d y) : ℝ) ≤ 3 / y * Real.exp y

variable {U}

lemma cube_le {z w : ℝ} (hw : 0 ≤ w) (h : z ^ 3 ≤ w) : z ≤ w ^ (1 / 3 : ℝ) := by
  rcases le_or_gt z 0 with h0 | h0
  · exact h0.trans (Real.rpow_nonneg hw _)
  · have e : z = (z ^ 3) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    rw [e]; exact Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- Under the ceiling, the level is bounded. -/
lemma level_le (hT : U.tail U.η₁ < ∞) {c y : ℝ} (hc : 0 ≤ c) (hy : 1 ≤ y) {z : Mink d} (hz : U.η₁ ≤ z.t)
    (h : U.score c z ≤ y + 1 / y) :
    U.v z.t ≤ y + (1 + c * (U.tail U.η₁).toReal) - (d + 1) * Real.log (1 + ‖z.x‖ ^ 2) := by
  have h1 : (U.tail z.t).toReal ≤ (U.tail U.η₁).toReal :=
    ENNReal.toReal_mono hT.ne (lintegral_mono_set (Set.Ici_subset_Ici.2 hz))
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  have h3 : 1 / y ≤ 1 := (div_le_one (by linarith)).2 hy
  unfold Reg.score at h
  linarith

lemma level_le' (hT : U.tail U.η₁ < ∞) {c a y : ℝ} (hc : 0 ≤ c)
    (hN : Num U (1 + c * (U.tail U.η₁).toReal) a y) {z : Mink d} (h : U.score c z ≤ y + 1 / y) :
    U.v z.t ≤ y + (1 + c * (U.tail U.η₁).toReal) := by
  rcases le_total U.η₁ z.t with h1 | h1
  · have h2 := level_le hT hc (by linarith [hN.big]) h1 h
    have h3 : 0 ≤ Real.log (1 + ‖z.x‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖z.x‖])
    have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ d + 1) h3
    linarith
  · exact (U.v_strictMono.monotone h1).trans hN.old_le

/-- `Far` at the next scale. -/
lemma far_step (hT : U.tail U.η₁ < ∞) {c a y : ℝ} (hc : 0 ≤ c)
    (hN : Num U (1 + c * (U.tail U.η₁).toReal) a y) {A B : Finset S} (hBA : B ⊆ A) (hu : Under U c y A)
    (hf : U.Far y A) : U.Far (y - Real.log 2) B := by
  intro z hz h
  rcases le_or_gt ‖(z : Mink d).x‖ (y ^ 4) with h1 | h1
  · exact cube_le (norm_nonneg _) (by
      rcases le_or_gt 0 (U.v (z : Mink d).t) with h0 | h0
      · refine (pow_le_pow_left₀ h0 (level_le' hT hc hN (hu z (hBA hz) h1)) 3).trans (hN.cub.trans h.le)
      · exact (Odd.pow_neg (by decide) h0).le.trans (norm_nonneg _))
  · exact hf z (hBA hz) h1

/-- The elements that enter the far region are in the fixed region. -/
lemma enter (hT : U.tail U.η₁ < ∞) {c a y : ℝ} (hc : 0 ≤ c)
    (hN : Num U (1 + c * (U.tail U.η₁).toReal) a y) {A : Finset S} (hu : Under U c y A) {T : Set (Mink d)}
    (hT1 : ∀ z : Mink d, z.t ≤ U.η₁ → ‖z.x‖ + z.t ≤ y ^ 4 → z ∈ T)
    (hT2 : ∀ z : Mink d, ‖z.x‖ ≤ y ^ 4 → y ^ 3 ≤ ‖z.x‖ → U.v z.t ≤ y + (1 + c * (U.tail U.η₁).toReal) -
      (d + 1) * Real.log (1 + ‖z.x‖ ^ 2) → z ∈ T)
    {z : S} (hz : z ∈ A) (h1 : (z : Mink d) ∈ farS d (y - Real.log 2)) (h2 : (z : Mink d) ∉ farS d y) :
    (z : Mink d) ∈ T := by
  have h1 : (y - Real.log 2) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t := h1
  have h2 : ‖(z : Mink d).x‖ + (z : Mink d).t < y ^ 4 / 2 := not_le.1 h2
  have hy4 : 0 ≤ y ^ 4 := by positivity
  rcases le_or_gt (z : Mink d).t U.η₁ with h3 | h3
  · exact hT1 _ h3 (by linarith)
  have h4 : ‖(z : Mink d).x‖ ≤ y ^ 4 := by
    by_contra h; push Not at h; linarith [hN.early]
  have h5 := hu z hz h4
  refine hT2 _ h4 ?_ (level_le hT hc (by linarith [hN.big]) h3.le h5)
  by_contra h; push Not at h
  have h6 : (y - Real.log 2) ^ 4 / 2 - y ^ 3 < (z : Mink d).t := by linarith
  have h7 := U.v_sub_ge (hN.nonneg.trans h6.le)
  have h8 := level_le' hT hc hN h5
  have h9 := mul_lt_mul_of_pos_left h6 U.g₀_pos
  linarith [hN.time_le]

open Classical in
lemma card_enter {A : Finset S} {F F' T : Set (Mink d)} (hf : (S ∩ T).Finite)
    (h : ∀ z ∈ A, (z : Mink d) ∈ F' → (z : Mink d) ∉ F → (z : Mink d) ∈ T) :
    (#(A.filter fun z : S => (z : Mink d) ∈ F') : ℝ) ≤
      #(A.filter fun z : S => (z : Mink d) ∈ F) + (S ∩ T).ncard := by
  have h1 : A.filter (fun z : S => (z : Mink d) ∈ F') ⊆
      A.filter (fun z : S => (z : Mink d) ∈ F) ∪ A.filter (fun z : S => (z : Mink d) ∈ T) := by
    intro z hz
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hz
    by_cases h4 : (z : Mink d) ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h2, h4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, h z h2 h3 h4⟩)
  have h2 : #(A.filter fun z : S => (z : Mink d) ∈ T) ≤ (S ∩ T).ncard := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)), ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ hf
    intro z hz
    obtain ⟨z', h3, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hz)
    exact ⟨z'.2, (Finset.mem_filter.1 h3).2⟩
  exact_mod_cast (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by gcongr))

/-- The bounds on the size at the next scale. -/
lemma size_step {a b y n m : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : q y ≤ 1 / 40)
    (h1 : a * (1 - 20 * q y) * Real.exp y ≤ n) (h2 : n ≤ b * (1 + 20 * q y) * Real.exp y)
    (h : |m - n / 2| ≤ q y * n) :
    a * (1 - 20 * q (y - Real.log 2)) * Real.exp (y - Real.log 2) ≤ m ∧
      m ≤ b * (1 + 20 * q (y - Real.log 2)) * Real.exp (y - Real.log 2) := by
  have hq0 := q_pos y
  have hs := q_step y
  have he := Real.exp_pos y
  rw [exp_half]
  obtain ⟨h3, h4⟩ := abs_le.1 h
  constructor
  · have h5 : n * (1 / 2 - q y) ≤ m := by linarith
    refine le_trans ?_ h5
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by linarith))
    have h6 : (1 - 20 * q (y - Real.log 2)) / 2 ≤ (1 - 20 * q y) * (1 / 2 - q y) := by nlinarith
    calc _ = a * Real.exp y * ((1 - 20 * q (y - Real.log 2)) / 2) := by ring
      _ ≤ a * Real.exp y * ((1 - 20 * q y) * (1 / 2 - q y)) := by gcongr
      _ = _ := by ring
  · have h5 : m ≤ n * (1 / 2 + q y) := by linarith
    refine h5.trans ((mul_le_mul_of_nonneg_right h2 (by linarith)).trans ?_)
    have h6 : (1 + 20 * q y) * (1 / 2 + q y) ≤ (1 + 20 * q (y - Real.log 2)) / 2 := by nlinarith
    calc _ = b * Real.exp y * ((1 + 20 * q y) * (1 / 2 + q y)) := by ring
      _ ≤ b * Real.exp y * ((1 + 20 * q (y - Real.log 2)) / 2) := by gcongr
      _ = _ := by ring

/-- The part of the space over the next ceiling. -/
def Above (U : Reg d) (c y : ℝ) : Set (Mink d) := {z | ‖z.x‖ ≤ (y - Real.log 2) ^ 4 ∧
  y - Real.log 2 + 1 / (y - Real.log 2) < U.score c z}

/-- The loss of one step. -/
lemma loss_le {a y n : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hn : a / 2 * Real.exp y ≤ n) :
    n / (4 * (q y * n) ^ 2) + Real.exp (2 * y) * Real.exp (-(4 * y)) ≤ (1 + 1 / (2 * a)) * q y := by
  have hq := q_pos y
  have he := Real.exp_pos y
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have e1 : q y ^ 4 * Real.exp y = 1 := by
    rw [q, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
  have h1 : n / (4 * (q y * n) ^ 2) ≤ 1 / (2 * a) * q y := by
    have h2 : n / (4 * (q y * n) ^ 2) = 1 / (4 * q y ^ 2 * n) := by field_simp
    have hq1 : q y ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : 2 * a ≤ q y * (4 * q y ^ 2 * n) := by
      have h4 : a / 2 ≤ q y ^ 4 * n := by
        have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ q y ^ 4)
        have e : q y ^ 4 * (a / 2 * Real.exp y) = a / 2 * (q y ^ 4 * Real.exp y) := by ring
        rwa [e, e1, mul_one] at this
      have h5 : q y ^ 4 * n ≤ q y ^ 3 * n := by
        gcongr ?_ * n; exact pow_le_pow_of_le_one hq.le hq1 (by norm_num)
      linarith
    rw [h2, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h3
  have h2 : Real.exp (2 * y) * Real.exp (-(4 * y)) ≤ q y := by
    rw [← Real.exp_add, q]; exact Real.exp_le_exp.2 (by linarith)
  linarith

open Classical in
/-- **One step of the descent.** -/
theorem step (hH : HalvingLaw) (hT : U.tail U.η₁ < ∞) {c a b y : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b)
    (hN : Num U (1 + c * (U.tail U.η₁).toReal) a y)
    (hB : ∀ A : Finset S, IsLowerSet (A : Set S) → Under U c y A → U.Far y A → Blocks S y A (Above U c y))
    {T : Set (Mink d)} (hTf : (S ∩ T).Finite) (hTc : ((S ∩ T).ncard : ℝ) ≤ Real.exp y / y ^ 2)
    (hT1 : ∀ z : Mink d, z.t ≤ U.η₁ → ‖z.x‖ + z.t ≤ y ^ 4 → z ∈ T)
    (hT2 : ∀ z : Mink d, ‖z.x‖ ≤ y ^ 4 → y ^ 3 ≤ ‖z.x‖ → U.v z.t ≤ y + (1 + c * (U.tail U.η₁).toReal) -
      (d + 1) * Real.log (1 + ‖z.x‖ ^ 2) → z ∈ T)
    {D : Finset S} (h : State U c a b D y) : State U c a b D (y - Real.log 2) := by
  obtain ⟨𝒜, w, w0, w1, wL, wW, wA, wF⟩ := h
  have hy := hN.big
  have hq := q_pos y
  have hL := Real.log_two_lt_d9
  have hL' := Real.log_two_gt_d9
  have H : ∀ A : Finset S, ∃ r : Finset S → ℝ, (∀ A', 0 ≤ r A') ∧ (IsLowerSet (A : Set S) →
      (∀ A', r A' ≠ 0 → A' ⊆ A ∧ IsLowerSet (A' : Set S)) ∧
      ∑ A' ∈ A.powerset, r A' = 1 ∧
      (∀ (k : ℕ) (p : Fin k → S),
        ∑ A' ∈ A.powerset with k ≤ #A', r A' * wordProb A' p ≤ wordProb A p) ∧
      (∀ F : Set S, IsUpperSet F →
        ∑ A' ∈ A.powerset, r A' * (#(A'.filter (· ∈ F)) : ℝ) ≤ (#(A.filter (· ∈ F)) : ℝ) / 2) ∧
      (∀ t : ℝ, 0 < t →
        ∑ A' ∈ A.powerset with t < |(#A' : ℝ) - #A / 2|, r A' ≤ #A / (4 * t ^ 2)) ∧
      ∀ (H R : Set (Mink d)) (W : Mink d → ℝ) (g ε : ℝ), IsUpperSet H → R ⊆ H → (S ∩ R).Finite →
        (∀ x ∈ A, (x : Mink d) ∈ H → (x : Mink d) ∈ R) → badProb (S ∩ R) W g ≤ ε →
        ∑ A' ∈ A.powerset with ∃ x : S, x ∈ A' ∧ (x : Mink d) ∈ H ∧ 1 / 2 + g ≤ W x, r A' ≤
          (S ∩ R).ncard * ε) := by
    intro A
    by_cases hA : IsLowerSet (A : Set S)
    · obtain ⟨r, r0, r1⟩ := hH (Mink d) S A hA
      exact ⟨r, r0, fun _ => r1⟩
    · exact ⟨0, fun _ => le_rfl, fun h => absurd h hA⟩
  choose r r0 r1 using H
  obtain ⟨good, hgood⟩ : ∃ good : Finset S → Finset S → Prop, ∀ A B, good A B ↔
      (|(#B : ℝ) - #A / 2| ≤ q y * #A ∧ ∀ x ∈ B, (x : Mink d) ∉ Above U c y) := ⟨_, fun _ _ => Iff.rfl⟩
  have hbad : ∀ A ∈ 𝒜, ∑ A' ∈ A.powerset with ¬ good A A', r A A' ≤ (1 + 1 / (2 * a)) * q y := by
    intro A hA
    obtain ⟨a1, a2, a3, a4, a5⟩ := wA A hA
    obtain ⟨-, -, -, -, b5, b6⟩ := r1 A a1
    obtain ⟨H, R, W, c1, c2, c3, c4, c5, c6, c7⟩ := hB A a1 a4 a5
    have hn : a / 2 * Real.exp y ≤ #A := by
      refine le_trans ?_ a2
      have := hN.q_le
      gcongr; nlinarith
    have hn0 : (0 : ℝ) < #A := lt_of_lt_of_le (by positivity) hn
    have d1 := b5 (q y * #A) (by positivity)
    have d2 := (b6 H R W _ _ c1 c2 c3 c5 c6).trans
      (mul_le_mul_of_nonneg_right c4 (Real.exp_pos _).le)
    refine le_trans ?_ ((add_le_add d1 d2).trans (loss_le ha (by linarith) hn))
    rw [← Finset.sum_union_inter]
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => r0 _ _)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => r0 _ _
    intro B hB
    obtain ⟨e1, e2⟩ := Finset.mem_filter.1 hB
    by_cases e3 : |(#B : ℝ) - #A / 2| ≤ q y * #A
    · have e4 : ∃ x ∈ B, (x : Mink d) ∈ Above U c y := by
        by_contra h; push Not at h; exact e2 ((hgood _ _).2 ⟨e3, h⟩)
      obtain ⟨x, hx, hx2⟩ := e4
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨e1, x, hx, c7 _ hx2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨e1, not_le.1 e3⟩)
  have hK : 0 < 1 + 1 / (2 * a) := by positivity
  obtain ⟨ℬ, w', f0, f1, f2, f3, f4, f5⟩ := refine_mix w0 w1 wW r r0 (fun A hA => (r1 A (wA A hA).1).2.1)
    (fun A hA => (r1 A (wA A hA).1).2.2.1) good hN.loss (by positivity)
    (L := 6 * (1 + 1 / (2 * a)) * q y) (by positivity) hbad wL
  refine ⟨ℬ, w', f0, f1, le_trans ?_ f2, f3, fun B hB' => ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (q_step y) hK.le, mul_pos hK hq]
  · obtain ⟨A, hA, g1, g2, g3⟩ := f4 B hB'
    rw [hgood] at g2
    obtain ⟨a1, a2, a3, a4, a5⟩ := wA A hA
    obtain ⟨s1, s2⟩ := size_step ha hb hN.q_le a2 a3 g2.1
    refine ⟨((r1 A a1).1 B g3).2, s1, s2, fun z hz h1 => ?_, far_step hT hc hN g1 a4 a5⟩
    by_contra h2
    exact g2.2 z hz ⟨h1, not_le.1 h2⟩
  · refine (f5 (fun B => (#(B.filter fun z : S => (z : Mink d) ∈ farS d (y - Real.log 2)) : ℝ))
      fun _ => Nat.cast_nonneg _).trans ?_
    have h1 : ∀ A ∈ 𝒜, w A * ∑ A' ∈ A.powerset, r A A' *
        (#(A'.filter fun z : S => (z : Mink d) ∈ farS d (y - Real.log 2)) : ℝ) ≤
        (w A * #(A.filter fun z : S => (z : Mink d) ∈ farS d y) + w A * (Real.exp y / y ^ 2)) / 2 := by
      intro A hA
      obtain ⟨a1, a2, a3, a4, a5⟩ := wA A hA
      have h2 := (r1 A a1).2.2.2.1 {z : S | (z : Mink d) ∈ farS d (y - Real.log 2)}
        fun z z' hzz' hz => farS_upper _ hzz' hz
      have h3 := card_enter (A := A) (F := farS d y) (F' := farS d (y - Real.log 2)) hTf
        fun z hz h1 h2 => enter hT hc hN a4 hT1 hT2 hz h1 h2
      refine (mul_le_mul_of_nonneg_left (h2.trans (div_le_div_of_nonneg_right
        (h3.trans (add_le_add_right hTc _)) two_pos.le)) (w0 A)).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, exp_half]
    have h4 : (∑ A ∈ 𝒜, w A) * (Real.exp y / y ^ 2) ≤ Real.exp y / y ^ 2 :=
      mul_le_of_le_one_left (by positivity) w1
    have hy0 : 0 < y := by linarith
    have hy1 : 0 < y - Real.log 2 := by linarith
    have h5 : 3 / y + 1 / y ^ 2 ≤ 3 / (y - Real.log 2) := by
      rw [div_add_div _ _ hy0.ne' (by positivity), div_le_div_iff₀ (by positivity) hy1]
      nlinarith [mul_pos hy0 hy0]
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos y).le
    have h7 : (3 / y + 1 / y ^ 2) * Real.exp y = 3 / y * Real.exp y + Real.exp y / y ^ 2 := by ring
    linarith

end UniverseBirth.Near
