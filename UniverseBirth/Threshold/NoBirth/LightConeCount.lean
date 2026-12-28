/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Escape
public import UniverseBirth.NoFirstEvent.Sparse
public import UniverseBirth.Threshold.Outline
public import UniverseBirth.Threshold.RegularBasics

/-!
# Theorem B (1), nonexistence: counting in a light cone

An invariant measure would give a first birth in a finite set `B` with probability more than `1/2`.
The low sets of `LowSet` contain few events above `B`: they are in a fixed region, of volume
`O(e^v / v^3)`. So the first birth is above `B` with a small probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

namespace RDep

/-- Borel–Cantelli, for bounds that hold from some rank on. -/
lemma ae_eventually_not {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {S : ℕ → Set Ω} {b : ℕ → ℝ}
    (hb : Summable b) (h : ∀ᶠ n in atTop, Pr (S n) ≤ ENNReal.ofReal (b n)) :
    ∀ᵐ ω ∂Pr, ∀ᶠ n in atTop, ω ∉ S n := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 h
  have h1 : ∀ n, Pr {ω | n₀ ≤ n ∧ ω ∈ S n} ≤ ENNReal.ofReal (b n) := fun n => by
    by_cases hn : n₀ ≤ n
    · exact (measure_mono (show {ω | n₀ ≤ n ∧ ω ∈ S n} ⊆ S n from fun ω hω => hω.2)).trans (h₀ n hn)
    · have : {ω | n₀ ≤ n ∧ ω ∈ S n} = ∅ := eq_empty_of_forall_notMem fun ω hω => hn hω.1
      rw [this, measure_empty]; exact zero_le
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hb.tsum_ofReal_ne_top
    (tsum_le_tsum h1))] with ω hω
  filter_upwards [hω, eventually_ge_atTop n₀] with n h2 h3 h4
  exact h2 ⟨h3, h4⟩

/-- No invariant measure, if for every finite set `B` there is a size for which the first element is
in `B` with probability at most `1/4`. -/
lemma no_measure {P : Type*} [PartialOrder P] [Countable P] [MeasurableSpace P]
    [DiscreteMeasurableSpace P] (h : ∀ B : Set P, B.Finite → ∃ K : ℕ, 0 < K ∧ ∀ D : Finset P,
      IsLowerSet (D : Set P) → D.card = K → massIn D B ≤ 1 / 4) :
    ¬ ∃ m : Measure (ℕ → P), IsOrderInvariant m := by
  rintro ⟨m, hm⟩
  have := hm.isProbabilityMeasure
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat P
  have hCm : Monotone fun j : ℕ => {ω : ℕ → P | ω 0 ∈ {x | g x ≤ j}} := by
    intro i j hij ω hω
    exact le_trans (show g (ω 0) ≤ i from hω) hij
  have h1 := tendsto_measure_iUnion_atTop (μ := m) hCm
  have h2 : ⋃ j : ℕ, {ω : ℕ → P | ω 0 ∈ {x | g x ≤ j}} = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.2 ⟨g (ω 0), le_refl (g (ω 0))⟩
  rw [h2, measure_univ] at h1
  obtain ⟨j, hj⟩ := (h1.eventually (lt_mem_nhds
    (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top : (1 / 2 : ℝ≥0∞) < 1))).exists
  obtain ⟨K, hK, h3⟩ := h {x | g x ≤ j} ((finite_Iic j).preimage hg.injOn)
  obtain ⟨D, hD1, hD2, hD3⟩ := exists_downset hm hj hK
  have h4 := h3 D hD2 hD1
  have h5 : (1 / 2 : ℝ) ≤ massIn D {x | g x ≤ j} := by
    refine hD3.trans_eq ?_
    unfold massIn
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  linarith

variable {d : ℕ} (U : Reg d)

/-- The level under which low sets are, at the scale `v`. -/
noncomputable def low (d : ℕ) (v : ℝ) : ℝ := v - (d + 3) * Real.log v

/-- The region that contains the elements of a low set above a finite set. -/
def region (n : ℕ) : Set (Mink d) :=
  {z | z.t ≤ U.time (low d n) ∧ z.x ∈ Metric.closedBall 0 (2 / U.g₀ * n)}

lemma measurableSet_region (n : ℕ) : MeasurableSet (region U n) :=
  (Mink.continuous_t.measurable measurableSet_Iic).inter
    (Mink.continuous_x.measurable measurableSet_closedBall)

lemma eventually_low (a : ℝ) : ∀ᶠ v : ℝ in atTop, a ≤ low d v := by
  have h1 := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / (2 * (d + 3)) by positivity)
  filter_upwards [h1, eventually_ge_atTop (2 * a), eventually_ge_atTop 1] with v h1 h2 h3
  rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h1
  rw [low]; linarith

lemma exp_low {v : ℝ} (hv : 0 < v) : Real.exp (low d v) = Real.exp v / v ^ (d + 3) := by
  have : ((d : ℝ) + 3) * Real.log v = Real.log (v ^ (d + 3)) := by rw [Real.log_pow]; push_cast; ring
  rw [low, this, Real.exp_sub, Real.exp_log (by positivity)]

/-- Its volume is `O(e^n / n^3)`. -/
lemma measure_region : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    U.μ (region U n) ≤ ENNReal.ofReal (C * Real.exp n / (n : ℝ) ^ 3) := by
  set b := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hg := U.g₀_pos
  refine ⟨(2 / U.g₀) ^ d * b, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_low (d := d) (U.v U.η₁)),
    eventually_ge_atTop 1] with n h1 h2
  have hn : (0 : ℝ) < n := by exact_mod_cast h2
  have h3 := U.vol _ (U.le_time_iff.2 h1) _ (measurableSet_closedBall (x := 0) (ε := 2 / U.g₀ * n))
  rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin, U.v_time,
    exp_low hn, ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d)))).ne,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h3
  refine h3.trans_le (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  change _ * (_ * b) = _
  rw [mul_pow, pow_add]
  field_simp

/-- Few events in the region, almost surely. -/
lemma ae_few {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop,
      ((X ω ∩ region U n).encard : ℝ≥0∞) < ENNReal.ofReal (Real.exp n / 64) := by
  obtain ⟨C, hC, h1⟩ := measure_region U
  have hs : Summable fun n : ℕ => 64 * C * ((n : ℝ) ^ 3)⁻¹ :=
    (Real.summable_nat_pow_inv.2 (by norm_num)).mul_left _
  have key : ∀ᶠ n : ℕ in atTop, Pr {ω | ENNReal.ofReal (Real.exp n / 64)
      ≤ ((X ω ∩ region U n).encard : ℝ≥0∞)} ≤ ENNReal.ofReal (64 * C * ((n : ℝ) ^ 3)⁻¹) := by
    filter_upwards [h1, eventually_ge_atTop 1] with n h2 h3
    have hn : (0 : ℝ) < n := by exact_mod_cast h3
    have h4 := meas_ge_le_lintegral_div (μ := Pr)
      (measurable_encard hX (measurableSet_region U n)).aemeasurable
      (ε := ENNReal.ofReal (Real.exp n / 64))
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) ENNReal.ofReal_ne_top
    rw [lintegral_encard hX (measurableSet_region U n) (h2.trans_lt ENNReal.ofReal_lt_top)] at h4
    refine h4.trans ((ENNReal.div_le_div_right h2 _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  filter_upwards [ae_eventually_not hs key] with ω hω
  filter_upwards [hω] with n hn using not_le.1 hn

/-- **The light cone.** The low events in a light cone are in the region. -/
lemma mem_region (c : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ z : Mink d, ‖z.x‖ ≤ z.t + c →
    ((n : ℝ) ^ 4 < ‖z.x‖ → U.v z.t ≤ ‖z.x‖ ^ (1 / 3 : ℝ)) →
    (‖z.x‖ ≤ (n : ℝ) ^ 4 → U.v z.t ≤ low d n) → z ∈ region U n := by
  have hg := U.g₀_pos
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).eventually
    (gt_mem_nhds (show 0 < U.g₀ / 2 by positivity))
  obtain ⟨r₀, h₀⟩ := eventually_atTop.1 h1
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈r₀⌉₊, eventually_ge_atTop ⌈c⌉₊,
    eventually_ge_atTop ⌈c * U.g₀⌉₊, eventually_ge_atTop ⌈c * U.g₀ - U.v 0⌉₊,
    eventually_ge_atTop ⌈2 * (c * U.g₀ - U.v 0) / U.g₀⌉₊] with n n1 n2 n3 n4 n5 n6 z hz hfar hlow
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n2 := Nat.ceil_le.1 n2
  have n3 := Nat.ceil_le.1 n3
  have n4 := Nat.ceil_le.1 n4
  have n5 := Nat.ceil_le.1 n5
  have n6 := Nat.ceil_le.1 n6
  have hn4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ n1 (by norm_num)
  have hx := norm_nonneg z.x
  by_cases hc : (n : ℝ) ^ 4 < ‖z.x‖
  · exfalso
    have h2 := h₀ ‖z.x‖ (by linarith)
    have hx0 : 0 < ‖z.x‖ := by linarith
    have h2 : ‖z.x‖ ^ (1 / 3 : ℝ) ≤ U.g₀ / 2 * ‖z.x‖ := by
      have h6 : ‖z.x‖ ^ (1 / 3 : ℝ) = ‖z.x‖ ^ (-(2 / 3) : ℝ) * ‖z.x‖ := by
        rw [← Real.rpow_add_one hx0.ne']; norm_num
      rw [h6]; exact mul_le_mul_of_nonneg_right h2.le hx
    have h3 := U.v_sub_ge (show 0 ≤ z.t by linarith)
    have h4 := hfar hc
    have h5 := mul_le_mul_of_nonneg_left hz hg.le
    rw [div_le_iff₀ hg] at n6
    nlinarith
  · have h2 := hlow (not_lt.1 hc)
    refine ⟨U.le_time_iff.2 h2, mem_closedBall_zero_iff.2 (hz.trans ?_)⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    rcases le_total z.t 0 with h0 | h0
    · nlinarith
    · have h3 := U.v_sub_ge h0
      have h4 : low d n ≤ n := by
        have := mul_nonneg (show (0 : ℝ) ≤ d + 3 by positivity) (Real.log_nonneg n1)
        rw [low]; linarith
      nlinarith

/-- The events are almost surely countable. -/
lemma ae_countable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, (X ω).Countable := by
  let R : ℕ → Set (Mink d) := fun n => {z | z.t ≤ max U.η₁ n ∧ z.x ∈ Metric.closedBall 0 (n : ℝ)}
  have hR : ∀ n, MeasurableSet (R n) := fun n => (Mink.continuous_t.measurable measurableSet_Iic).inter
    (Mink.continuous_x.measurable measurableSet_closedBall)
  have hf : ∀ n, U.μ (R n) < ∞ := fun n => by
    refine (U.vol _ (le_max_left _ _) _ measurableSet_closedBall).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  filter_upwards [ae_all_iff.2 fun n => hX.ae_finite (hR n) (hf n)] with ω hω
  refine (countable_iUnion fun n => (hω n).countable).mono fun z hz => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (max z.t ‖z.x‖)
  exact mem_iUnion.2 ⟨n, hz, ((le_max_left _ _).trans hn).trans (le_max_right _ _),
    mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hn)⟩

/-- **Counting in a light cone.** -/
theorem noBirthOfLow (d : ℕ) : NoBirthOfLow.{u} d := by
  classical
  intro hL hd U hU Ω _ Pr _ X hX
  filter_upwards [hL hd U hU Ω Pr X hX, ae_few U hX, ae_countable U hX] with ω h1 h2 h3
  have : Countable (X ω) := h3.to_subtype
  refine no_measure fun B hB => ?_
  obtain ⟨v₀, -, h1⟩ := h1
  obtain ⟨c, hc⟩ := (hB.image fun b : X ω => ‖(b : Mink d).x‖ - (b : Mink d).t).bddAbove
  obtain ⟨n, ⟨hn1, hn2⟩, hn3, hn4⟩ := ((h2.and (mem_region U c)).and
    ((eventually_ge_atTop ⌈v₀⌉₊).and (eventually_ge_atTop 12))).exists
  obtain ⟨K, hK, h4⟩ := h1 n (Nat.ceil_le.1 hn3)
  refine ⟨K, hK, fun D hD hDK => ?_⟩
  obtain ⟨A, -, hA, hA1, hA2, hA3, hA4⟩ := h4 D hD hDK B
  have hn : (12 : ℝ) ≤ n := by exact_mod_cast hn4
  -- the elements above `B`
  let G : Set (X ω) := {z | ∃ b ∈ B, b ≤ z}
  have hG : IsLowerSet ((A.filter (· ∉ G) : Finset (X ω)) : Set (X ω)) := by
    intro x y hyx hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hA hyx hx1, ?_⟩)
    rintro ⟨b, hb, hby⟩
    exact hx2 ⟨b, hb, hby.trans hyx⟩
  have h5 := (massIn_mono A (show B ⊆ G from fun b hb => ⟨b, hb, le_rfl⟩)).trans (massIn_upper hA G hG)
  have h6 : ((A.filter (· ∈ G)).card : ℝ) ≤ Real.exp n / 64 := by
    have h7 : Subtype.val '' ((A.filter (· ∈ G) : Finset (X ω)) : Set (X ω)) ⊆ X ω ∩ region U n := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hz1, b, hb, hbz⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
      refine ⟨z.2, hn2 z ?_ (hA3 z hz1) (hA4 z hz1)⟩
      have h8 := hc ⟨b, hb, rfl⟩
      have h9 : ‖(z : Mink d).x - (b : Mink d).x‖ ≤ (z : Mink d).t - (b : Mink d).t := hbz
      have h10 := norm_sub_norm_le (z : Mink d).x (b : Mink d).x
      simp only at h8
      linarith
    have h8 := encard_le_encard h7
    rw [Subtype.val_injective.injOn.encard_image, encard_coe_eq_coe_finsetCard] at h8
    have h9 : ((A.filter (· ∈ G)).card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp n / 64) :=
      le_trans (by exact_mod_cast h8) hn1.le
    rw [← ENNReal.ofReal_natCast] at h9
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h9
  have he := Real.exp_pos (n : ℝ)
  have h7 : ((A.filter (· ∈ G)).card : ℝ) / A.card ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h8 : Real.exp (-((n : ℝ) / 4)) ≤ 1 / 8 := by
    have h9 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
    have h10 : Real.exp 1 ^ 3 ≤ Real.exp ((n : ℝ) / 4) := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  linarith

end RDep

end UniverseBirth
