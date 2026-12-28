/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.CountingByPlace
public import UniverseBirth.NoFirstEvent.LowCeilingGeometry
public import UniverseBirth.Threshold.Outline

/-!
# Common lemmas for Theorem B (1)

Growth of `v`, times and levels, the function `ℓ` at a level, and the first birth in an up-set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal NNReal

namespace UniverseBirth

/-- **First birth in an up-set.** If `D \ F` is a down-set, the first element of `D` is in `F` with
probability at most `|F| / |D|`. -/
theorem massIn_upper {P : Type*} [PartialOrder P] {D : Finset P} (hD : IsLowerSet (D : Set P))
    (B : Set P) [DecidablePred (· ∈ B)] (hB : IsLowerSet ((D.filter (· ∉ B) : Finset P) : Set P)) :
    massIn D B ≤ ((D.filter (· ∈ B)).card : ℝ) / D.card := by
  have hm : massIn D B = ∑ x ∈ D with x ∈ B, firstProb D x := by
    unfold massIn; exact Finset.sum_congr (by congr) fun _ _ => rfl
  rw [hm]
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
  have hc : (0 : ℝ) < D.card := by exact_mod_cast hne.card_pos
  have hs := sum_firstProb hne
  rw [← Finset.sum_filter_add_sum_filter_not D (· ∈ B)] at hs
  have hn : ((D.filter (· ∈ B)).card : ℝ) + (D.filter (· ∉ B)).card = D.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := D) (· ∈ B)
  have key : ((D.filter (· ∉ B)).card : ℝ) / D.card ≤ ∑ x ∈ D with x ∉ B, firstProb D x := by
    rcases (D.filter (· ∉ B)).eq_empty_or_nonempty with h | h
    · simp [h]
    · exact (contraction (Finset.filter_subset _ D) h hB hD).2
  have : ((D.filter (· ∈ B)).card : ℝ) / D.card = 1 - ((D.filter (· ∉ B)).card : ℝ) / D.card := by
    field_simp; linarith
  rw [this]; linarith

namespace Reg

variable {d : ℕ} (U : Reg d)

lemma g_pos (η : ℝ) : 0 < U.g η := U.g₀_pos.trans_le (U.g_ge η)

lemma v_sub_ge {a b : ℝ} (h : a ≤ b) : U.g₀ * (b - a) ≤ U.v b - U.v a :=
  mul_sub_le_image_sub_of_le_deriv (fun x => (U.deriv_v x).differentiableAt)
    (fun x => by rw [(U.deriv_v x).deriv]; exact U.g_ge x) h

lemma v_strictMono : StrictMono U.v := fun a b h => by
  have h1 := U.v_sub_ge h.le
  have h2 := mul_pos U.g₀_pos (sub_pos.2 h)
  linarith

lemma v_continuous : Continuous U.v :=
  continuous_iff_continuousAt.2 fun x => (U.deriv_v x).continuousAt

lemma v_surjective : Function.Surjective U.v := by
  have h0 := U.g₀_pos
  refine U.v_continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (U.v 0) (tendsto_id.const_mul_atTop h0))
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := U.v_sub_ge hx; simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_left _ (U.v 0) (tendsto_id.const_mul_atBot h0))
    filter_upwards [eventually_le_atBot 0] with x hx
    have := U.v_sub_ge hx; simp only [id]; linarith

@[simp] lemma v_time (s : ℝ) : U.v (U.time s) = s := Function.invFun_eq (U.v_surjective s)

@[simp] lemma time_v (η : ℝ) : U.time (U.v η) = η := U.v_strictMono.injective (U.v_time _)

lemma time_strictMono : StrictMono U.time := fun a b h =>
  U.v_strictMono.lt_iff_lt.1 (by rwa [U.v_time, U.v_time])

lemma le_time_iff {η s : ℝ} : η ≤ U.time s ↔ U.v η ≤ s := by
  rw [← U.v_strictMono.le_iff_le, U.v_time]

lemma time_le_iff {η s : ℝ} : U.time s ≤ η ↔ s ≤ U.v η := by
  rw [← U.v_strictMono.le_iff_le, U.v_time]

lemma len_pos (s : ℝ) : 0 < U.len s := one_div_pos.2 (U.g_pos _)

lemma len_le (s : ℝ) : U.len s ≤ 1 / U.g₀ := one_div_le_one_div_of_le U.g₀_pos (U.g_ge _)

/-- Regularity, for the levels. -/
lemma len_regular {s s' : ℝ} (hs : U.v U.η₁ ≤ s) (h : s ≤ s') :
    |Real.log (U.len s') - Real.log (U.len s)| ≤ U.C₀ * (Real.log s' - Real.log s) := by
  have h1 := U.regular (U.time s) (U.time s') (U.le_time_iff.2 hs) (U.time_strictMono.monotone h)
  rw [U.v_time, U.v_time] at h1
  rw [len, len, one_div, one_div, Real.log_inv, Real.log_inv, neg_sub_neg, abs_sub_comm]
  exact h1

/-- `g` is measurable. -/
lemma measurable_g : Measurable U.g := by
  have : U.g = deriv U.v := funext fun η => (U.deriv_v η).deriv.symm
  rw [this]; exact measurable_deriv _

lemma intervalIntegrable_len (a b : ℝ) : IntervalIntegrable (fun η => 1 / U.g η) volume a b := by
  refine (intervalIntegrable_const (c := 1 / U.g₀)).mono_fun
    (measurable_const.div U.measurable_g).aestronglyMeasurable (Eventually.of_forall fun η => ?_)
  change ‖1 / U.g η‖ ≤ ‖1 / U.g₀‖
  rw [Real.norm_of_nonneg (one_div_pos.2 (U.g_pos η)).le, Real.norm_of_nonneg (one_div_pos.2 U.g₀_pos).le]
  exact one_div_le_one_div_of_le U.g₀_pos (U.g_ge η)

lemma clock_add (r s t : ℝ) : U.clock r s + U.clock s t = U.clock r t :=
  intervalIntegral.integral_add_adjacent_intervals (U.intervalIntegrable_len _ _)
    (U.intervalIntegrable_len _ _)

lemma clock_nonneg {s t : ℝ} (h : s ≤ t) : 0 ≤ U.clock s t :=
  intervalIntegral.integral_nonneg (U.time_strictMono.monotone h) fun η _ =>
    (one_div_pos.2 (U.g_pos η)).le

end Reg

end UniverseBirth
