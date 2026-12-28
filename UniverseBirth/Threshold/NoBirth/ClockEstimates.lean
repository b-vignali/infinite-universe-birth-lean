/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.BarrierDescent

/-!
# Theorem B (1), nonexistence: clocks and sums of Gaussian functions
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth.LowB

variable {d : ℕ} (U : Reg d)

lemma len_v (η : ℝ) : U.len (U.v η) = 1 / U.g η := by rw [Reg.len, U.time_v]

lemma mem_levels {s s' η : ℝ} (h : η ∈ Icc (U.time s) (U.time s')) : U.v η ∈ Icc s s' :=
  ⟨U.time_le_iff.1 h.1, U.le_time_iff.1 h.2⟩

lemma clock_le {s s' b : ℝ} (h : s ≤ s') (hb0 : 0 < b) (hb : ∀ r ∈ Icc s s', U.len r ≤ b) :
    U.clock s s' ≤ b ^ 2 * (s' - s) := by
  have ht := U.time_strictMono.monotone h
  have h1 : ∀ η ∈ Icc (U.time s) (U.time s'), 1 / U.g η ≤ b := fun η hη => by
    rw [← len_v]; exact hb _ (mem_levels U hη)
  have h2 : b⁻¹ * (U.time s' - U.time s) ≤ s' - s := by
    have := (convex_Icc (U.time s) (U.time s')).mul_sub_le_image_sub_of_le_deriv
      U.v_continuous.continuousOn (fun x _ => (U.deriv_v x).differentiableAt.differentiableWithinAt)
      (C := b⁻¹) (fun x hx => by
        rw [(U.deriv_v x).deriv]
        have := h1 x (interior_subset hx)
        rw [← one_div, one_div_le hb0 (U.g_pos x)]; exact this)
      _ (left_mem_Icc.2 ht) _ (right_mem_Icc.2 ht) ht
    rwa [U.v_time, U.v_time] at this
  have h3 : U.clock s s' ≤ b * (U.time s' - U.time s) := by
    have := intervalIntegral.integral_mono_on ht (U.intervalIntegrable_len _ _) intervalIntegrable_const h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [Reg.clock]; linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
  have e : b ^ 2 * (b⁻¹ * (U.time s' - U.time s)) = b * (U.time s' - U.time s) := by field_simp
  linarith

lemma clock_mono {s t t' : ℝ} (h : t ≤ t') : U.clock s t ≤ U.clock s t' := by
  rw [← U.clock_add s t t']; linarith [U.clock_nonneg h]

/-- If the birth blur is infinite, the clock is unbounded. -/
lemma tendsto_clock (h : U.tail U.η₁ = ∞) (s : ℝ) : Tendsto (fun t => U.clock s t) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun _ _ h => clock_mono U h) fun b => ?_
  by_contra hcon
  push Not at hcon
  have hm : Measurable fun η => ENNReal.ofReal (1 / U.g η) := (measurable_const.div U.measurable_g).ennreal_ofReal
  have h1 : ∫⁻ η in Ici (U.time s), ENNReal.ofReal (1 / U.g η) ≤ ENNReal.ofReal b := by
    have hU : Ici (U.time s) = ⋃ n : ℕ, Icc (U.time s) (U.time s + n) := by
      ext η; simp only [mem_Ici, mem_iUnion, mem_Icc]
      refine ⟨fun h => ?_, fun ⟨n, h⟩ => h.1⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (η - U.time s)
      exact ⟨n, h, by linarith⟩
    rw [hU, setLIntegral_iUnion_of_directed]
    · refine iSup_le fun n => ?_
      have hn : U.time s ≤ U.time s + n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hn]
        have := hcon (U.v (U.time s + n))
        rw [Reg.clock, U.time_v] at this; exact this.le
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hn).1 (U.intervalIntegrable_len _ _)
      · exact Eventually.of_forall fun η => (one_div_pos.2 (U.g_pos η)).le
    · exact Monotone.directed_le fun m n hmn => Icc_subset_Icc_right (by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith)
  have h2 : ∫⁻ η in Icc U.η₁ (U.time s), ENNReal.ofReal (1 / U.g η) ≤
      ENNReal.ofReal (1 / U.g₀) * volume (Icc U.η₁ (U.time s)) := by
    refine (setLIntegral_mono measurable_const fun η _ => ?_).trans (le_of_eq (setLIntegral_const _ _))
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le U.g₀_pos (U.g_ge η))
  have h3 : U.tail U.η₁ < ∞ := by
    have hsub : Ici U.η₁ ⊆ Icc U.η₁ (U.time s) ∪ Ici (U.time s) := fun η hη => by
      rcases le_total η (U.time s) with h | h
      · exact Or.inl ⟨hη, h⟩
      · exact Or.inr h
    refine ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans_lt ?_
    refine ENNReal.add_lt_top.2 ⟨h2.trans_lt ?_, h1.trans_lt ENNReal.ofReal_lt_top⟩
    rw [Real.volume_Icc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact h3.ne h

/-! ### Sums of Gaussian functions -/

lemma gauss_nonneg {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gauss t x :=
  mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le

lemma mix_nonneg {t₀ t : ℝ} (h₀ : 0 < t₀) (ht : 0 ≤ t) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mix t₀ N t x :=
  Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (gauss_nonneg (by positivity) x)

lemma gauss_le_mix {t₀ t : ℝ} (h₀ : 0 < t₀) (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin d)) :
    gauss (t + t₀) x ≤ mix t₀ N t x := by
  have := Finset.single_le_sum (f := fun m => (1 / 4 : ℝ) ^ m * gauss (t + 4 ^ m * t₀) x)
    (fun m _ => mul_nonneg (by positivity) (gauss_nonneg (by positivity) x)) (Finset.mem_range.2 hN)
  simpa [mix] using this

end UniverseBirth.LowB
