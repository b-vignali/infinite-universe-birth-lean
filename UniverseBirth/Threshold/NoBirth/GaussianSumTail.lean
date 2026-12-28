/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.BarrierOutline
public import UniverseBirth.Threshold.NoBirth.GaussianSumFloor

/-!
# Derivatives with a floor, for one sum of Gaussian functions
-/

@[expose] public section

namespace UniverseBirth.JMix

open Mix

/-- **Derivatives with a floor, one center.** -/
theorem mixTail (d : ℕ) : MixTail d := by
  intro K hK
  refine ⟨24 * ((2 + 16 * K) ^ 2 + 8192), fun s t₀ t N hs h0 ht x i hi _ => ?_⟩
  have hs1 : 1 ≤ s := by linarith
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hm := mix_nonneg h0 (by linarith : 0 < t + t₀) N x
  have hP := Real.rpow_nonneg ht.le (-(d : ℝ) / 2)
  have hQ : 0 ≤ s ^ (-K) * t ^ (-(d : ℝ) / 2) := mul_nonneg (Real.rpow_nonneg (by linarith) _) hP
  have h2 : t ^ (-(d : ℝ) / 2) * s ^ (-(2 * K)) ≤ s ^ (-K) * t ^ (-(d : ℝ) / 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)) hP
  rw [rpow_half (a := Real.log s / t) (div_nonneg hlog ht.le)]
  refine (mix_floor hK hs h0 ht N x hi).trans ?_
  calc _ ≤ 24 * √(Real.log s / t) ^ i * (((2 + 16 * K) ^ 2 + 8192) *
        (mix t₀ N t x + s ^ (-K) * t ^ (-(d : ℝ) / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ (2 + 16 * K) ^ 2 * (s ^ (-K) * t ^ (-(d : ℝ) / 2)) := by positivity
        nlinarith
    _ = _ := by ring

end UniverseBirth.JMix
