/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.Gaussian

/-!
# Relative derivatives of the sums of Gaussian functions, with a floor

The terms with `‖x - z‖² / T ≤ 16 K log s` have the right derivatives. The others are at most a power
`s ^ (-2 K)` of the total mass, so they are below the floor `κ ≥ s ^ (-K)`.
-/

@[expose] public section

open Finset

namespace UniverseBirth.Mix

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- One term. -/
lemma term_floor {K s t T : ℝ} (hK : 0 < K) (hs : 2 ≤ s) (ht : 0 < t) (hT : t ≤ T) (x : 𝔼) {i : ℕ}
    (hi : i ≤ 4) :
    √((1 + ‖x‖ ^ 2 / T) / T) ^ i * gauss T x ≤ √(Real.log s / t) ^ i *
      ((2 + 16 * K) ^ 2 * gauss T x + 4096 * (t ^ (-(d : ℝ) / 2) * s ^ (-(2 * K)))) := by
  have hT0 : 0 < T := ht.trans_le hT
  set r := ‖x‖ ^ 2 / T
  have hr : 0 ≤ r := by positivity
  have hL : 1 ≤ 2 * Real.log s := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_log (by norm_num) hs
    linarith
  set l := √(Real.log s / t)
  have hG := (gauss_pos hT0 x).le
  have hs0 : 0 < s := by linarith
  have ht' := Real.rpow_pos_of_pos ht (-(d : ℝ) / 2)
  have hs' := Real.rpow_pos_of_pos hs0 (-(2 * K))
  have hpow : ∀ a : ℝ, 1 ≤ a → √((1 + r) / T) ≤ √a * l →
      √((1 + r) / T) ^ i ≤ a ^ 2 * l ^ i := fun a ha h => by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h i).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc √a ^ i ≤ √a ^ 4 := pow_le_pow_right₀ (Real.one_le_sqrt.2 ha) hi
      _ = (√a ^ 2) ^ 2 := by ring
      _ = a ^ 2 := by rw [Real.sq_sqrt (by linarith)]
  by_cases h : r ≤ 16 * K * Real.log s
  · have h1 := hpow (2 + 16 * K) (by linarith) (by
      rw [← Real.sqrt_mul (by positivity), ← mul_div_assoc]
      exact Real.sqrt_le_sqrt (div_le_div₀ (mul_nonneg (by positivity) (by linarith))
        (by linarith) ht hT))
    calc _ ≤ (2 + 16 * K) ^ 2 * l ^ i * gauss T x := mul_le_mul_of_nonneg_right h1 hG
      _ = l ^ i * ((2 + 16 * K) ^ 2 * gauss T x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · push Not at h
    have h1 := width_le hT0 hr (l := √2 * l) (by
      rw [← Real.sqrt_mul (by positivity), ← mul_div_assoc]
      exact Real.sqrt_le_sqrt (div_le_div₀ (by linarith) hL ht hT)) hi
    have h2 : (√2 * l) ^ i ≤ 4 * l ^ i := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc √2 ^ i ≤ √2 ^ 4 := pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) hi
        _ = (√2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h3 : (1 + r) ^ 2 * gauss T x ≤ 1024 * (t ^ (-(d : ℝ) / 2) * s ^ (-(2 * K))) := by
      have e1 : ‖x‖ ^ 2 / (4 * T) = r / 4 := by simp only [r]; field_simp
      have e2 : T ^ (-(d : ℝ) / 2) ≤ t ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos ht hT (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 (Nat.cast_nonneg d)) zero_le_two)
      have e3 : (1 + r) ^ 2 * Real.exp (-(r / 4)) ≤ 1024 * s ^ (-(2 * K)) := by
        calc _ ≤ 1024 * Real.exp (r / 16) * Real.exp (-(r / 4)) :=
              mul_le_mul_of_nonneg_right (sq_le_exp hr) (Real.exp_pos _).le
          _ = 1024 * Real.exp (r / 16 + -(r / 4)) := by rw [mul_assoc, ← Real.exp_add]
          _ ≤ 1024 * Real.exp (Real.log s * -(2 * K)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
          _ = _ := by rw [Real.rpow_def_of_pos hs0]
      calc _ = T ^ (-(d : ℝ) / 2) * ((1 + r) ^ 2 * Real.exp (-(r / 4))) := by
            unfold gauss; rw [e1]; ring
        _ ≤ t ^ (-(d : ℝ) / 2) * (1024 * s ^ (-(2 * K))) := mul_le_mul e2 e3 (by positivity) ht'.le
        _ = _ := by ring
    calc _ ≤ (1 + r) ^ 2 * (√2 * l) ^ i * gauss T x := mul_le_mul_of_nonneg_right h1 hG
      _ = (√2 * l) ^ i * ((1 + r) ^ 2 * gauss T x) := by ring
      _ ≤ (4 * l ^ i) * (1024 * (t ^ (-(d : ℝ) / 2) * s ^ (-(2 * K)))) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = l ^ i * (4096 * (t ^ (-(d : ℝ) / 2) * s ^ (-(2 * K)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- One center. -/
lemma mix_floor {K s t₀ t : ℝ} (hK : 0 < K) (hs : 2 ≤ s) (h0 : 0 < t₀) (ht : 0 < t) (N : ℕ) (x : 𝔼)
    {i : ℕ} (hi : i ≤ 4) :
    ‖iteratedFDeriv ℝ i (mix t₀ N t) x‖ ≤ 24 * √(Real.log s / t) ^ i *
      ((2 + 16 * K) ^ 2 * mix t₀ N t x + 8192 * (t ^ (-(d : ℝ) / 2) * s ^ (-(2 * K)))) := by
  set P := t ^ (-(d : ℝ) / 2) * s ^ (-(2 * K))
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by linarith) _)
  set l := √(Real.log s / t)
  refine (norm_iteratedFDeriv_mix h0 (by linarith) N x hi).trans ?_
  have hgeo : ∑ m ∈ range N, (1 / 4 : ℝ) ^ m ≤ 2 := by
    refine (sum_le_sum fun m _ => pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) m).trans ?_
    exact sum_geometric_two_le N
  calc _ ≤ ∑ m ∈ range N, 24 * l ^ i * ((2 + 16 * K) ^ 2 * ((1 / 4) ^ m * gauss (t + 4 ^ m * t₀) x)
          + 4096 * P * (1 / 4) ^ m) := by
        refine sum_le_sum fun m _ => ?_
        have h := term_floor hK hs ht (le_add_of_nonneg_right (by positivity : 0 ≤ 4 ^ m * t₀)) x hi
        have h := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 24 * (1 / 4) ^ m by positivity)
        refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_)) <;> ring
    _ = 24 * l ^ i * ((2 + 16 * K) ^ 2 * mix t₀ N t x + 4096 * P * ∑ m ∈ range N, (1 / 4 : ℝ) ^ m) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    _ ≤ 24 * l ^ i * ((2 + 16 * K) ^ 2 * mix t₀ N t x + 4096 * P * 2) := by gcongr
    _ = _ := by ring

end UniverseBirth.Mix
