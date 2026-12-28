/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Outline

/-!
# One Gaussian function

The relative derivatives of `gauss T` at `x`, up to order 4, are at most powers of
`√((1 + ‖x‖² / T) / T)`, and `gauss T x` is much smaller than `gauss T' x` if `T' ≥ 4 T` and `‖x‖² / T` is large.
-/

@[expose] public section

open Finset

namespace UniverseBirth.Mix

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma gauss_pos {T : ℝ} (hT : 0 < T) (x : 𝔼) : 0 < gauss T x :=
  mul_pos (Real.rpow_pos_of_pos hT _) (Real.exp_pos _)

lemma contDiff_gauss (T : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (gauss T : 𝔼 → ℝ) := by
  unfold gauss
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).div_const _).neg)

/-- The inner product, as a linear map to linear maps. -/
noncomputable def ip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := 𝔼)).toContinuousLinearMap

lemma ip_apply (x y : 𝔼) : ip x y = inner ℝ x y := rfl

/-- Derivatives of the square of the norm. -/
lemma norm_iteratedFDeriv_sq (x : 𝔼) :
    ‖iteratedFDeriv ℝ 1 (fun y : 𝔼 => ‖y‖ ^ 2) x‖ ≤ 2 * ‖x‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun y : 𝔼 => ‖y‖ ^ 2) x‖ ≤ 2 ∧
    ∀ j, 3 ≤ j → ‖iteratedFDeriv ℝ j (fun y : 𝔼 => ‖y‖ ^ 2) x‖ = 0 := by
  let L : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := (2 : ℝ) • ip
  have h0 : fderiv ℝ (fun y : 𝔼 => ‖y‖ ^ 2) = L := by
    funext y
    rw [fderiv_norm_sq_apply]
    ext z
    simp [L, ip_apply, two_smul]
  have h1 : fderiv ℝ (L : 𝔼 → 𝔼 →L[ℝ] ℝ) = fun _ => L := funext fun _ => L.fderiv
  have hL : ∀ y, ‖L y‖ ≤ 2 * ‖y‖ := fun y => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have : L y z = 2 * inner ℝ y z := by simp [L, ip_apply]
    rw [this, norm_mul, Real.norm_of_nonneg zero_le_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [← norm_iteratedFDeriv_fderiv, h0, norm_iteratedFDeriv_zero]; exact hL x
  · rw [← norm_iteratedFDeriv_fderiv, h0, ← norm_iteratedFDeriv_fderiv, h1, norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_two hL
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [show k + 3 = k + 1 + 1 + 1 by ring, ← norm_iteratedFDeriv_fderiv, h0,
      ← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_succ_const]
    exact norm_zero

/-- **The derivatives of a Gaussian function**, up to order 4. -/
lemma norm_iteratedFDeriv_gauss {T : ℝ} (hT : 0 < T) (x : 𝔼) {i : ℕ} (hi : i ≤ 4) :
    ‖iteratedFDeriv ℝ i (gauss T) x‖ ≤ 24 * √((1 + ‖x‖ ^ 2 / T) / T) ^ i * gauss T x := by
  set q := √((1 + ‖x‖ ^ 2 / T) / T)
  have hq2 : q ^ 2 = (1 + ‖x‖ ^ 2 / T) / T := Real.sq_sqrt (by positivity)
  let f : 𝔼 → ℝ := fun y => (-(1 / (4 * T))) • ‖y‖ ^ 2
  have hf : ContDiff ℝ 4 f := (contDiff_norm_sq ℝ).const_smul _
  have hg : (gauss T : 𝔼 → ℝ) = T ^ (-(d : ℝ) / 2) • (Real.exp ∘ f) := by
    funext y
    simp only [gauss, f, Pi.smul_apply, Function.comp, smul_eq_mul]
    congr 2; ring
  have hnf : ∀ j, ‖iteratedFDeriv ℝ j f x‖
      = 1 / (4 * T) * ‖iteratedFDeriv ℝ j (fun y : 𝔼 => ‖y‖ ^ 2) x‖ := fun j => by
    rw [iteratedFDeriv_const_smul_apply' (contDiff_norm_sq ℝ).contDiffAt, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity)]
  obtain ⟨h1, h2, h3⟩ := norm_iteratedFDeriv_sq x
  have hD : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j f x‖ ≤ q ^ j := by
    intro j hj _
    rw [hnf]
    rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | hj
    · rw [pow_one]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (Real.le_sqrt_of_sq_le ?_)
      have : (1 / (4 * T) * (2 * ‖x‖)) ^ 2 = ‖x‖ ^ 2 / T / T / 4 := by field_simp; ring
      rw [this, add_div]
      have : 0 ≤ ‖x‖ ^ 2 / T / T := by positivity
      have : 0 < 1 / T := by positivity
      linarith
    · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [hq2, add_div]
      have : 0 ≤ ‖x‖ ^ 2 / T / T := by positivity
      have : 0 < 1 / T := by positivity
      have : 1 / (4 * T) * 2 = 1 / T / 2 := by field_simp; ring
      linarith
    · rw [h3 j hj, mul_zero]; positivity
  have key := norm_iteratedFDeriv_comp_le (n := i) (N := 4) Real.contDiff_exp hf
    (by exact_mod_cast hi) x (C := Real.exp (f x)) (D := q) (fun j _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le]) hD
  have hp := Real.rpow_pos_of_pos hT (-(d : ℝ) / 2)
  rw [hg, iteratedFDeriv_const_smul_apply ((Real.contDiff_exp.comp hf).of_le
    (by exact_mod_cast hi)).contDiffAt, norm_smul, Real.norm_of_nonneg hp.le]
  have hfac : ((i.factorial : ℕ) : ℝ) ≤ 24 := by
    exact_mod_cast (Nat.factorial_le hi)
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
  calc _ ≤ T ^ (-(d : ℝ) / 2) * (24 * Real.exp (f x) * q ^ i) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) hp.le
        gcongr
    _ = _ := by ring

/-- A polynomial against an exponential. -/
lemma sq_le_exp {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ 2 ≤ 1024 * Real.exp (r / 16) := by
  have h := Real.add_one_le_exp (r / 32)
  have e : Real.exp (r / 16) = Real.exp (r / 32) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  have : (1 + r) ^ 2 ≤ (32 * Real.exp (r / 32)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith [this, show (32 * Real.exp (r / 32)) ^ 2 = 1024 * Real.exp (r / 32) ^ 2 by ring]

/-- The width of the relative derivatives, against a general width. -/
lemma width_le {T r l : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hl : √(1 / T) ≤ l) {i : ℕ} (hi : i ≤ 4) :
    √((1 + r) / T) ^ i ≤ (1 + r) ^ 2 * l ^ i := by
  have h1 : (1 : ℝ) ≤ √(1 + r) := Real.one_le_sqrt.2 (by linarith)
  have h2 : √((1 + r) / T) = √(1 + r) * √(1 / T) := by
    rw [← Real.sqrt_mul (by linarith), mul_one_div]
  rw [h2, mul_pow]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl i) (by positivity) (by positivity)
  calc _ ≤ √(1 + r) ^ 4 := pow_le_pow_right₀ h1 hi
    _ = (√(1 + r) ^ 2) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by linarith)]

/-- A narrow Gaussian function is much smaller, far away, than a wider one. -/
lemma gauss_le {T T' ρ : ℝ} (hT : 0 < T) (h4 : 4 * T ≤ T') (hρ : T' ≤ ρ * T) (x : 𝔼) :
    (1 + ‖x‖ ^ 2 / T) ^ 2 * gauss T x
      ≤ 1024 * ρ ^ ((d : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / T / 8)) * gauss T' x := by
  set r := ‖x‖ ^ 2 / T
  have hr : 0 ≤ r := by positivity
  have hT' : 0 < T' := by linarith
  have hρ0 : 0 < ρ := by
    by_contra h; push Not at h; nlinarith
  have h1 : T ^ (-(d : ℝ) / 2) ≤ ρ ^ ((d : ℝ) / 2) * T' ^ (-(d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hT.le, Real.rpow_neg hT'.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hT' _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos hT _), mul_comm,
      ← Real.mul_rpow hρ0.le hT.le]
    exact Real.rpow_le_rpow hT'.le hρ (by positivity)
  have e1 : ‖x‖ ^ 2 / (4 * T) = r / 4 := by simp only [r]; field_simp
  have e2 : ‖x‖ ^ 2 / (4 * T') ≤ r / 16 := by
    simp only [r]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have h2 : (1 + r) ^ 2 * Real.exp (-(‖x‖ ^ 2 / (4 * T)))
      ≤ 1024 * Real.exp (-(r / 8)) * Real.exp (-(‖x‖ ^ 2 / (4 * T'))) := by
    calc _ ≤ 1024 * Real.exp (r / 16) * Real.exp (-(‖x‖ ^ 2 / (4 * T))) :=
          mul_le_mul_of_nonneg_right (sq_le_exp hr) (Real.exp_pos _).le
      _ = 1024 * Real.exp (r / 16 + -(r / 4)) := by rw [mul_assoc, ← Real.exp_add, e1]
      _ ≤ 1024 * Real.exp (-(r / 8) + -(‖x‖ ^ 2 / (4 * T'))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
      _ = _ := by rw [Real.exp_add]; ring
  unfold gauss
  calc _ = T ^ (-(d : ℝ) / 2) * ((1 + r) ^ 2 * Real.exp (-(‖x‖ ^ 2 / (4 * T)))) := by ring
    _ ≤ (ρ ^ ((d : ℝ) / 2) * T' ^ (-(d : ℝ) / 2)) *
        (1024 * Real.exp (-(r / 8)) * Real.exp (-(‖x‖ ^ 2 / (4 * T')))) :=
      mul_le_mul h1 h2 (by positivity) (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hT' _).le)
    _ = _ := by ring

/-! ### Sums -/

lemma width_pos {t₀ t : ℝ} (h0 : 0 < t₀) (ht : 0 < t + t₀) (m : ℕ) : 0 < t + 4 ^ m * t₀ := by
  have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  nlinarith

lemma mix_nonneg {t₀ t : ℝ} (h0 : 0 < t₀) (ht : 0 < t + t₀) (N : ℕ) (x : 𝔼) : 0 ≤ mix t₀ N t x :=
  sum_nonneg fun m _ => mul_nonneg (by positivity) (gauss_pos (width_pos h0 ht m) x).le

lemma norm_iteratedFDeriv_mix {t₀ t : ℝ} (h0 : 0 < t₀) (ht : 0 < t + t₀) (N : ℕ) (x : 𝔼) {i : ℕ}
    (hi : i ≤ 4) : ‖iteratedFDeriv ℝ i (mix t₀ N t) x‖ ≤ ∑ m ∈ range N,
      24 * √((1 + ‖x‖ ^ 2 / (t + 4 ^ m * t₀)) / (t + 4 ^ m * t₀)) ^ i *
        ((1 / 4) ^ m * gauss (t + 4 ^ m * t₀) x) := by
  have e : (mix t₀ N t : 𝔼 → ℝ) = fun y => ∑ m ∈ range N, ((1 / 4 : ℝ) ^ m) • gauss (t + 4 ^ m * t₀) y :=
    rfl
  rw [e, iteratedFDeriv_fun_sum_apply fun m _ => ((contDiff_gauss _).const_smul _).contDiffAt]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [iteratedFDeriv_const_smul_apply' (contDiff_gauss _).contDiffAt, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (1 / 4 : ℝ) ^ m * _ := mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_gauss (width_pos h0 ht m) x hi) (by positivity)
    _ = _ := by ring

/-- `√a ^ i` as a real power. -/
lemma rpow_half {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : a ^ ((i : ℝ) / 2) = √a ^ i := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; ring

end UniverseBirth.Mix
