/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.Gaussian

/-!
# The heat equation and joint regularity

`∂_t mix = Δ mix` for `t + t₀ > 0`, and the derivatives of `mix t₀ N t` at `x` are smooth functions of `(t, x)`.
-/

@[expose] public section

open Finset InnerProductSpace Laplacian

namespace UniverseBirth.Mix

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma hasFDerivAt_gauss (T : ℝ) (x : 𝔼) :
    HasFDerivAt (gauss T : 𝔼 → ℝ) ((-(gauss T x / (2 * T))) • ip x) x := by
  have h := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / (4 * T))).neg).exp).const_mul
    (T ^ (-(d : ℝ) / 2))
  have e : (gauss T : 𝔼 → ℝ) = fun y => T ^ (-(d : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 * (1 / (4 * T)))) := by
    funext y; rw [gauss, mul_one_div]
  rw [e]
  refine h.congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, _root_.neg_apply, Pi.neg_apply, smul_eq_mul,
    innerSL_apply_apply, ip_apply, two_smul, _root_.add_apply]
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · field_simp; ring

lemma laplacian_gauss {T : ℝ} (hT : T ≠ 0) (x : 𝔼) :
    (Δ (gauss T : 𝔼 → ℝ)) x = (‖x‖ ^ 2 / (4 * T ^ 2) - d / (2 * T)) * gauss T x := by
  have h1 : fderiv ℝ (gauss T : 𝔼 → ℝ) = fun y => (-(gauss T y / (2 * T))) • ip y :=
    funext fun y => (hasFDerivAt_gauss T y).fderiv
  have h2 := (((hasFDerivAt_gauss T x).mul_const (1 / (2 * T))).neg).smul
    ((ip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ).hasFDerivAt (x := x))
  change HasFDerivAt (fun y : 𝔼 => (-(gauss T y * (1 / (2 * T)))) • ip y) _ x at h2
  have h3 : ∀ v : 𝔼, iteratedFDeriv ℝ 2 (gauss T) x ![v, v]
      = (inner ℝ x v ^ 2 / (4 * T ^ 2) - ‖v‖ ^ 2 / (2 * T)) * gauss T x := by
    intro v
    rw [iteratedFDeriv_two_apply, h1]
    have e : (fun y : 𝔼 => (-(gauss T y / (2 * T))) • ip y)
        = fun y => (-(gauss T y * (1 / (2 * T)))) • ip y := by
      funext y; rw [mul_one_div]
    rw [e, HasFDerivAt.fderiv h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ip_apply,
      _root_.neg_apply, Pi.neg_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
    field_simp; ring
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [h3, OrthonormalBasis.norm_eq_one]
  rw [← sum_mul, sum_sub_distrib, ← sum_div, (stdOrthonormalBasis ℝ 𝔼).sum_sq_inner_left x]
  simp only [sum_const, card_univ, Fintype.card_fin, finrank_euclideanSpace, nsmul_eq_mul]
  ring

lemma hasDerivAt_gauss {T : ℝ} (hT : 0 < T) (x : 𝔼) :
    HasDerivAt (fun T => gauss T x) ((Δ (gauss T : 𝔼 → ℝ)) x) T := by
  have h1 := (Real.hasDerivAt_rpow_const (p := -(d : ℝ) / 2) (Or.inl hT.ne'))
  have h2 := (((hasDerivAt_inv hT.ne').const_mul (‖x‖ ^ 2 / 4)).neg).exp
  have h := h1.mul h2
  simp only [Pi.neg_apply] at h
  have e : (fun T => gauss T x) = fun T : ℝ => T ^ (-(d : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 4 * T⁻¹)) := by
    funext T; rw [gauss, ← div_div, div_eq_mul_inv (‖x‖ ^ 2 / 4)]
  rw [e]
  refine h.congr_deriv ?_
  rw [laplacian_gauss hT.ne', gauss, ← div_div, div_eq_mul_inv (‖x‖ ^ 2 / 4), Real.rpow_sub_one hT.ne']
  field_simp; ring

/-- **The heat equation.** -/
theorem hasDerivAt_mix {t₀ t : ℝ} (h0 : 0 < t₀) (ht : 0 < t + t₀) (N : ℕ) (x : 𝔼) :
    HasDerivAt (fun t => mix t₀ N t x) ((Δ (mix t₀ N t : 𝔼 → ℝ)) x) t := by
  have e : (Δ (mix t₀ N t : 𝔼 → ℝ)) x
      = ∑ m ∈ range N, (1 / 4 : ℝ) ^ m * (Δ (gauss (t + 4 ^ m * t₀) : 𝔼 → ℝ)) x := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h : ∀ v : Fin 2 → 𝔼, iteratedFDeriv ℝ 2 (mix t₀ N t) x v
        = ∑ m ∈ range N, (1 / 4 : ℝ) ^ m * iteratedFDeriv ℝ 2 (gauss (t + 4 ^ m * t₀)) x v := by
      intro v
      have e : (mix t₀ N t : 𝔼 → ℝ)
          = fun y => ∑ m ∈ range N, ((1 / 4 : ℝ) ^ m) • gauss (t + 4 ^ m * t₀) y := rfl
      rw [e, iteratedFDeriv_fun_sum_apply fun m _ => ((contDiff_gauss _).const_smul _).contDiffAt,
        _root_.sum_apply]
      refine sum_congr rfl fun m _ => ?_
      rw [iteratedFDeriv_const_smul_apply' (contDiff_gauss _).contDiffAt]; rfl
    simp only [h, mul_sum]
    exact sum_comm
  rw [e]
  unfold mix
  exact HasDerivAt.fun_sum fun m _ => (((hasDerivAt_gauss (width_pos h0 ht m) x).comp_add_const t
    (4 ^ m * t₀))).const_mul _

/-- `mix` is smooth in `(t, x)`. -/
lemma contDiffAt_mix_uncurry {t₀ : ℝ} (h0 : 0 < t₀) (N : ℕ) {p : ℝ × 𝔼} (hp : 0 < p.1 + t₀)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (fun p : ℝ × 𝔼 => mix t₀ N p.1 p.2) p := by
  unfold mix gauss
  refine ContDiffAt.sum fun m _ => contDiffAt_const.mul ?_
  have hT := (width_pos h0 hp m).ne'
  have h1 : ContDiffAt ℝ n (fun p : ℝ × 𝔼 => p.1 + 4 ^ m * t₀) p := contDiffAt_fst.add contDiffAt_const
  exact (h1.rpow_const_of_ne hT).mul
    ((contDiffAt_snd.norm_sq ℝ).div (contDiffAt_const.mul h1) (by positivity)).neg.exp

end UniverseBirth.Mix
