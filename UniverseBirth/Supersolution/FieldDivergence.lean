/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.Field

/-!
# The divergence is at most `-g S / 8`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

lemma abs_tr_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : |tr L| ≤ d * ‖L‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.univ, |L (EuclideanSpace.single i 1) i| ≤ ‖L‖ := fun i _ => by
    have h1 : |L (EuclideanSpace.single i 1) i| ≤ ‖L (EuclideanSpace.single i 1)‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
    have h2 := L.le_opNorm (EuclideanSpace.single i 1)
    simp only [PiLp.norm_single, norm_one, mul_one] at h2
    exact h1.trans h2
  refine (Finset.sum_le_sum this).trans ?_
  simp

set_option maxHeartbeats 1600000 in
-- many field simplifications
/-- The algebra behind the bound on the divergence. -/
lemma div_alg {f fv fvv g ℓ ℓ' a β u m τ r s G2 GG T R S N Q Θ X Y : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hgℓ : g * ℓ = 1) (ha : a = fv / f) (hβ : β = fvv / f) (hu : u = ℓ ^ 2 * G2 / f ^ 2)
    (hm : m = ℓ ^ 2 * GG / f ^ 2) (hτ : τ = ℓ ^ 2 * T / f) (hr : r = ℓ ^ 4 * R / f ^ 3)
    (hs : s = S / f) (hN : N = f - fv)
    (hX : X = 2 * N * (G2 - GG) - 2 * ℓ ^ 2 * R)
    (hQ : Q = N ^ 2 - ℓ ^ 2 * G2) (hΘ : Θ = f ^ 2 * Q⁻¹)
    (hY : Y = 2 * N * (g * (fv - fvv)) - (2 * ℓ * ℓ' * G2 + ℓ ^ 2 * (2 * (g * GG))))
    (h1 : 1 / 2 ≤ (1 - a) ^ 2 - u) (h2 : (1 - a) ^ 2 - u ≤ 2) (h3 : 1 / 2 ≤ 1 - a) (h4 : 1 - a ≤ 2)
    (hs0 : 0 ≤ s)
    (h5 : (a - β) * ((1 - a) ^ 2 - u) + (1 - a) * (2 * a * ((1 - a) ^ 2 - u) -
      (2 * (1 - a) * (a - β) - 2 * ℓ' * u - 2 * m)) + τ * ((1 - a) ^ 2 - u) +
      2 * u * ((1 - a) ^ 2 - u) - 2 * (1 - a) * (u - m) + 2 * r ≤ -(s / 2)) :
    (f ^ 2 / 2 ≤ Q ∧ Q ≤ 2 * f ^ 2 ∧ f / 2 ≤ N ∧ N ≤ 2 * f) ∧
    (g * (fv - fvv) * Θ + N * (2 * f * (g * fv) * Q⁻¹ + f ^ 2 * (-Y / Q ^ 2))) +
      ℓ * (Θ * T + (2 * f * G2 * Q⁻¹ - f ^ 2 * X / Q ^ 2)) ≤ -(g * S / 8) := by
  obtain ⟨q, hq⟩ : ∃ q, q = (1 - a) ^ 2 - u := ⟨_, rfl⟩
  rw [← hq] at h1 h2 h5
  have hℓ0 : ℓ ≠ 0 := fun h => by rw [h] at hgℓ; simp at hgℓ
  have hf0 := hf.ne'
  have hq0 : 0 < q := by linarith
  have hq1 := hq0.ne'
  have eg : g = ℓ⁻¹ := eq_inv_of_mul_eq_one_left hgℓ
  have e1 : fv = f * a := by rw [ha]; field_simp
  have e2 : fvv = f * β := by rw [hβ]; field_simp
  have e3 : G2 = f ^ 2 * u / ℓ ^ 2 := by rw [hu]; field_simp
  have e4 : GG = f ^ 2 * m / ℓ ^ 2 := by rw [hm]; field_simp
  have e5 : T = f * τ / ℓ ^ 2 := by rw [hτ]; field_simp
  have e6 : R = f ^ 3 * r / ℓ ^ 4 := by rw [hr]; field_simp
  have e7 : S = f * s := by rw [hs]; field_simp
  have eN : N = f * (1 - a) := by rw [hN, e1]; ring
  have eQ : Q = f ^ 2 * q := by
    have e : ℓ ^ 2 * G2 = f ^ 2 * u := by rw [e3]; field_simp
    rw [hQ, eN, e, hq]; ring
  have hf2 : 0 < f ^ 2 := by positivity
  have p1 := mul_le_mul_of_nonneg_left h1 hf2.le
  have p2 := mul_le_mul_of_nonneg_left h2 hf2.le
  have p3 := mul_le_mul_of_nonneg_left h3 hf.le
  have p4 := mul_le_mul_of_nonneg_left h4 hf.le
  refine ⟨⟨by rw [eQ]; linarith, by rw [eQ]; linarith, by rw [eN]; linarith,
    by rw [eN]; linarith⟩, ?_⟩
  have e8 : X = 2 * (f * (1 - a)) * (f ^ 2 * u / ℓ ^ 2 - f ^ 2 * m / ℓ ^ 2) -
      2 * ℓ ^ 2 * (f ^ 3 * r / ℓ ^ 4) := by rw [hX, eN, e3, e4, e6]
  have e9 : Y = f ^ 2 * g * (2 * (1 - a) * (a - β) - 2 * ℓ' * u - 2 * m) := by
    rw [hY, eN, e1, e2, e3, e4, eg]; field_simp; ring
  have key : (g * (fv - fvv) * Θ + N * (2 * f * (g * fv) * Q⁻¹ + f ^ 2 * (-Y / Q ^ 2))) +
      ℓ * (Θ * T + (2 * f * G2 * Q⁻¹ - f ^ 2 * X / Q ^ 2)) =
      g * f / q ^ 2 * ((a - β) * q + (1 - a) * (2 * a * q -
      (2 * (1 - a) * (a - β) - 2 * ℓ' * u - 2 * m)) + τ * q +
      2 * u * q - 2 * (1 - a) * (u - m) + 2 * r) := by
    clear hq h1 h2 h3 h4 h5 p1 p2 p3 p4
    obtain ⟨w, hw⟩ : ∃ w, w = q⁻¹ := ⟨_, rfl⟩
    have hwq : w * q = 1 := by rw [hw]; exact inv_mul_cancel₀ hq1
    have k1 : Θ = w := by rw [hΘ, eQ, hw]; field_simp
    have k2 : f * Q⁻¹ = w / f := by rw [eQ, hw]; field_simp
    have k3 : f ^ 2 * (-Y / Q ^ 2) = -(g * (2 * (1 - a) * (a - β) - 2 * ℓ' * u - 2 * m)) * w ^ 2 := by
      rw [e9, eQ, hw]; field_simp
    have k4 : ℓ * T = g * f * τ := by rw [e5, eg]; field_simp
    have k5 : ℓ * (G2 * (w / f)) = g * f * u * w := by rw [e3, eg]; field_simp
    have k6 : ℓ * (f ^ 2 * X / Q ^ 2) = 2 * g * f * ((1 - a) * (u - m) - r) * w ^ 2 := by
      rw [e8, eQ, hw, eg]; field_simp
    have k7 : g * f / q ^ 2 = g * f * w ^ 2 := by rw [hw]; field_simp
    have k8 : N * (2 * f * (g * fv) * Q⁻¹) = 2 * g * f * a * (1 - a) * w := by
      rw [show N * (2 * f * (g * fv) * Q⁻¹) = 2 * N * g * fv * (f * Q⁻¹) by ring, k2, eN, e1]
      field_simp
    rw [k7]
    calc _ = g * (fv - fvv) * Θ + N * (2 * f * (g * fv) * Q⁻¹) + N * (f ^ 2 * (-Y / Q ^ 2)) +
          (Θ * (ℓ * T) + 2 * (ℓ * (G2 * (f * Q⁻¹))) - ℓ * (f ^ 2 * X / Q ^ 2)) := by ring
      _ = _ := by
        rw [k8, k3, k4, k2, k5, k6, k1, eN, e1, e2]
        linear_combination (-(g * f * ((a - β) + (1 - a) * (2 * a) + τ + 2 * u)) * w) * hwq
  rw [key, e7]
  have h6 : 0 < g * f / q ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left h5 h6.le).trans ?_
  have h7 : 1 / 4 ≤ 1 / q ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ g * f * (s / 2) by positivity)
  have e : g * f / q ^ 2 * -(s / 2) = -(g * f * (s / 2) * (1 / q ^ 2)) := by ring
  rw [e]; linarith

namespace Jet

/-- The constants of a ceiling. -/
structure Small (d : ℕ) (s₀ s₁ K δ K₁ : ℝ) : Prop where
  s₀_pos : 0 < s₀
  δ_pos : 0 < δ
  K_nonneg : 0 ≤ K
  one_le : 1 ≤ K₁
  hK : K ≤ K₁
  hs : s₁ ≤ K₁
  hsd : s₁ * d * K ≤ K₁
  hss : s₁ ^ 2 * K ≤ K₁
  hδ : 200 * K₁ ^ 3 * δ ≤ 1

/-- The normalized quantities. -/
lemma num_bounds {F : Jet d} {v₁ s₀ s₁ K δ K₁ : ℝ} (hF : F.Good v₁ s₀ s₁ K δ) (hK : Small d s₀ s₁ K δ K₁)
    {v ℓ ℓ' : ℝ} (x : EuclideanSpace ℝ (Fin d)) (hv : v < v₁) (hf : 0 < F.f v x)
    (hℓ : ℓ ^ 2 ∈ Icc s₀ s₁) (hℓ' : |ℓ'| ≤ K₁) :
    let f := F.f v x
    let a := F.fv v x / f
    let β := F.fvv v x / f
    let u := ℓ ^ 2 * ‖F.G v x‖ ^ 2 / f ^ 2
    let m := ℓ ^ 2 * ⟪F.G v x, F.Gv v x⟫ / f ^ 2
    let τ := ℓ ^ 2 * tr (F.L v x) / f
    let r := ℓ ^ 4 * ⟪(F.L v x).adjoint (F.G v x), F.G v x⟫ / f ^ 3
    let s := F.S v x / f
    (1 / 2 ≤ (1 - a) ^ 2 - u ∧ (1 - a) ^ 2 - u ≤ 2 ∧ 1 / 2 ≤ 1 - a ∧ 1 - a ≤ 2) ∧
    (a - β) * ((1 - a) ^ 2 - u) + (1 - a) * (2 * a * ((1 - a) ^ 2 - u) -
      (2 * (1 - a) * (a - β) - 2 * ℓ' * u - 2 * m)) + τ * ((1 - a) ^ 2 - u) +
      2 * u * ((1 - a) ^ 2 - u) - 2 * (1 - a) * (u - m) + 2 * r ≤ -(s / 2) := by
  intro f a β u m τ r s
  have hS := hF.S_nonneg v hv x
  have hs : 0 ≤ s := div_nonneg hS hf.le
  have hs1 : 0 ≤ s₁ := hK.s₀_pos.le.trans (hℓ.1.trans hℓ.2)
  have hδ := hK.δ_pos
  have hK0 := hK.K_nonneg
  have h1 := hK.one_le
  have hsδ : s ≤ δ := (div_le_iff₀ hf).2 (hF.hS v hv x)
  have eS : F.S v x = s * f := (div_mul_cancel₀ _ hf.ne').symm
  have hG := hF.hG v hv x
  have hGv := hF.hGv v hv x
  have hL := hF.hL v hv x
  rw [eS] at hG hGv hL
  have hδs : 0 ≤ δ * s := by positivity
  have hδ1 : δ ≤ 1 := by
    have h2 : 1 ≤ K₁ ^ 3 := one_le_pow₀ h1
    have h3 := mul_le_mul_of_nonneg_right h2 hδ.le
    have h4 := hK.hδ
    nlinarith
  have hinner : |⟪F.G v x, F.Gv v x⟫| ≤ δ * s * f ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖F.G v x‖ - ‖F.Gv v x‖)]
  have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg _
  refine div_num (K := K₁) (δ := δ) h1 hδ hK.hδ hs hsδ ?_ ?_ ?_ ?_ ?_ ?_ hℓ' ?_
  · simp only [a]; rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
    have h2 := hF.hfv v hv x
    rw [eS] at h2
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right hK.hK (mul_nonneg hs hf.le); linarith
  · simp only [τ]; rw [abs_div, abs_of_pos hf, div_le_iff₀ hf, abs_mul, abs_of_nonneg hℓ2]
    calc ℓ ^ 2 * |tr (F.L v x)| ≤ s₁ * (d * (K * (s * f))) := by
          refine mul_le_mul hℓ.2 ((abs_tr_le _).trans ?_) (abs_nonneg _) hs1
          gcongr
      _ = (s₁ * d * K) * (s * f) := by ring
      _ ≤ K₁ * (s * f) := by have := hK.hsd; gcongr
      _ = _ := by ring
  · simp only [β]; rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
    have h2 := hF.hfvv v hv x
    rw [eS] at h2; linarith
  · simp only [u]; rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc ℓ ^ 2 * ‖F.G v x‖ ^ 2 ≤ K₁ * (δ * (s * f) * f) :=
          mul_le_mul (hℓ.2.trans hK.hs) hG (by positivity) (by linarith)
      _ = _ := by ring
  · simp only [m]; rw [abs_div, abs_of_pos (show 0 < f ^ 2 by positivity),
      div_le_iff₀ (by positivity), abs_mul, abs_of_nonneg hℓ2]
    calc ℓ ^ 2 * |⟪F.G v x, F.Gv v x⟫| ≤ K₁ * (δ * s * f ^ 2) :=
          mul_le_mul (hℓ.2.trans hK.hs) hinner (abs_nonneg _) (by linarith)
      _ = _ := by ring
  · simp only [r]; rw [abs_div, abs_of_pos (show 0 < f ^ 3 by positivity),
      div_le_iff₀ (by positivity), abs_mul, abs_of_nonneg (show 0 ≤ ℓ ^ 4 by positivity)]
    have h2 : |⟪(F.L v x).adjoint (F.G v x), F.G v x⟫| ≤ (K * (s * f)) * (δ * (s * f) * f) := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖F.G v x‖ * ‖F.L v x (F.G v x)‖ ≤ ‖F.G v x‖ * (‖F.L v x‖ * ‖F.G v x‖) := by
            gcongr; exact (F.L v x).le_opNorm _
        _ = ‖F.L v x‖ * ‖F.G v x‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h3 : ℓ ^ 4 ≤ s₁ ^ 2 := by
      have : ℓ ^ 4 = (ℓ ^ 2) ^ 2 := by ring
      rw [this]; exact pow_le_pow_left₀ hℓ2 hℓ.2 2
    have hs' : s ≤ 1 := hsδ.trans hδ1
    calc ℓ ^ 4 * |⟪(F.L v x).adjoint (F.G v x), F.G v x⟫| ≤
          s₁ ^ 2 * ((K * (s * f)) * (δ * (s * f) * f)) := by gcongr
      _ = (s₁ ^ 2 * K) * (δ * s * f ^ 3) * s := by ring
      _ ≤ K₁ * (δ * s * f ^ 3) * 1 := by have := hK.hss; gcongr
      _ = _ := by ring
  · have h2 := hF.gain v hv x _ hℓ
    have e : a + τ = (F.fv v x + ℓ ^ 2 * tr (F.L v x)) / f := by simp only [a, τ]; ring
    rw [e, div_le_iff₀ hf]; rw [eS] at h2; linarith

/-- **The divergence.** -/
lemma div_le {F : Jet d} {v₁ s₀ s₁ K δ K₁ : ℝ} (hF : F.Good v₁ s₀ s₁ K δ) (hK : Small d s₀ s₁ K δ K₁)
    {v g ℓ ℓ' : ℝ} (x : EuclideanSpace ℝ (Fin d)) (hv : v < v₁) (hf : 0 < F.f v x) (hg : 0 < g)
    (hgℓ : g * ℓ = 1) (hℓ : ℓ ^ 2 ∈ Icc s₀ s₁) (hℓ' : |ℓ'| ≤ K₁) :
    (F.f v x ^ 2 / 2 ≤ F.Q ℓ v x ∧ F.Q ℓ v x ≤ 2 * F.f v x ^ 2 ∧ F.f v x / 2 ≤ F.N v x ∧
      F.N v x ≤ 2 * F.f v x) ∧
    (g * (F.fv v x - F.fvv v x) * F.Θ ℓ v x + F.N v x *
        (2 * F.f v x * (g * F.fv v x) * (F.Q ℓ v x)⁻¹ +
          F.f v x ^ 2 * (-(F.Qη g ℓ ℓ' v x) / F.Q ℓ v x ^ 2))) +
      ℓ * (F.Θ ℓ v x * tr (F.L v x) +
      (2 * F.f v x * ‖F.G v x‖ ^ 2 * (F.Q ℓ v x)⁻¹ -
        F.f v x ^ 2 * ⟪F.Qx ℓ v x, F.G v x⟫ / F.Q ℓ v x ^ 2)) ≤ -(g * F.S v x / 8) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := num_bounds hF hK x hv hf hℓ hℓ'
  have hs0 : 0 ≤ F.S v x / F.f v x := div_nonneg (hF.S_nonneg v hv x) hf.le
  exact div_alg hf hg hgℓ rfl rfl rfl rfl rfl rfl rfl rfl
    (by rw [Qx, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (F.G v x) (F.Gv v x)]) rfl rfl rfl h1 h2 h3 h4 hs0 h5

end Jet

end UniverseBirth
