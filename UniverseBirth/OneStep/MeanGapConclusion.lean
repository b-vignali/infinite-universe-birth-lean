/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.MeanGap

/-!
# The gap between the two means, conclusion
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m m' : ℕ} {U : Mink d → ℝ} {μ : Measure (Mink d)} {A N : Set (Mink d)}
  {ϱ σ : Mink d → ℝ} {p : Mink d → EuclideanSpace ℝ (Fin d)} {R κ η ϱ₀ ϱ₁ σ₀ σ₁ : ℝ}
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω}
  {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr']
  {X : Ω → Set (Mink d)} {P' : Ω' → Set (Mink d)}

/-- Upper bound for the cube at `c`. -/
lemma Nice.cube_le (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) [NullSingletonClass μ]
    (b : Bounds (Mink d) m) (hl : Measurable b.lo) (hh : Measurable b.hi)
    {α δ B T ℓ r w₀ : ℝ} {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
    (hχ : Template α δ B χ χ') (hR : (d + 2) * α ≤ R) (hT : 0 < T) (hℓ : 0 < ℓ)
    (hr0 : 0 < r) (hrδ : r ≤ δ) (hw₀ : 0 < w₀) {c : Mink d} (hc : c ∈ N)
    (hw : w₀ ≤ wid d T η ϱ σ c)
    (hX : IsPoissonProcess μ Pr X) (hP' : IsPoissonProcess volume Pr' P')
    (hr : ∀ z : Mink d, z.t ∈ Icc 0 T → (∀ i, z.x i ∈ Icc (-(ℓ / 2)) (ℓ / 2)) →
      ‖frame ((1 - η) * ϱ c) (p c) z‖ ≤ r) :
    (T * ℓ ^ d) * ∫ ω, b.logVol (X ω ∩ boxAt α c) ∂Pr ≤
      (1 - η) * ϱ c * (∫ v, χ v) * ((T * ℓ ^ d) * (Real.log (wid d T η ϱ σ c) +
          4 * (B + 1) * r ^ 2 / w₀) + ∫ ω, Real.log (Z (P' ω ∩ box T ℓ)) ∂Pr') +
        (T * ℓ ^ d) * ((1 - η) * ϱ c / wid d T η ϱ σ c *
          excess b χ (lif T η ϱ p c) (wid d T η ϱ σ c) c) := by
  have hα := hχ.α_pos
  have hB := hχ.B_nonneg
  have h1η : 0 < 1 - η := by linarith [hN.η_le]
  have hϱ : 0 < ϱ c := hN.ϱ₀_pos.trans_le (hN.ϱ_ge c hc)
  have hball : boxAt α c ⊆ Metric.closedBall c R := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_of_mem_box hz).trans (by linarith)
  have hw' : 0 < wid d T η ϱ σ c := hw₀.trans_le hw
  have hf : μ (boxAt α c) < ∞ := (hN.dens_le c hc _ hball (measurableSet_boxAt _ _)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
      rw [volume_boxAt hα]; exact ENNReal.ofReal_lt_top))
  have h := cube_upper (Pr := Pr) (Pr' := Pr') hχ b hl hh hX c hf (mul_pos h1η hϱ)
    (fun S hS hSm => hN.dens_ge c hc S (hS.trans hball) hSm) hP' (p c) hT hℓ hr0 hrδ hw' hr
  refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)) _) ?_) _)
  · gcongr
  · exact mul_nonneg (mul_pos h1η hϱ).le hχ.mass_pos.le

/-- **The gap between the two means.** -/
theorem Nice.mean_gap (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) [NullSingletonClass μ]
    (hU : Monotone U)
    (b : Bounds (Mink d) m) (hl : Measurable b.lo) (hh : Measurable b.hi)
    {α ρ P δ B T ℓ r w₀ w₁ ε₂ L : ℝ} (a ω : ℝ) {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
    (hχ : Template α δ B χ χ') (hR : (d + 2) * α ≤ R) (hρ : 0 < ρ) (hρα : ρ ≤ α)
    (hP : ∀ c ∈ N, lf (p c) ≤ P) (hT : 0 < T) (hℓ : 0 < ℓ) (hw₁ : w₁ ≤ 1)
    (hw₁' : ∀ c ∈ N, σ c * (dil d ((1 + η) * ϱ c) * T) ≤ w₁)
    (hsep : 4 * κ + 2 * w₁ ≤ σ₀ * (ρ / (2 * P)))
    (hr0 : 0 < r) (hrδ : r ≤ δ) (hw₀ : 0 < w₀) (hw : ∀ c ∈ N, w₀ ≤ wid d T η ϱ σ c)
    (g : Mink d) (J : Finset (Idx d)) (hJ : ∀ j ∈ J, tile α α j + g ∈ N)
    (hJA : ∀ j ∈ J, boxAt α (tile α α j + g) ⊆ A) (hAm : MeasurableSet A) (hAf : volume A ≠ ∞)
    (b' : Bounds (Mink d) m') (hl' : Measurable b'.lo) (hh' : Measurable b'.hi)
    (hlo : ∀ z ∈ A, (b'.lo z : ℝ) / m' ≤ U z - a - ω / 4)
    (hhi : ∀ z ∈ A, U z - a + ω / 4 ≤ (b'.hi z : ℝ) / m') (hκ : κ + w₁ ≤ ω / 4)
    (hX : IsPoissonProcess μ Pr X) (hP' : IsPoissonProcess volume Pr' P')
    (hr : ∀ c ∈ N, ∀ q, (1 - η) * ϱ c ≤ q → ∀ z : Mink d, z.t ∈ Icc 0 T →
      (∀ i, z.x i ∈ Icc (-(ℓ / 2)) (ℓ / 2)) → ‖frame q (p c) z‖ ≤ r) (hrρ : 2 * r ≤ ρ)
    (hε₂ : 0 ≤ ε₂) (hmass : (1 - ε₂) * α ^ (d + 1) ≤ ∫ v, χ v) (hL : 0 ≤ L)
    (hLb : ∀ c ∈ N, -L ≤ Real.log (σ c * (dil d ((1 + η) * ϱ c) * T)) +
      (∫ ω, Real.log (Z (P' ω ∩ box T ℓ)) ∂Pr') / (T * ℓ ^ d)) :
    ∫ ω, b.logVol (X ω ∩ goodSet α g J) ∂Pr ≤
      ∫ ω, b'.logVol (X ω ∩ (goodFamily (ℓ := ℓ) hN hU a hχ.α_pos hR hρ hρα hP hT hw₁ hw₁' hsep
          g J hJ).kept) ∂Pr +
        ∑ j ∈ J, (1 - η) * ϱ (tile α α j + g) / wid d T η ϱ σ (tile α α j + g) *
          excess b χ (lif T η ϱ p (tile α α j + g)) (wid d T η ϱ σ (tile α α j + g)) (tile α α j + g) +
        ϱ₁ * (volume A).toReal *
          (4 * η + (2 * η + ε₂) * L + 4 * (B + 1) * r ^ 2 / w₀) := by
  have hα := hχ.α_pos
  have hB := hχ.B_nonneg
  have hK : 0 < T * ℓ ^ d := by positivity
  have hη := hN.η_nonneg
  have hball : ∀ c : Mink d, boxAt α c ⊆ Metric.closedBall c R := fun c z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_of_mem_box hz).trans (by linarith)
  have low := hN.mean_kept_ge (Pr := Pr) (Pr' := Pr') hU a ω hα hR hρ hρα hP hT hℓ hw₁ hw₁' hsep
    g J hJ hJA b' hl' hh' hlo hhi hκ hX hP' (r := r) (fun c hc z hz => hr c hc _ (by
      have := hN.ϱ₀_pos.trans_le (hN.ϱ_ge c hc); nlinarith) z ⟨hz.1.1.le, hz.1.2.le⟩
      fun i => ⟨(hz.2 i).1.le, (hz.2 i).2.le⟩) hrρ
  have up := mean_goodSet_le (Pr := Pr) b hl hh hX hα g J fun j hj =>
    (hN.dens_le _ (hJ j hj) _ (hball _) (measurableSet_boxAt _ _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        rw [volume_boxAt hα]; exact ENNReal.ofReal_lt_top))
  set M' := ∫ ω, b'.logVol (X ω ∩ (goodFamily (ℓ := ℓ) hN hU a hα hR hρ hρα hP hT hw₁ hw₁' hsep
          g J hJ).kept) ∂Pr
  set E := ∫ ω, Real.log (Z (P' ω ∩ box T ℓ)) ∂Pr'
  set K := T * ℓ ^ d
  set x := 4 * (B + 1) * r ^ 2 / w₀
  have hx : 0 ≤ x := by positivity
  let D : Idx d → ℝ := fun j => (1 - η) * ϱ (tile α α j + g) / wid d T η ϱ σ (tile α α j + g) *
          excess b χ (lif T η ϱ p (tile α α j + g)) (wid d T η ϱ σ (tile α α j + g)) (tile α α j + g)
  have h1 : ∀ j ∈ J, K * ∫ ω, b.logVol (X ω ∩ boxAt α (tile α α j + g)) ∂Pr ≤
      (1 + η) * ϱ (tile α α j + g) * α ^ (d + 1) *
        (K * Real.log (σ (tile α α j + g) * (dil d ((1 + η) * ϱ (tile α α j + g)) * T)) + E) +
      K * (D j + ϱ₁ * α ^ (d + 1) * (4 * η + (2 * η + ε₂) * L + x)) := by
    intro j hj
    have hc := hJ j hj
    have hϱ : 0 < ϱ (tile α α j + g) := hN.ϱ₀_pos.trans_le (hN.ϱ_ge _ hc)
    have hσ : 0 < σ (tile α α j + g) := hN.σ₀_pos.trans_le (hN.σ_ge _ hc)
    have h1η : 0 < 1 - η := by linarith [hN.η_le]
    have h2 := hN.cube_le (Pr := Pr) (Pr' := Pr') b hl hh hχ hR hT hℓ hr0 hrδ hw₀ hc (hw _ hc) hX hP'
      (hr _ hc _ le_rfl)
    refine h2.trans (cube_arith hη hN.η_le hϱ (hN.ϱ_le _ hc) hK hχ.mass_pos.le hχ.mass_le hmass hL ?_
      (hLb _ hc) hx hε₂)
    have p1 : 0 < dil d ((1 - η) * ϱ (tile α α j + g)) := dil_pos (mul_pos h1η hϱ)
    have p2 : 0 < dil d ((1 + η) * ϱ (tile α α j + g)) := dil_pos (hN.dens_pos hc)
    rw [wid, Real.log_mul hσ.ne' (mul_pos p1 hT).ne', Real.log_mul hσ.ne' (mul_pos p2 hT).ne',
      Real.log_mul p1.ne' hT.ne', Real.log_mul p2.ne' hT.ne']
    have := log_dil_sub (d := d) hη hN.η_le hϱ
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at h2
  have h3 : ∑ j ∈ J, ϱ₁ * α ^ (d + 1) * (4 * η + (2 * η + ε₂) * L + x) ≤
      ϱ₁ * (volume A).toReal * (4 * η + (2 * η + ε₂) * L + x) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hN.ϱ₁_pos.le) (by positivity)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (sum_volume_le hα g J hAm hAf)
    rw [inter_eq_left.2 (hJA j hj), volume_boxAt hα, ENNReal.toReal_ofReal (by positivity)]
  have h4 := h2.trans (add_le_add_left low _)
  rw [← mul_add] at h4
  have h5 := le_of_mul_le_mul_left h4 hK
  have h6 : ∑ j ∈ J, D j = ∑ j ∈ J, (1 - η) * ϱ (tile α α j + g) / wid d T η ϱ σ (tile α α j + g) *
          excess b χ (lif T η ϱ p (tile α α j + g)) (wid d T η ϱ σ (tile α α j + g)) (tile α α j + g) :=
    rfl
  rw [← h6]
  linarith

end UniverseBirth
