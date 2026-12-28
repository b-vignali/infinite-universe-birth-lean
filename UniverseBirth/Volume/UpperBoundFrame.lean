/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.UpperBoundCube

/-!
# Upper bound for one cube, in any frame and for any density
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

section Transport

variable {M : Type*} [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
  {μ : Measure M} {X : Ω → Set M}

/-- The image of a Poisson process under a measurable bijection. -/
lemma IsPoissonProcess.preimage (hX : IsPoissonProcess μ Pr X) {N : Type*} [MeasurableSpace N]
    (e : N ≃ᵐ M) : IsPoissonProcess (μ.map e.symm) Pr fun ω => e ⁻¹' X ω := by
  have hc : ∀ (ω : Ω) (A : Set N), (e ⁻¹' X ω ∩ A).encard = (X ω ∩ e '' A).encard := by
    intro ω A
    rw [← e.injective.encard_image, image_preimage_inter]
  have hm : ∀ A : Set N, MeasurableSet A → μ.map e.symm A = μ (e '' A) := fun A hA => by
    rw [Measure.map_apply e.symm.measurable hA]
    congr 1; ext x; simp only [mem_preimage, mem_image]
    exact ⟨fun h => ⟨_, h, e.apply_symm_apply x⟩, by rintro ⟨y, h, rfl⟩; rwa [e.symm_apply_apply]⟩
  refine ⟨fun A hA => ?_, fun A hA h n => ?_, fun n A hA hd => ?_⟩
  · simp only [hc]; exact hX.measurable_count _ (e.measurableSet_image.2 hA)
  · simp only [hc]; rw [hm A hA] at h ⊢
    exact hX.law_count _ (e.measurableSet_image.2 hA) h n
  · simp only [hc]
    exact hX.indep_count n (fun i => e '' A i) (fun i => e.measurableSet_image.2 (hA i))
      fun i j hij => (disjoint_image_iff e.injective).2 (hd hij)

end Transport

variable {d m : ℕ}

lemma frame_surjective {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) :
    Function.Surjective (frame ϱ p) := fun z => by
  have hc := Real.rpow_pos_of_pos hϱ (-(1 : ℝ) / (d + 1))
  refine ⟨(ϱ ^ (-(1 : ℝ) / (d + 1)))⁻¹ • (boost p).symm z, ?_⟩
  rw [frame, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, LinearEquiv.apply_symm_apply]

lemma frame_add (ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d)) (z z' : Mink d) :
    frame ϱ p (z + z') = frame ϱ p z + frame ϱ p z' := by
  rw [frame, smul_add, map_add]; rfl

lemma frame_sub (ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d)) (z z' : Mink d) :
    frame ϱ p (z - z') = frame ϱ p z - frame ϱ p z' := by
  rw [frame, smul_sub, map_sub]; rfl

/-- The frame, as a measurable equivalence. -/
noncomputable def frameEquiv {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) :
    Mink d ≃ᵐ Mink d where
  toFun := frame ϱ p
  invFun z := (ϱ ^ (-(1 : ℝ) / (d + 1)))⁻¹ • (boost p).symm z
  left_inv z := by
    have hc := Real.rpow_pos_of_pos hϱ (-(1 : ℝ) / (d + 1))
    change _ • (boost p).symm (boost p _) = z
    rw [LinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  right_inv z := by
    have hc := Real.rpow_pos_of_pos hϱ (-(1 : ℝ) / (d + 1))
    change frame ϱ p _ = z
    rw [frame, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, LinearEquiv.apply_symm_apply]
  measurable_toFun := (frame_measurableEmbedding hϱ p).measurable
  measurable_invFun :=
    ((boost p).toContinuousLinearEquiv.symm.continuous.const_smul _).measurable

/-- The frame, as an embedding of orders. -/
noncomputable def frameOrder {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) :
    Mink d ↪o Mink d where
  toFun := frame ϱ p
  inj' := (frame_measurableEmbedding hϱ p).injective
  map_rel_iff' := frame_le_iff hϱ p

lemma map_frame {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (Mink d)).map (frame ϱ p) = ENNReal.ofReal ϱ • volume := by
  ext A hA
  rw [Measure.map_apply (frame_measurableEmbedding hϱ p).measurable hA, volume_preimage_frame hϱ]
  rfl

lemma integral_frame {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) (f : Mink d → ℝ) :
    ∫ z, f (frame ϱ p z) = ϱ * ∫ z, f z := by
  rw [← (frame_measurableEmbedding hϱ p).integral_map, map_frame hϱ, integral_smul_measure,
    ENNReal.toReal_ofReal hϱ.le, smul_eq_mul]

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω}
  {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr'] {μ : Measure (Mink d)}
  {X : Ω → Set (Mink d)} {P : Ω' → Set (Mink d)}

/-- **Upper bound for one cube.** -/
theorem upper_cube (b : Bounds (Mink d) m) (hl : Measurable b.lo) (hh : Measurable b.hi)
    (hX : IsPoissonProcess μ Pr X) [NullSingletonClass μ] {Q : Set (Mink d)}
    (hQm : MeasurableSet Q) (hQf : μ Q < ∞) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hμ : ∀ A ⊆ Q, MeasurableSet A → ENNReal.ofReal ϱ * volume A ≤ μ A)
    (hP : IsPoissonProcess volume Pr' P) (p : EuclideanSpace ℝ (Fin d)) {T ℓ : ℝ} (hT : 0 < T)
    (hℓ : 0 < ℓ) {χ : Mink d → ℝ} (hχ : Cutoff χ)
    (hsupp : ∀ w, χ w ≠ 0 → ∀ z ∈ box T ℓ, w + frame ϱ p z ∈ Q) {err : ℝ} (herr : 0 < err)
    (hsym : ∀ y : EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ Ioo (-(ℓ / 2)) (ℓ / 2)) →
      ∫ w, |(χ (w - frame ϱ p (space y)) + χ (w + frame ϱ p (space y))) / 2 - χ w| ≤ err * ∫ w, χ w) :
    (T * ℓ ^ d) * ∫ ω, b.logVol (X ω ∩ Q) ∂Pr ≤ ϱ * (∫ w, χ w) * ((T * ℓ ^ d) *
      Real.log ((∫ w, χ w)⁻¹ *
        (∫ w, χ w * (((b.hi (w + frame ϱ p (time T)) : ℝ) - b.lo w) / m)) + 2 * err) +
        ∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr') := by
  let ψ := frameEquiv hϱ p
  let b' := b.comp (frameOrder hϱ p) (frameOrder hϱ p).monotone
  have hψm : Measurable (frame ϱ p) := (frame_measurableEmbedding hϱ p).measurable
  have hX' := hX.preimage ψ
  have hm : ∀ A : Set (Mink d), MeasurableSet A → μ.map ψ.symm A = μ (ψ '' A) := fun A hA => by
    rw [Measure.map_apply ψ.symm.measurable hA]
    congr 1; ext x; simp only [mem_preimage, mem_image]
    exact ⟨fun h => ⟨_, h, ψ.apply_symm_apply x⟩, by rintro ⟨y, h, rfl⟩; rwa [ψ.symm_apply_apply]⟩
  have : NullSingletonClass (μ.map ψ.symm) := ⟨fun x => by
    rw [hm _ (measurableSet_singleton x), image_singleton]; exact measure_singleton _⟩
  have hQ' : ψ '' (ψ ⁻¹' Q) = Q := image_preimage_eq _ ψ.surjective
  have hχ' : Cutoff fun z => χ (frame ϱ p z) :=
    { meas := hχ.meas.comp hψm
      nonneg := fun w => hχ.nonneg _
      le_one := fun w => hχ.le_one _
      integrable := by
        refine ((frame_measurableEmbedding hϱ p).integrable_map_iff).1 ?_
        rw [map_frame hϱ]
        exact hχ.integrable.smul_measure ENNReal.ofReal_ne_top
      pos := by rw [integral_frame hϱ p χ]; exact mul_pos hϱ hχ.pos }
  have h1 := mean_le_average b' (hl.comp hψm) (hh.comp hψm) hX' (Q := ψ ⁻¹' Q)
    (ψ.measurable hQm) (by rw [hm _ (ψ.measurable hQm), hQ']; exact hQf)
    (fun A hA hAm => by
      rw [hm A hAm]
      have h2 := hμ (ψ '' A) (by rw [← hQ']; exact image_mono hA) (ψ.measurableSet_image.2 hAm)
      rw [← volume_preimage_frame hϱ p] at h2
      have h3 : frame ϱ p ⁻¹' (ψ '' A) = A := preimage_image_eq _ ψ.injective
      rwa [h3] at h2)
    hP hT hℓ hχ' (fun w hw z hz => by
      change frame ϱ p (w + z) ∈ Q
      rw [frame_add]; exact hsupp _ hw z hz)
  have h2 := average_le b' (hl.comp hψm) (hh.comp hψm) hP hT hℓ hχ' herr (fun y hy => by
    have h3 := hsym y hy
    have h4 := integral_frame hϱ p fun w => |(χ (w - frame ϱ p (space y)) +
      χ (w + frame ϱ p (space y))) / 2 - χ w|
    simp only [frame_add, frame_sub]
    rw [h4, integral_frame hϱ p χ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 hϱ.le)
  have h3 : ∀ ω, b'.logVol (ψ ⁻¹' X ω ∩ ψ ⁻¹' Q) = b.logVol (X ω ∩ Q) := fun ω => by
    refine (b.logVol_comp (frameOrder hϱ p) _).trans (congrArg b.logVol ?_)
    change ψ '' (ψ ⁻¹' (X ω ∩ Q)) = _
    exact image_preimage_eq _ ψ.surjective
  simp only [h3] at h1
  refine h1.trans (h2.trans_eq ?_)
  have h4 : ∫ w, χ (frame ϱ p w) * (((b'.hi (w + time T) : ℝ) - b'.lo w) / m) =
      ϱ * ∫ w, χ w * (((b.hi (w + frame ϱ p (time T)) : ℝ) - b.lo w) / m) := by
    rw [← integral_frame hϱ p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    change _ * (((b.hi (frame ϱ p (w + time T)) : ℝ) - b.lo (frame ϱ p w)) / m) = _
    rw [frame_add]
  rw [h4, integral_frame hϱ p χ, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hϱ.ne', one_mul]

end UniverseBirth
