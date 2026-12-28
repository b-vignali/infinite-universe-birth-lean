/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Outline

/-!
# Order-invariant measures under an isomorphism of orders

If `e` is an isomorphism of orders, measurable in both directions, the image of an order-invariant
measure is order-invariant, and it is faithful when the first one is.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace UniverseBirth

namespace RConf

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [MeasurableSpace P] [MeasurableSpace Q]

/-- `e` applied to every term of a sequence. -/
def seqEquiv (e : P ≃ᵐ Q) : (ℕ → P) ≃ᵐ (ℕ → Q) := MeasurableEquiv.piCongrRight fun _ => e

omit [PartialOrder P] [PartialOrder Q] in
lemma seqEquiv_apply (e : P ≃ᵐ Q) (ω : ℕ → P) (i : ℕ) : seqEquiv e ω i = e (ω i) := rfl

omit [PartialOrder P] [PartialOrder Q] in
lemma Xi_seqEquiv (e : P ≃ᵐ Q) (k : ℕ) (ω : ℕ → P) : Xi k (seqEquiv e ω) = e '' Xi k ω := by
  rw [Xi, Xi, image_image]; rfl

/-- `e` sends the linear extensions of `D` to those of its image. -/
lemma linExt_map (e : P ≃ᵐ Q) (he : ∀ a b, e a ≤ e b ↔ a ≤ b) (k : ℕ) (D : Finset P) :
    LinExt k (D.map e.toEquiv.toEmbedding) = (fun w : Fin k → P => fun i => e (w i)) '' LinExt k D := by
  have hlt : ∀ a b, e a < e b ↔ a < b := fun a b => by rw [lt_iff_le_not_ge, lt_iff_le_not_ge, he, he]
  have hr : ∀ w : Fin k → P, range (fun i => e (w i)) = e '' range w := fun w => by
    rw [← range_comp]; rfl
  have hc : ((D.map e.toEquiv.toEmbedding : Finset Q) : Set Q) = e '' D := by
    rw [Finset.coe_map]; rfl
  ext w
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hw : (fun i => e (e.symm (w i))) = w := funext fun i => e.apply_symm_apply _
    refine ⟨fun i => e.symm (w i), ⟨e.symm.injective.comp h1, ?_, fun a b hab => ?_⟩, hw⟩
    · rw [hc, ← hw, hr] at h2
      exact e.injective.image_injective h2
    · refine h3 a b ?_
      rwa [← hlt, e.apply_symm_apply, e.apply_symm_apply] at hab
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨e.injective.comp h1, by rw [hr, h2, hc], fun a b hab => h3 a b ((hlt _ _).1 hab)⟩

/-- **Transport of an order-invariant measure.** -/
theorem isOrderInvariant_map (e : P ≃ᵐ Q) (he : ∀ a b, e a ≤ e b ↔ a ≤ b) {m : Measure (ℕ → P)}
    (h : IsOrderInvariant m) : IsOrderInvariant (m.map (seqEquiv e)) := by
  have := h.isProbabilityMeasure
  have hF := (seqEquiv e).measurableEmbedding
  refine ⟨⟨by rw [(seqEquiv e).map_apply, preimage_univ, measure_univ]⟩, ?_, ?_, ?_⟩
  · rw [hF.ae_map_iff]
    filter_upwards [h.distinct] with ω hω
    exact e.injective.comp hω
  · rw [hF.ae_map_iff]
    filter_upwards [h.lower] with ω hω k
    rw [Xi_seqEquiv]
    rintro _ z hz ⟨x, hx, rfl⟩
    refine ⟨e.symm z, hω k ?_ hx, e.apply_symm_apply z⟩
    rwa [← he, e.apply_symm_apply]
  · intro k D' h0 w' hw'
    obtain ⟨D, rfl⟩ : ∃ D : Finset P, D.map e.toEquiv.toEmbedding = D' :=
      ⟨D'.map e.symm.toEquiv.toEmbedding, by
        ext x; simp⟩
    have hc : ((D.map e.toEquiv.toEmbedding : Finset Q) : Set Q) = e '' D := by
      rw [Finset.coe_map]; rfl
    rw [linExt_map e he] at hw' ⊢
    obtain ⟨w, hw, rfl⟩ := hw'
    have e1 : seqEquiv e ⁻¹' {ω | Xi k ω = (D.map e.toEquiv.toEmbedding : Finset Q)}
        = {ω | Xi k ω = D} := by
      ext ω
      change Xi k (seqEquiv e ω) = _ ↔ Xi k ω = _
      rw [Xi_seqEquiv, hc, e.injective.image_injective.eq_iff]
    have e2 : seqEquiv e ⁻¹' {ω | ∀ i : Fin k, ω i = e (w i)} = {ω | ∀ i : Fin k, ω i = w i} := by
      ext ω
      change (∀ i : Fin k, e (ω i) = e (w i)) ↔ ∀ i : Fin k, ω i = w i
      simp only [e.injective.eq_iff]
    rw [(seqEquiv e).map_apply, e1] at h0
    have h1 := h.uniform k D h0 w hw
    have hi : Function.Injective fun w : Fin k → P => fun i => e (w i) :=
      fun w w' hh => funext fun i => e.injective (congrFun hh i)
    rw [ncard_image_of_injective _ hi, ← h1, ProbabilityTheory.cond, ProbabilityTheory.cond,
      (seqEquiv e).restrict_map, (seqEquiv e).map_apply, e1, smul_apply, smul_apply,
      (seqEquiv e).map_apply, e2]

omit [PartialOrder P] [PartialOrder Q] in
/-- Transport of a faithful measure. -/
theorem isFaithful_map (e : P ≃ᵐ Q) {m : Measure (ℕ → P)} (h : IsFaithful m) :
    IsFaithful (m.map (seqEquiv e)) := by
  rw [IsFaithful, (seqEquiv e).measurableEmbedding.ae_map_iff]
  filter_upwards [h] with ω hω q
  obtain ⟨i, hi⟩ := hω (e.symm q)
  exact ⟨i, by rw [seqEquiv_apply, hi, e.apply_symm_apply]⟩

end RConf

end UniverseBirth
