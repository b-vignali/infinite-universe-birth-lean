/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Horizon.TheoremB2

/-!
# Translations of space

They preserve the causal order and the volume.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UniverseBirth

namespace Expansion

variable {E : Expansion} {d : ℕ}

instance : StandardBorelSpace (E.Spacetime d) :=
  (measurable_fst measurableSet_I : MeasurableSet
    {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ E.I}).standardBorel

/-- Conformal time from a fixed instant is measurable. -/
lemma measurable_eta {t₀ : ℝ} (h₀ : t₀ ∈ E.I) :
    Measurable fun p : E.Spacetime d => E.eta t₀ p.time := by
  have hop : IsOpen E.I :=
    (isOpen_Ioo (a := E.tmin) (b := E.tmax)).preimage continuous_coe_real_ereal
  have h2 : ContinuousOn (fun t => E.eta t₀ t) E.I := by
    intro t ht
    have := intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv h₀ ht)
      (continuousOn_inv.stronglyMeasurableAtFilter hop t ht)
      (continuousOn_inv.continuousAt (hop.mem_nhds ht))
    exact this.continuousAt.continuousWithinAt
  have h4 : Measurable (fun t : E.I => E.eta t₀ t) :=
    (continuousOn_iff_continuous_domRestrict.1 h2).measurable
  have h5 : Measurable fun p : E.Spacetime d => (⟨p.time, p.time_mem⟩ : E.I) :=
    Measurable.subtype_mk measurable_time
  generalize E.eta t₀ = f at h4 ⊢
  have h6 := h4.comp h5
  exact h6

/-- The causal order is measurable. -/
lemma measurableSet_le : MeasurableSet {q : E.Spacetime d × E.Spacetime d | q.1 ≤ q.2} := by
  obtain ⟨t₀, h₀⟩ := E.nonempty
  have h₀ : t₀ ∈ E.I := h₀
  have h1 : {q : E.Spacetime d × E.Spacetime d | q.1 ≤ q.2} = {q | q.1.time ≤ q.2.time} ∩
      {q | ‖q.2.position - q.1.position‖ ≤ E.eta t₀ q.2.time - E.eta t₀ q.1.time} := by
    ext q
    have := eta_add h₀ q.1.time_mem q.2.time_mem
    have h : E.eta q.1.time q.2.time = E.eta t₀ q.2.time - E.eta t₀ q.1.time := by linarith
    simp only [mem_ofPred_eq, le_def, mem_inter_iff, h]
  rw [h1]
  have hp := measurable_position (E := E) (d := d)
  have he := measurable_eta (E := E) (d := d) h₀
  exact (_root_.measurableSet_le (measurable_time.comp measurable_fst)
    (measurable_time.comp measurable_snd)).inter (_root_.measurableSet_le
      ((hp.comp measurable_snd).sub (hp.comp measurable_fst)).norm
      ((he.comp measurable_snd).sub (he.comp measurable_fst)))

/-- Translation by `y`. -/
def shift (y : EuclideanSpace ℝ (Fin d)) : E.Spacetime d ≃o E.Spacetime d where
  toFun p := ⟨(p.time, p.position + y), p.time_mem⟩
  invFun p := ⟨(p.time, p.position - y), p.time_mem⟩
  left_inv p := Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))
  right_inv p := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  map_rel_iff' {p q} := by
    change (p.time ≤ q.time ∧ ‖q.position + y - (p.position + y)‖ ≤ _) ↔ _
    rw [add_sub_add_right_eq_sub]; rfl

@[simp] lemma shift_time (y : EuclideanSpace ℝ (Fin d)) (p : E.Spacetime d) :
    (shift y p).time = p.time := rfl

@[simp] lemma shift_position (y : EuclideanSpace ℝ (Fin d)) (p : E.Spacetime d) :
    (shift y p).position = p.position + y := rfl

lemma measurable_shift (y : EuclideanSpace ℝ (Fin d)) :
    Measurable (shift y : E.Spacetime d → E.Spacetime d) :=
  Measurable.subtype_mk (measurable_time.prodMk (measurable_position.add_const y))

lemma measurable_shift_symm (y : EuclideanSpace ℝ (Fin d)) :
    Measurable ((shift y).symm : E.Spacetime d → E.Spacetime d) :=
  Measurable.subtype_mk (measurable_time.prodMk (measurable_position.sub_const y))

/-- Translation, as a measurable equivalence. -/
def shiftEquiv (y : EuclideanSpace ℝ (Fin d)) : E.Spacetime d ≃ᵐ E.Spacetime d :=
  ⟨(shift y).toEquiv, measurable_shift y, measurable_shift_symm y⟩

lemma measurableEmbedding_shift (y : EuclideanSpace ℝ (Fin d)) :
    MeasurableEmbedding (shift y : E.Spacetime d → E.Spacetime d) :=
  (shiftEquiv y).measurableEmbedding

/-- Translations preserve the volume. -/
lemma vol_shift (y : EuclideanSpace ℝ (Fin d)) (A : Set (E.Spacetime d)) :
    E.vol d (shift y ⁻¹' A) = E.vol d A := by
  have key : ∀ A : Set (E.Spacetime d), MeasurableSet A → E.vol d (shift y ⁻¹' A) = E.vol d A := by
    intro A hA
    have hv := E.measurableEmbedding_val d
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := Prod.map id (· + y)
    have hg : MeasurePreserving g volume volume :=
      (MeasurePreserving.id volume).prod (measurePreserving_add_right volume y)
    have hge : MeasurableEmbedding g :=
      MeasurableEmbedding.id.prodMap (measurableEmbedding_addRight y)
    have h1 : Subtype.val '' (shift y ⁻¹' A) = g ⁻¹' (Subtype.val '' A) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩
      · rintro ⟨p, hp, h⟩
        have h2 : q.1 ∈ E.I := by
          have : p.1.1 = (g q).1 := congrArg Prod.fst h
          exact (show p.1.1 = q.1 from this) ▸ p.2
        exact ⟨⟨q, h2⟩, (by
          have : shift y ⟨q, h2⟩ = p := Subtype.ext h.symm
          change shift y ⟨q, h2⟩ ∈ A
          rw [this]; exact hp), rfl⟩
    have h2 := hv.measurableSet_image.2 hA
    have e1 := hv.comap_apply ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).withDensity
      fun p => ENNReal.ofReal (E.a p.1 ^ d)) (shift y ⁻¹' A)
    have e2 := hv.comap_apply ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).withDensity
      fun p => ENNReal.ofReal (E.a p.1 ^ d)) A
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [h1, withDensity_apply _ (hg.measurable h2), withDensity_apply _ h2]
    exact hg.setLIntegral_comp_preimage_emb hge (fun p => ENNReal.ofReal (E.a p.1 ^ d)) _
  have hmp : MeasurePreserving (shiftEquiv y) (E.vol d) (E.vol d) :=
    ⟨(shiftEquiv y).measurable, Measure.ext fun A hA => by
      rw [Measure.map_apply (shiftEquiv y).measurable hA]; exact key A hA⟩
  exact hmp.measure_preimage_equiv A

end Expansion

/-- The volume of a cube. -/
lemma volume_cube (d : ℕ) (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc a b} = ENNReal.ofReal (b - a) ^ d := by
  have h1 : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc a b}
      = (WithLp.ofLp) ⁻¹' (Icc (fun _ : Fin d => a) fun _ => b) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and]
  rw [h1, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

end UniverseBirth
