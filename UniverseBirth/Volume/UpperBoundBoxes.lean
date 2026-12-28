/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.UpperBound

/-!
# Upper bound for one cube, by boxes at rest
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Mink

variable {d : ℕ}

instance : Nontrivial (Mink d) := inferInstanceAs (Nontrivial (ℝ × EuclideanSpace ℝ (Fin d)))

/-- Translation, as an embedding of orders. -/
noncomputable def shiftBy (w : Mink d) : Mink d ↪o Mink d where
  toFun z := w + z
  inj' := add_right_injective w
  map_rel_iff' := by
    intro z z'
    change ‖(w + z').x - (w + z).x‖ ≤ (w + z').t - (w + z).t ↔ ‖z'.x - z.x‖ ≤ z'.t - z.t
    rw [x_add, x_add, t_add, t_add, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]

lemma shiftBy_apply (w z : Mink d) : shiftBy w z = w + z := rfl

/-- Reflection of space, as an embedding of orders. -/
noncomputable def mirror : Mink d ↪o Mink d where
  toFun z := (z.t, -z.x)
  inj' z z' h := by
    have h1 := congrArg Mink.t h
    have h2 := congrArg Mink.x h
    exact Mink.ext h1 (neg_injective h2)
  map_rel_iff' := by
    intro z z'
    change ‖-z'.x - -z.x‖ ≤ z'.t - z.t ↔ ‖z'.x - z.x‖ ≤ z'.t - z.t
    rw [neg_sub_neg, norm_sub_rev]

lemma mirror_mirror (z : Mink d) : mirror (mirror z) = z := Mink.ext rfl (neg_neg _)

lemma mirror_mem_box {T ℓ : ℝ} {z : Mink d} : mirror z ∈ box T ℓ ↔ z ∈ box T ℓ := by
  have e : ∀ i, (mirror z).x i = - z.x i := fun i => rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    have := h2 i; rw [e] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    rw [e]
    exact ⟨by linarith [(h2 i).2], by linarith [(h2 i).1]⟩

lemma measurePreserving_mirror : MeasurePreserving (mirror : Mink d → Mink d) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))

lemma measurableEmbedding_mirror : MeasurableEmbedding (mirror : Mink d → Mink d) :=
  (MeasurableEquiv.mk ⟨mirror, mirror, mirror_mirror, mirror_mirror⟩
    measurePreserving_mirror.measurable measurePreserving_mirror.measurable).measurableEmbedding

/-- The spatial vector `y`. -/
def space (y : EuclideanSpace ℝ (Fin d)) : Mink d := (0, y)
/-- The time vector `s`. -/
def time (s : ℝ) : Mink d := (s, 0)

lemma eq_time_add_space (z : Mink d) : z = time z.t + space z.x :=
  Mink.ext (add_zero _).symm (zero_add _).symm

lemma mirror_eq (z : Mink d) : mirror z = time z.t - space z.x :=
  Mink.ext (sub_zero _).symm (zero_sub _).symm

end Mink

open Mink

variable {d m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω}
  {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr'] {μ : Measure (Mink d)}
  {X : Ω → Set (Mink d)} {P : Ω' → Set (Mink d)}

lemma frame_one_zero : (frame 1 0 : Mink d → Mink d) = id := by
  ext1 z
  have h : lf (0 : EuclideanSpace ℝ (Fin d)) = 1 := by simp [lf]
  refine Mink.ext ?_ ?_
  · change lf 0 * (((1 : ℝ) ^ (-(1 : ℝ) / (d + 1))) * z.t) + inner ℝ 0 _ = z.t
    rw [h, inner_zero_left, Real.one_rpow]; ring
  · change (((1 : ℝ) ^ (-(1 : ℝ) / (d + 1))) • z.x) + (_ : ℝ) • (0 : EuclideanSpace ℝ (Fin d)) = z.x
    rw [Real.one_rpow, one_smul, smul_zero, add_zero]

/-- The mean for a box at the position `w`. -/
noncomputable def Bounds.boxMean (b : Bounds (Mink d) m) (Pr' : Measure Ω') (P : Ω' → Set (Mink d))
    (T ℓ : ℝ) (w : Mink d) : ℝ :=
  ∫ ω, (b.comp (shiftBy w) (shiftBy w).monotone).logVol (P ω ∩ box T ℓ) ∂Pr'

lemma volume_box_lt_top (T ℓ : ℝ) : volume (box T ℓ : Set (Mink d)) < ∞ := by
  rw [volume_box]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness)

section Bounds

variable (b : Bounds (Mink d) m) (hl : Measurable b.lo) (hh : Measurable b.hi)

include hl hh

lemma lawF_shiftBy (w : Mink d) : LawF (b.comp (shiftBy w) (shiftBy w).monotone).logVol :=
  (b.comp (shiftBy w) (shiftBy w).monotone).lawF Mink.measurableSet_le'
    (hl.comp (measurable_const_add w)) (hh.comp (measurable_const_add w))

/-- The mean in the region `Q` is at most that of a box inside `Q`. -/
lemma mean_box_le (hX : IsPoissonProcess μ Pr X) [NullSingletonClass μ] {Q : Set (Mink d)}
    (hQf : μ Q < ∞) (hμ : ∀ A ⊆ Q, MeasurableSet A → volume A ≤ μ A)
    (hP : IsPoissonProcess volume Pr' P) {T ℓ : ℝ} {w : Mink d}
    (hw : ∀ z ∈ box T ℓ, w + z ∈ Q) :
    ∫ ω, b.logVol (X ω ∩ shiftBy w '' box T ℓ) ∂Pr ≤ b.boxMean Pr' P T ℓ w := by
  have he : MeasurableEmbedding (shiftBy w) := measurableEmbedding_addLeft w
  have hBm : MeasurableSet (shiftBy w '' box T ℓ) := he.measurableSet_image.2 (measurableSet_box T ℓ)
  have hsub : shiftBy w '' box T ℓ ⊆ Q := by rintro _ ⟨z, hz, rfl⟩; exact hw z hz
  have hf := lt_of_le_of_lt (measure_mono hsub) hQf
  have hF := b.lawF Mink.measurableSet_le' hl hh
  have hpre : shiftBy w ⁻¹' (shiftBy w '' box T ℓ) = box T ℓ := preimage_image_eq _ he.injective
  have hv : ∀ A : Set (Mink d), volume (shiftBy w ⁻¹' A) = volume A := fun A =>
    measure_preimage_add volume w A
  have hvf : volume (shiftBy w '' box T ℓ) < ∞ := by rw [← hv, hpre]; exact volume_box_lt_top T ℓ
  have h1 := integral_anti hP hX hBm hf (fun A hA hAm => hμ A (hA.trans hsub) hAm) hF
    (fun S T hT _ h => b.logVol_anti hT h) (b.integrable_logVol hF hP hBm hvf)
    (b.integrable_logVol hF hX hBm hf)
  refine h1.trans_eq ?_
  have h2 := identDistrib_law hP hP he hBm hvf (fun A _ _ => hv A)
    (F := (b.comp (shiftBy w) (shiftBy w).monotone).logVol) hF
    (fun S _ => (b.logVol_comp (shiftBy w) S).symm)
  rw [hpre] at h2
  exact h2.integral_eq.symm

/-- The function to be integrated in the model with a Poisson number of independent points. -/
noncomputable def boxFun (b : Bounds (Mink d) m) (w : Mink d) (p : ℕ × (ℕ → Mink d)) : ℝ :=
  (b.comp (shiftBy w) (shiftBy w).monotone).logVol (range fun i : Fin p.1 => p.2 i)

lemma measurable_boxFun : Measurable fun q : Mink d × (ℕ × (ℕ → Mink d)) => boxFun b q.1 q.2 := by
  have h1 : ∀ n : ℕ, Measurable fun q : Mink d × (ℕ → Mink d) => boxFun b q.1 (n, q.2) := fun n => by
    have hadd : Measurable fun q : Mink d × Mink d => q.1 + q.2 := measurable_add
    have h := measurable_Zb_range (N := Mink d) (m := m) (lo := fun w x => b.lo (w + x))
      (hi := fun w x => b.hi (w + x)) Mink.measurableSet_le' (hl.comp hadd) (hh.comp hadd) n
    exact h.comp (measurable_fst.prodMk
      (g := fun q : Mink d × (ℕ → Mink d) => fun i : Fin n => q.2 i)
      (Measurable.of_eval fun i => (measurable_pi_apply (i : ℕ)).comp measurable_snd))
  have h2 : Measurable fun q : ℕ × (Mink d × (ℕ → Mink d)) => boxFun b q.2.1 (q.1, q.2.2) :=
    measurable_from_prod_countable_right h1
  exact h2.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- The model: a probability space with a Poisson number of independent points in the box. -/
lemma exists_model (hP : IsPoissonProcess volume Pr' P) {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    ∃ Q : Measure (ℕ × (ℕ → Mink d)), IsProbabilityMeasure Q ∧
      (∀ᵐ p ∂Q, (range fun i : Fin p.1 => p.2 i) ⊆ box T ℓ) ∧
      (Integrable (fun p => ((range fun i : Fin p.1 => p.2 i).ncard : ℝ) ^ 2) Q) ∧
      (∀ w, b.boxMean Pr' P T ℓ w = ∫ p, boxFun b w p ∂Q) ∧
      (∀ w, b.boxMean Pr' P T ℓ w = ∫ p,
        ((b.comp (shiftBy w) (shiftBy w).monotone).comp mirror mirror.monotone).logVol
          (range fun i : Fin p.1 => p.2 i) ∂Q) ∧
      (∀ W : ℝ, 0 < W → Integrable (fun p => logZw W (range fun i : Fin p.1 => p.2 i)) Q ∧
        ∫ p, logZw W (range fun i : Fin p.1 => p.2 i) ∂Q =
          (volume (box T ℓ : Set (Mink d))).toReal * Real.log W +
            ∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr') := by
  have hBm := measurableSet_box (d := d) T ℓ
  have hBf := volume_box_lt_top (d := d) T ℓ
  have hB0 : volume (box T ℓ : Set (Mink d)) ≠ 0 := by
    rw [volume_box]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 hT).ne' (pow_ne_zero _ (ENNReal.ofReal_pos.2 hℓ).ne')
  have : IsFiniteMeasure (volume.restrict (box T ℓ : Set (Mink d))) := isFiniteMeasure_restrict.2 hBf.ne
  have : NeZero (volume.restrict (box T ℓ : Set (Mink d))) :=
    ⟨fun h => hB0 (Measure.restrict_eq_zero.1 h)⟩
  have : NullSingletonClass (volume.restrict (box T ℓ : Set (Mink d))) :=
    ⟨fun x => le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton x)) zero_le⟩
  obtain ⟨Y, hY, hY'⟩ := exists_iid (volume.restrict (box T ℓ : Set (Mink d)))
  set κ := (volume.restrict (box T ℓ : Set (Mink d))) univ
  set I : Measure (ℕ → Mink d) := Measure.infinitePi fun _ : ℕ => κ⁻¹ • volume.restrict (box T ℓ)
  have hκ : κ = volume (box T ℓ : Set (Mink d)) := Measure.restrict_apply_univ _
  have : IsProbabilityMeasure (κ⁻¹ • volume.restrict (box T ℓ : Set (Mink d))) := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (by rw [hκ]; exact hB0)
      (by rw [hκ]; exact hBf.ne)]⟩
  set Q := (poissonMeasure κ.toNNReal).prod I
  have hr : ∀ A ⊆ (box T ℓ : Set (Mink d)), MeasurableSet A →
      volume A = volume.restrict (box T ℓ) A := fun A hA hAm => by
    rw [Measure.restrict_apply hAm, inter_eq_left.2 hA]
  have hrf : volume.restrict (box T ℓ) (box T ℓ : Set (Mink d)) < ∞ := by
    rw [← hr _ le_rfl hBm]; exact hBf
  have hsub : ∀ᵐ p ∂Q, Y p ⊆ box T ℓ := by
    have hc : volume.restrict (box T ℓ : Set (Mink d)) (box T ℓ)ᶜ = 0 := by
      rw [Measure.restrict_apply hBm.compl, compl_inter_self, measure_empty]
    have h1 := lintegral_encard hY hBm.compl (by rw [hc]; exact ENNReal.zero_lt_top)
    rw [hc, lintegral_eq_zero_iff (measurable_encard hY hBm.compl)] at h1
    filter_upwards [h1] with p hp
    have h2 : (Y p ∩ (box T ℓ)ᶜ).encard = 0 := by simpa using hp
    exact fun z hz => by_contra fun h => (encard_eq_zero.1 h2).le ⟨hz, h⟩
  have hae : ∀ᵐ p ∂Q, Y p ∩ box T ℓ = range fun i : Fin p.1 => p.2 i := by
    filter_upwards [hY', hsub] with p h1 h2
    rw [inter_eq_left.2 h2, h1]
  refine ⟨Q, inferInstance, ?_, ?_, fun w => ?_, fun w => ?_, fun W hW => ?_⟩
  · filter_upwards [hY', hsub] with p h1 h2
    rw [← h1]; exact h2
  · refine (integrable_ncard_sq hY hBm hrf).congr ?_
    filter_upwards [hae] with p hp
    rw [hp]
  · have h := (identDistrib_law' hP hY hBm hrf hr (lawF_shiftBy b hl hh w)).integral_eq
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [hae] with p hp
    rw [hp]; rfl
  · have hm : mirror ⁻¹' (box T ℓ : Set (Mink d)) = box T ℓ := by ext z; exact mirror_mem_box
    have h := identDistrib_law hY hP measurableEmbedding_mirror hBm hBf
      (fun A hA hAm => by
        rw [Measure.restrict_apply (measurePreserving_mirror.measurable hAm),
          inter_eq_left.2 (by rw [← hm]; exact preimage_mono hA),
          measurePreserving_mirror.measure_preimage hAm.nullMeasurableSet])
      (F := ((b.comp (shiftBy w) (shiftBy w).monotone).comp mirror mirror.monotone).logVol)
      (lawF_shiftBy b hl hh w)
      (fun S _ => ((b.comp (shiftBy w) (shiftBy w).monotone).logVol_comp mirror S).symm)
    rw [hm] at h
    refine h.integral_eq.symm.trans (integral_congr_ae ?_)
    filter_upwards [hae] with p hp
    rw [hp]
  · have hF : LawF (logZw W : Set (Mink d) → ℝ) :=
      measurable_of_orderType Mink.measurableSet_le' fun S T ⟨e⟩ => logZw_congr W e
    have h := identDistrib_law' hP hY hBm hrf hr hF
    have h1 := integral_logZw hP one_pos (X := P) (Pr' := Pr')
      (by rw [ENNReal.ofReal_one, one_smul]; exact hP) 0 hBm hBf hW
    rw [frame_one_zero, image_id] at h1
    have hae' : (fun p => logZw W (Y p ∩ box T ℓ)) =ᵐ[Q]
        fun p => logZw W (range fun i : Fin p.1 => p.2 i) := by
      filter_upwards [hae] with p hp
      rw [hp]
    exact ⟨(h.integrable_iff.1 h1.1).congr hae',
      (integral_congr_ae hae').symm.trans (h.integral_eq.symm.trans h1.2)⟩

end Bounds

end UniverseBirth
