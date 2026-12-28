/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.ConformalTime

/-!
# The volume in conformal coordinates

The image of `a^d dt dx` by `(t, x) ↦ (η(t), x)` is the product of a measure on conformal times
and of the volume of space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Expansion

variable {E : Expansion} {d : ℕ}

/-- Conformal time, set to `0` outside of the interval of proper time. -/
noncomputable def etaI (E : Expansion) (t₀ : ℝ) : ℝ → ℝ :=
  open Classical in E.I.piecewise (fun s => E.eta t₀ s) 0

lemma etaI_eq {t₀ t : ℝ} (ht : t ∈ E.I) : E.etaI t₀ t = E.eta t₀ t := by
  classical exact piecewise_eq_of_mem _ _ _ ht

lemma measurable_etaI {t₀ : ℝ} (h₀ : t₀ ∈ E.I) : Measurable (E.etaI t₀) := by
  classical exact (continuousOn_eta h₀).measurable_piecewise continuousOn_const measurableSet_I

/-- The measure `a^d dt` on proper times. -/
noncomputable def timeMeas (E : Expansion) (d : ℕ) : Measure ℝ :=
  (volume.restrict E.I).withDensity fun s => ENNReal.ofReal (E.a s ^ d)

/-- Its image on conformal times. -/
noncomputable def confTime (E : Expansion) (d : ℕ) (t₀ : ℝ) : Measure ℝ :=
  (E.timeMeas d).map (E.etaI t₀)

lemma timeMeas_apply {B : Set ℝ} (hB : MeasurableSet B) :
    E.timeMeas d B = ∫⁻ s in E.I ∩ B, ENNReal.ofReal (E.a s ^ d) := by
  rw [timeMeas, withDensity_apply _ hB, Measure.restrict_restrict hB, inter_comm]

instance : SFinite (E.timeMeas d) := by unfold timeMeas; infer_instance
instance (t₀ : ℝ) : SFinite (E.confTime d t₀) := by unfold confTime; infer_instance

lemma confTime_apply {t₀ : ℝ} (h₀ : t₀ ∈ E.I) {B : Set ℝ} (hB : MeasurableSet B) :
    E.confTime d t₀ B = ∫⁻ s in E.I ∩ E.etaI t₀ ⁻¹' B, ENNReal.ofReal (E.a s ^ d) := by
  rw [confTime, Measure.map_apply (measurable_etaI h₀) hB,
    timeMeas_apply (measurable_etaI h₀ hB)]

/-- Change of variables. -/
lemma lintegral_eta {t₀ : ℝ} (h₀ : t₀ ∈ E.I) {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ E.I)
    (f : ℝ → ℝ≥0∞) : ∫⁻ η in (fun s => E.eta t₀ s) '' A, f η
      = ∫⁻ s in A, ENNReal.ofReal (E.a s)⁻¹ * f (E.eta t₀ s) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hA
    (fun s hs => (hasDerivAt_eta h₀ (hAI hs)).hasDerivWithinAt)
    ((eta_strictMonoOn h₀).injOn.mono hAI)]
  refine setLIntegral_congr_fun hA fun s hs => ?_
  simp only [abs_of_pos (inv_nonneg (hAI hs))]

lemma confTime_ac {t₀ : ℝ} (h₀ : t₀ ∈ E.I) : E.confTime d t₀ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h => ?_
  have hA := measurableSet_I (E := E).inter (measurable_etaI h₀ hB)
  have h1 : ∫⁻ s in E.I ∩ E.etaI t₀ ⁻¹' B, ENNReal.ofReal (E.a s)⁻¹ * 1 = 0 := by
    rw [← lintegral_eta h₀ hA inter_subset_left (fun _ => 1), setLIntegral_one]
    refine measure_mono_null ?_ h
    rintro _ ⟨s, hs, rfl⟩
    have := hs.2
    rwa [mem_preimage, etaI_eq hs.1] at this
  have h2 : volume (E.I ∩ E.etaI t₀ ⁻¹' B) = 0 := by
    have hm : AEMeasurable (fun s => ENNReal.ofReal (E.a s)⁻¹ * 1)
        (volume.restrict (E.I ∩ E.etaI t₀ ⁻¹' B)) :=
      (((continuousOn_inv.mono inter_subset_left).aemeasurable hA).ennreal_ofReal).mul_const _
    refine measure_mono_null (t := {s | ¬ (s ∈ E.I ∩ E.etaI t₀ ⁻¹' B →
      ENNReal.ofReal (E.a s)⁻¹ * 1 = 0)}) (fun s hs h3 => ?_)
      (ae_iff.1 ((setLIntegral_eq_zero_iff' hA hm).1 h1))
    have h4 := h3 hs
    rw [mul_one] at h4
    exact (ENNReal.ofReal_pos.2 (inv_nonneg hs.1)).ne' h4
  rw [confTime_apply h₀ hB]
  exact setLIntegral_measure_zero _ _ h2

namespace Late

variable {t₁ C : ℝ}

/-- The measure on conformal times after `1`. -/
lemma confTime_dens (h : E.Late t₁ C) (hE : E.FinitePasts d) {B : Set ℝ} (hB : MeasurableSet B)
    (hB1 : ∀ η ∈ B, 1 ≤ η) : E.confTime d t₁ B
      = ∫⁻ η in B, ENNReal.ofReal (E.confG d t₁ η * Real.exp (E.confV d t₁ η)) := by
  have h₀ := h.mem t₁ le_rfl
  have hA := measurableSet_I (E := E).inter (measurable_etaI h₀ hB)
  have h1 : (fun s => E.eta t₁ s) '' (E.I ∩ E.etaI t₁ ⁻¹' B) = B := by
    ext η
    constructor
    · rintro ⟨s, hs, rfl⟩
      have := hs.2
      rwa [mem_preimage, etaI_eq hs.1] at this
    · intro hη
      obtain ⟨t, h2, h3⟩ := h.exists_eta (zero_le_one.trans (hB1 η hη))
      refine ⟨t, ⟨h.mem t h2, ?_⟩, h3⟩
      rw [mem_preimage, etaI_eq (h.mem t h2), h3]; exact hη
  rw [confTime_apply h₀ hB]
  conv_rhs => rw [← h1]
  rw [lintegral_eta h₀ hA inter_subset_left]
  refine setLIntegral_congr_fun hA fun s hs => ?_
  have h2 : 1 ≤ E.eta t₁ s := by
    have := hs.2
    rw [mem_preimage, etaI_eq hs.1] at this
    exact hB1 _ this
  have h3 : t₁ ≤ s := h.le_of_eta_le h₀ hs.1 (by simp only [eta, intervalIntegral.integral_same]
                                                 exact zero_le_one.trans h2)
  have h4 := h.a_pos h3
  simp only [h.confG_mul_exp hE h3 h2]
  rw [← ENNReal.ofReal_mul (inv_pos.2 h4).le, pow_succ]
  congr 1
  field_simp

lemma confTime_Iic (h : E.Late t₁ C) (hE : E.FinitePasts d) {η : ℝ} (hη : 1 ≤ η) :
    E.confTime d t₁ (Iic η) = ENNReal.ofReal (Real.exp (E.confV d t₁ η)) := by
  have h₀ := h.mem t₁ le_rfl
  obtain ⟨t, ht, rfl⟩ := h.exists_eta (zero_le_one.trans hη)
  have h1 : E.I ∩ E.etaI t₁ ⁻¹' Iic (E.eta t₁ t) = E.I ∩ Iic t := by
    ext s
    refine and_congr_right fun hs => ?_
    rw [mem_preimage, etaI_eq hs]
    exact (eta_strictMonoOn h₀).le_iff_le hs (h.mem t ht)
  rw [confTime_apply h₀ measurableSet_Iic, h1, h.exp_confV hE ht hη, v,
    ENNReal.ofReal_toReal (V_lt_top hE (h.mem t ht)).ne]
  rfl

end Late

/-! ### Spacetime -/

/-- The volume in conformal coordinates. -/
noncomputable def confVol (E : Expansion) (d : ℕ) (t₀ : ℝ) : Measure (Mink d) :=
  (E.confTime d t₀).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Conformal coordinates. -/
noncomputable def conf (E : Expansion) (d : ℕ) (t₀ : ℝ) (p : E.Spacetime d) : Mink d :=
  (E.eta t₀ p.time, p.position)

@[simp] lemma conf_t (t₀ : ℝ) (p : E.Spacetime d) : (E.conf d t₀ p).t = E.eta t₀ p.time := rfl
@[simp] lemma conf_x (t₀ : ℝ) (p : E.Spacetime d) : (E.conf d t₀ p).x = p.position := rfl

/-- They preserve the order. -/
lemma conf_le_iff {t₀ : ℝ} (h₀ : t₀ ∈ E.I) {p q : E.Spacetime d} :
    E.conf d t₀ p ≤ E.conf d t₀ q ↔ p ≤ q := by
  have h1 := eta_add h₀ p.time_mem q.time_mem
  have h2 : E.eta p.time q.time = E.eta t₀ q.time - E.eta t₀ p.time := by linarith
  rw [Mink.le_def, le_def, conf_t, conf_t, conf_x, conf_x, h2]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have h3 := (norm_nonneg _).trans h
  exact ((eta_strictMonoOn h₀).le_iff_le p.time_mem q.time_mem).1 (sub_nonneg.1 h3)

/-- Conformal coordinates, as an embedding of ordered sets. -/
noncomputable def confEmb (d : ℕ) {t₀ : ℝ} (h₀ : t₀ ∈ E.I) : E.Spacetime d ↪o Mink d :=
  OrderEmbedding.ofMapLEIff (E.conf d t₀) fun _ _ => conf_le_iff h₀

lemma measurable_conf {t₀ : ℝ} (h₀ : t₀ ∈ E.I) : Measurable (E.conf d t₀) :=
  (measurable_eta h₀).prodMk measurable_position

/-- **The volume, transported.** -/
lemma vol_conf {t₀ : ℝ} (h₀ : t₀ ∈ E.I) {A : Set (Mink d)} (hA : MeasurableSet A) :
    E.vol d (E.conf d t₀ ⁻¹' A) = E.confVol d t₀ A := by
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := Prod.map (E.etaI t₀) id
  have hF : Measurable F := (measurable_etaI h₀).prodMap measurable_id
  have h1 : E.confVol d t₀ = ((E.timeMeas d).prod volume).map F := by
    have := Measure.map_prod_map (E.timeMeas d) (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (measurable_etaI h₀) measurable_id
    rw [Measure.map_id] at this
    exact this
  have hA' : MeasurableSet (F ⁻¹' A) := hF hA
  have h2 : (E.timeMeas d).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
      = (volume.restrict (E.I ×ˢ univ)).withDensity fun p => ENNReal.ofReal (E.a p.1 ^ d) := by
    rw [timeMeas, prod_withDensity_left₀ measurable_pow_a, Measure.volume_eq_prod,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have h3 : Subtype.val '' (E.conf d t₀ ⁻¹' A) = F ⁻¹' A ∩ (E.I ×ˢ univ) := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨p, hp, h4⟩
      have ht : t ∈ E.I := by have := p.2; rw [h4] at this; exact this
      have h5 : p = ⟨(t, x), ht⟩ := Subtype.ext h4
      subst h5
      refine ⟨?_, ht, trivial⟩
      change (E.etaI t₀ t, x) ∈ A
      rw [etaI_eq ht]; exact hp
    · rintro ⟨h4, h5, -⟩
      refine ⟨⟨(t, x), h5⟩, ?_, rfl⟩
      change (E.etaI t₀ t, x) ∈ A at h4
      rw [etaI_eq h5] at h4; exact h4
  rw [h1]
  refine Eq.trans ?_ (Measure.map_apply hF hA).symm
  rw [h2, withDensity_apply _ hA', Measure.restrict_restrict hA']
  unfold vol
  refine ((E.measurableEmbedding_val d).comap_apply _ _).trans ?_
  refine (congrArg _ h3).trans ?_
  rw [withDensity_apply _ (hA'.inter (measurableSet_I.prod MeasurableSet.univ))]

/-- The volume is homogeneous in space. -/
lemma confVol_trans {t₀ : ℝ} (y : EuclideanSpace ℝ (Fin d)) {S : Set (Mink d)}
    (hS : MeasurableSet S) :
    E.confVol d t₀ {z | ((z.t, z.x + y) : Mink d) ∈ S} = E.confVol d t₀ S := by
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := Prod.map id (· + y)
  have h1 : MeasurePreserving G ((E.confTime d t₀).prod volume) ((E.confTime d t₀).prod volume) :=
    (MeasurePreserving.id _).prod (measurePreserving_add_right volume y)
  have hS' : MeasurableSet (α := ℝ × EuclideanSpace ℝ (Fin d)) S := hS
  exact h1.measure_preimage hS'.nullMeasurableSet

/-- Pasts have finite volume. -/
lemma Late.confVol_past {t₁ C : ℝ} (h : E.Late t₁ C) (hE : E.FinitePasts d) (z : Mink d) :
    E.confVol d t₁ (Iic z) < ∞ := by
  have h₀ := h.mem t₁ le_rfl
  have hm : MeasurableSet (Iic z) :=
    (measurable_id.prodMk measurable_const) Mink.measurableSet_le'
  rw [← vol_conf h₀ hm]
  by_cases hz : ∃ t ∈ E.I, E.eta t₁ t = z.t
  · obtain ⟨t, ht, hz⟩ := hz
    let p : E.Spacetime d := ⟨(t, z.x), ht⟩
    have hp : E.conf d t₁ p = z := Mink.ext hz rfl
    have h1 : E.conf d t₁ ⁻¹' Iic z = Iic p := by
      ext q
      rw [mem_preimage, ← hp]
      exact conf_le_iff h₀
    rw [h1]; exact hE p
  · have h1 : E.conf d t₁ ⁻¹' Iic z = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => hz ?_
      have h2 : ‖z.x - (E.conf d t₁ p).x‖ ≤ z.t - (E.conf d t₁ p).t := hp
      have h3 : E.eta t₁ p.time ≤ z.t := by
        have := (norm_nonneg _).trans h2
        rw [conf_t] at this; linarith
      obtain ⟨t, ht, h4⟩ := h.exists_eta (le_max_right z.t 0)
      have htI := h.mem t ht
      have h5 : E.eta t₁ p.time ≤ E.eta t₁ t := by rw [h4]; exact h3.trans (le_max_left _ _)
      have h6 := h.le_of_eta_le p.time_mem htI h5
      obtain ⟨u, hu, h7⟩ := intermediate_value_Icc h6
        ((continuousOn_eta h₀).mono (I_ordConnected.out p.time_mem htI))
        ⟨h3, by rw [h4]; exact le_max_left _ _⟩
      exact ⟨u, I_ordConnected.out p.time_mem htI hu, h7⟩
    rw [h1, measure_empty]; exact ENNReal.zero_lt_top

/-- **The expansion in conformal coordinates**, when `ℓ ≤ L` at late times. -/
noncomputable def toUni (E : Expansion) (d : ℕ) {t₁ C L : ℝ} (h : E.Late t₁ C)
    (hE : E.FinitePasts d) (hL : 0 < L) (hell : ∀ t, t₁ ≤ t → E.ell d t ≤ L) : Uni d where
  μ := E.confVol d t₁
  v := E.confV d t₁
  g := E.confG d t₁
  g₀ := 1 / L
  g₁ := Real.exp C ^ (d + 1)
  Lg := Real.exp C ^ (d + 1) * ((d + 1) * C + Real.exp C ^ (d + 1))
  η₁ := 1
  g₀_pos := by positivity
  g_ge η := by
    obtain ⟨a1, -, a3⟩ := h.ofEta_max η
    have h1 := hell _ a1
    have h2 := pow_pos (h.a_pos a1) (d + 1)
    have h3 := h.v_pos hE a1 a3
    rw [ell, div_le_iff₀ h2] at h1
    rw [confG, rate, div_le_div_iff₀ hL h3]
    change E.v d _ ≤ _ at h1
    linarith
  g_le η := h.rate_le hE (h.ofEta_max η).1 (h.ofEta_max η).2.2
  g_lip := h.confG_lip hE
  deriv_v := h.hasDerivAt_confV hE
  dens S hS hS1 := by
    let ρ : ℝ → ℝ≥0∞ := fun η => ENNReal.ofReal (E.confG d t₁ η * Real.exp (E.confV d t₁ η))
    have hv : Continuous (E.confV d t₁) :=
      continuous_iff_continuousAt.2 fun η => (h.hasDerivAt_confV hE η).continuousAt
    have hρ : Measurable ρ :=
      ((h.continuous_confG hE).mul (Real.continuous_exp.comp hv)).measurable.ennreal_ofReal
    have h1 : (E.confTime d t₁).restrict (Ici 1) = (volume.restrict (Ici 1)).withDensity ρ := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.restrict_apply hB, withDensity_apply _ hB, Measure.restrict_restrict hB]
      exact h.confTime_dens hE (hB.inter measurableSet_Ici) fun η hη => hη.2
    have h2 : (E.confVol d t₁).restrict (Ici 1 ×ˢ univ)
        = (volume.restrict (Ici 1 ×ˢ univ)).withDensity fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          ρ z.1 := by
      have h3 := prod_withDensity_left₀ (μ := volume.restrict (Ici (1 : ℝ)))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hρ.aemeasurable
      rw [← h1] at h3
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, ← h3]
      have h4 := Measure.prod_restrict (μ := E.confTime d t₁)
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Ici 1) univ
      rw [Measure.restrict_univ] at h4
      exact h4.symm
    have hsub : S ∩ (Ici 1 ×ˢ univ : Set (ℝ × EuclideanSpace ℝ (Fin d))) = S :=
      inter_eq_left.2 fun z hz => ⟨hS1 z hz, trivial⟩
    have h5 := congrArg (fun m : Measure (ℝ × EuclideanSpace ℝ (Fin d)) => m S) h2
    have e1 : (E.confVol d t₁).restrict (Ici 1 ×ˢ univ) S = E.confVol d t₁ S := by
      refine (Measure.restrict_apply hS).trans ?_
      rw [hsub]
    have hS' : MeasurableSet (α := ℝ × EuclideanSpace ℝ (Fin d)) S := hS
    refine e1.symm.trans (h5.trans ?_)
    rw [withDensity_apply _ hS', Measure.restrict_restrict hS']
    exact congrArg (fun T : Set (ℝ × EuclideanSpace ℝ (Fin d)) => ∫⁻ z in T, ρ z.1) hsub
  vol η hη Q _ := by
    rw [← h.confTime_Iic hE hη]
    exact Measure.prod_prod (μ := E.confTime d t₁) (ν := volume) (Iic η) Q
  trans y _ hS := confVol_trans y hS
  past := h.confVol_past hE
  ac := (confTime_ac (h.mem t₁ le_rfl)).prod Measure.AbsolutelyContinuous.rfl

end Expansion

end UniverseBirth
