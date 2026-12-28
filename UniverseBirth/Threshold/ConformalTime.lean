/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.ConformalVolume
public import UniverseBirth.Threshold.Outline

/-!
# Conformal time of a regular expansion without a horizon

Same construction as in `NoFirstEvent/ConformalTime.lean`, without a bound on `a'`: only the continuity of the growth rate
`1 / ℓ = a^{d+1} / V` is used. The conformal time is `0` at the instant `t₁`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace RConf

open Expansion

variable {E : Expansion} {d : ℕ}

/-- Without a horizon all conformal times after a given one are reached. -/
lemma exists_eta (hH : ¬ E.Horizon) {t₁ : ℝ} (h₁ : t₁ ∈ E.I) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t ∈ E.I, t₁ ≤ t ∧ E.eta t₁ t = R := by
  have key : ∃ t ∈ E.I, t₁ ≤ t ∧ R ≤ E.eta t₁ t := by
    by_contra hc
    push Not at hc
    refine hH ⟨t₁, h₁, ?_⟩
    obtain ⟨T, hT1, hT2, hT3⟩ := E.exists_times
    have hU : E.I ∩ Ici t₁ = ⋃ n, Icc t₁ (T n) := by
      ext u
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨n, hn⟩ := hT3 u h1
        exact mem_iUnion.2 ⟨n, h2, hn.le⟩
      · intro hu
        obtain ⟨n, hn⟩ := mem_iUnion.1 hu
        exact ⟨I_ordConnected.out h₁ (hT2 n) hn, hn.1⟩
    have hm : MeasurableSet (E.I ∩ Ici t₁) := measurableSet_I.inter measurableSet_Ici
    refine ⟨(continuousOn_inv.mono inter_subset_left).aestronglyMeasurable hm, ?_⟩
    have hdir : Directed (· ⊆ ·) fun n => Icc t₁ (T n) :=
      Monotone.directed_le fun m n hmn => Icc_subset_Icc_right (hT1 hmn)
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := R))
    rw [hU, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun n => ?_
    rcases lt_or_ge (T n) t₁ with h | h
    · rw [Icc_eq_empty (not_le.2 h), setLIntegral_empty]; exact zero_le
    have h1 := (intervalIntegrable_inv h₁ (hT2 n)).1
    have h2 : ∀ u ∈ Ioc t₁ (T n), 0 ≤ (E.a u)⁻¹ := fun u hu =>
      (inv_nonneg (I_ordConnected.out h₁ (hT2 n) (Ioc_subset_Icc_self hu))).le
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
    have h3 : ∫⁻ u in Ioc t₁ (T n), ‖(E.a u)⁻¹‖ₑ
        = ∫⁻ u in Ioc t₁ (T n), ENNReal.ofReal (E.a u)⁻¹ :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu => Real.eNorm_of_nonneg (h2 u hu)
    rw [h3, ← ofReal_integral_eq_lintegral_ofReal h1
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall h2)),
      ← intervalIntegral.integral_of_le h]
    exact ENNReal.ofReal_le_ofReal (hc _ (hT2 n) h).le
  obtain ⟨t, ht, h1, h2⟩ := key
  obtain ⟨u, hu, h3⟩ := exists_eta_eq h₁ ht h1 hR h2
  exact ⟨u, I_ordConnected.out h₁ ht hu, hu.1, h3⟩

/-- The time is a continuous function of the conformal time. -/
lemma continuousAt_ofEta {t₁ t : ℝ} (h₁ : t₁ ∈ E.I) (ht : t ∈ E.I) :
    ContinuousAt (E.ofEta t₁) (E.eta t₁ t) := by
  have hs : HasStrictDerivAt (fun s => E.eta t₁ s) (E.a t)⁻¹ t :=
    intervalIntegral.integral_hasStrictDerivAt_right (intervalIntegrable_inv h₁ ht)
      (continuousOn_inv.stronglyMeasurableAtFilter isOpen_I t ht)
      (continuousOn_inv.continuousAt (isOpen_I.mem_nhds ht))
  have hI := isOpen_I.mem_nhds ht
  have hJ : (fun s => E.eta t₁ s) '' E.I ∈ 𝓝 (E.eta t₁ t) := by
    rw [← hs.map_nhds_eq (inv_nonneg ht).ne']; exact image_mem_map hI
  refine StrictMonoOn.continuousAt_of_image_mem_nhds (s := (fun s => E.eta t₁ s) '' E.I) ?_ hJ ?_
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩ h
    simp only [ofEta_eta h₁ hs, ofEta_eta h₁ hu]
    exact ((eta_strictMonoOn h₁).lt_iff_lt hs hu).1 h
  · rw [ofEta_eta h₁ ht, image_image]
    refine mem_of_superset hI fun s hs => ⟨s, hs, ofEta_eta h₁ hs⟩

/-- The instant `t₁` is late: every conformal time after it is reached, the volume is at least `e`,
`ℓ` is at most `L` and `log ℓ` is regular. -/
structure Start (E : Expansion) (d : ℕ) (t₁ C L : ℝ) : Prop where
  past : E.FinitePasts d
  mem : t₁ ∈ E.I
  reach : ∀ η, 0 ≤ η → ∃ t ∈ E.I, t₁ ≤ t ∧ E.eta t₁ t = η
  one_le : 1 ≤ Real.log (E.v d t₁)
  L_pos : 0 < L
  ell_le : ∀ t ∈ E.I, t₁ ≤ t → E.ell d t ≤ L
  regular : ∀ s ∈ E.I, ∀ t ∈ E.I, t₁ ≤ s → s ≤ t → |Real.log (E.ell d t) - Real.log (E.ell d s)| ≤
    C * (Real.log (Real.log (E.v d t)) - Real.log (Real.log (E.v d s)))

/-- The growth rate as a function of the conformal time, constant before `0`. -/
noncomputable def confG (E : Expansion) (d : ℕ) (t₁ η : ℝ) : ℝ := E.rate d (E.ofEta t₁ (max η 0))

/-- `log V` as a function of the conformal time, affine before `0`. -/
noncomputable def confV (E : Expansion) (d : ℕ) (t₁ η : ℝ) : ℝ :=
  Real.log (E.v d t₁) + ∫ u in (0 : ℝ)..η, confG E d t₁ u

namespace Start

variable {t₁ C L : ℝ}

lemma one_le_v (h : Start E d t₁ C L) {t : ℝ} (ht : t ∈ E.I) (h1 : t₁ ≤ t) : 1 ≤ E.v d t := by
  have h2 := h.one_le
  have h3 : (0 : ℝ) ≤ E.v d t₁ := ENNReal.toReal_nonneg
  have h4 : 1 ≤ E.v d t₁ := by
    by_contra hc
    linarith [Real.log_nonpos h3 (not_le.1 hc).le]
  exact h4.trans (v_mono h.past h.mem ht h1)

lemma v_pos (h : Start E d t₁ C L) {t : ℝ} (ht : t ∈ E.I) (h1 : t₁ ≤ t) : 0 < E.v d t :=
  one_pos.trans_le (h.one_le_v ht h1)

lemma eta_nonneg_iff (h : Start E d t₁ C L) {t : ℝ} (ht : t ∈ E.I) : 0 ≤ E.eta t₁ t ↔ t₁ ≤ t := by
  have h1 := (eta_strictMonoOn h.mem).le_iff_le h.mem ht
  simp only [show E.eta t₁ t₁ = 0 from intervalIntegral.integral_same] at h1
  exact h1

lemma rate_pos (h : Start E d t₁ C L) {t : ℝ} (ht : t ∈ E.I) (h1 : t₁ ≤ t) : 0 < E.rate d t :=
  div_pos (pow_pos (E.pos t ht.1 ht.2) _) (h.v_pos ht h1)

lemma rate_eq (t : ℝ) : E.rate d t = (E.ell d t)⁻¹ := by
  rw [rate, ell, inv_div]; rfl

lemma confG_eta (h : Start E d t₁ C L) {t : ℝ} (ht : t ∈ E.I) (h1 : t₁ ≤ t) :
    confG E d t₁ (E.eta t₁ t) = E.rate d t := by
  rw [confG, max_eq_left ((h.eta_nonneg_iff ht).2 h1), ofEta_eta h.mem ht]

lemma g_ge (h : Start E d t₁ C L) (η : ℝ) : 1 / L ≤ confG E d t₁ η := by
  obtain ⟨t, ht, h1, h2⟩ := h.reach _ (le_max_right η 0)
  have h3 := h.rate_pos ht h1
  rw [confG, ← h2, ofEta_eta h.mem ht]
  rw [rate_eq] at h3 ⊢
  rw [one_div]
  exact inv_anti₀ (inv_pos.1 h3) (h.ell_le t ht h1)

lemma continuous_confG (h : Start E d t₁ C L) : Continuous (confG E d t₁) := by
  refine continuous_iff_continuousAt.2 fun η => ?_
  obtain ⟨t, ht, h1, h2⟩ := h.reach _ (le_max_right η 0)
  have hr : ContinuousAt (E.rate d) t :=
    (((E.lipschitz.continuousOn.continuousAt (isOpen_I.mem_nhds ht)).pow (d + 1))).div
      (hasDerivAt_v h.past ht).continuousAt (h.v_pos ht h1).ne'
  have ho := continuousAt_ofEta h.mem ht
  rw [← ofEta_eta h.mem ht] at hr
  have h3 : ContinuousAt (fun η => E.rate d (E.ofEta t₁ η)) (max η 0) := by
    rw [← h2]; exact ContinuousAt.comp (f := E.ofEta t₁) hr ho
  exact ContinuousAt.comp (f := fun η : ℝ => max η 0) h3
    (continuous_id.max continuous_const).continuousAt

lemma hasDerivAt_confV (h : Start E d t₁ C L) (η : ℝ) :
    HasDerivAt (confV E d t₁) (confG E d t₁ η) η :=
  (h.continuous_confG.integral_hasStrictDerivAt 0 η).hasDerivAt.const_add _

lemma confV_zero : confV E d t₁ 0 = Real.log (E.v d t₁) := by
  rw [confV, intervalIntegral.integral_same, add_zero]

/-- `v` is the logarithm of the volume. -/
lemma confV_eta (h : Start E d t₁ C L) {t : ℝ} (ht : t ∈ E.I) (h1 : t₁ ≤ t) :
    confV E d t₁ (E.eta t₁ t) = Real.log (E.v d t) := by
  have hd : ∀ u ∈ Icc t₁ t, HasDerivAt
      (fun u => confV E d t₁ (E.eta t₁ u) - Real.log (E.v d u)) 0 u := fun u hu => by
    have huI := I_ordConnected.out h.mem ht hu
    have h3 := (h.hasDerivAt_confV (E.eta t₁ u)).comp u (hasDerivAt_eta h.mem huI)
    have h4 := h3.sub ((hasDerivAt_v h.past huI).log (h.v_pos huI hu.1).ne')
    have h7 := E.pos u huI.1 huI.2
    have h8 : confG E d t₁ (E.eta t₁ u) * (E.a u)⁻¹ - E.a u ^ d / E.v d u = 0 := by
      rw [h.confG_eta huI hu.1, rate, pow_succ]; field_simp; ring
    rw [h8] at h4
    exact h4
  have h5 := constant_of_has_deriv_right_zero
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) t ⟨h1, le_rfl⟩
  have h6 : E.eta t₁ t₁ = 0 := intervalIntegral.integral_same
  simp only [h6, confV_zero, sub_self] at h5
  exact sub_eq_zero.1 h5

lemma exp_confV (h : Start E d t₁ C L) {t : ℝ} (ht : t ∈ E.I) (h1 : t₁ ≤ t) :
    Real.exp (confV E d t₁ (E.eta t₁ t)) = E.v d t := by
  rw [h.confV_eta ht h1, Real.exp_log (h.v_pos ht h1)]

lemma confG_mul_exp (h : Start E d t₁ C L) {t : ℝ} (ht : t ∈ E.I) (h1 : t₁ ≤ t) :
    confG E d t₁ (E.eta t₁ t) * Real.exp (confV E d t₁ (E.eta t₁ t)) = E.a t ^ (d + 1) := by
  rw [h.exp_confV ht h1, h.confG_eta ht h1, rate, div_mul_cancel₀ _ (h.v_pos ht h1).ne']

lemma regular_confG (h : Start E d t₁ C L) {η η' : ℝ} (h0 : 0 ≤ η) (hη : η ≤ η') :
    |Real.log (confG E d t₁ η') - Real.log (confG E d t₁ η)|
      ≤ C * (Real.log (confV E d t₁ η') - Real.log (confV E d t₁ η)) := by
  obtain ⟨s, hs, hs1, rfl⟩ := h.reach η h0
  obtain ⟨t, ht, ht1, rfl⟩ := h.reach η' (h0.trans hη)
  have hst := ((eta_strictMonoOn h.mem).le_iff_le hs ht).1 hη
  rw [h.confG_eta hs hs1, h.confG_eta ht ht1, h.confV_eta hs hs1, h.confV_eta ht ht1, rate_eq,
    rate_eq, Real.log_inv, Real.log_inv, neg_sub_neg, abs_sub_comm]
  exact h.regular s hs t ht hs1 hst

/-! ### The volume -/

/-- Times after `t₁` and conformal times after `0`. -/
lemma image_eta (h : Start E d t₁ C L) {B : Set ℝ} (hB : ∀ η ∈ B, 0 ≤ η) :
    (fun s => E.eta t₁ s) '' (E.I ∩ E.etaI t₁ ⁻¹' B) = B := by
  ext η
  constructor
  · rintro ⟨s, hs, rfl⟩
    have := hs.2
    rwa [mem_preimage, etaI_eq hs.1] at this
  · intro hη
    obtain ⟨t, h2, -, h3⟩ := h.reach η (hB η hη)
    refine ⟨t, ⟨h2, ?_⟩, h3⟩
    rw [mem_preimage, etaI_eq h2, h3]; exact hη

lemma confTime_dens (h : Start E d t₁ C L) {B : Set ℝ} (hB : MeasurableSet B)
    (hB1 : ∀ η ∈ B, 0 ≤ η) : E.confTime d t₁ B
      = ∫⁻ η in B, ENNReal.ofReal (confG E d t₁ η * Real.exp (confV E d t₁ η)) := by
  have hA := measurableSet_I (E := E).inter (measurable_etaI h.mem hB)
  rw [confTime_apply h.mem hB]
  conv_rhs => rw [← h.image_eta hB1]
  rw [lintegral_eta h.mem hA inter_subset_left]
  refine setLIntegral_congr_fun hA fun s hs => ?_
  have h2 : 0 ≤ E.eta t₁ s := by
    have := hs.2
    rw [mem_preimage, etaI_eq hs.1] at this
    exact hB1 _ this
  have h4 := E.pos s hs.1.1 hs.1.2
  simp only [h.confG_mul_exp hs.1 ((h.eta_nonneg_iff hs.1).1 h2)]
  rw [← ENNReal.ofReal_mul (inv_pos.2 h4).le, pow_succ]
  congr 1
  field_simp

lemma confTime_Iic (h : Start E d t₁ C L) {η : ℝ} (hη : 0 ≤ η) :
    E.confTime d t₁ (Iic η) = ENNReal.ofReal (Real.exp (confV E d t₁ η)) := by
  obtain ⟨t, ht, h1, rfl⟩ := h.reach η hη
  have h2 : E.I ∩ E.etaI t₁ ⁻¹' Iic (E.eta t₁ t) = E.I ∩ Iic t := by
    ext s
    refine and_congr_right fun hs => ?_
    rw [mem_preimage, etaI_eq hs]
    exact (eta_strictMonoOn h.mem).le_iff_le hs ht
  rw [confTime_apply h.mem measurableSet_Iic, h2, h.exp_confV ht h1, v,
    ENNReal.ofReal_toReal (V_lt_top h.past ht).ne]
  rfl

/-- Pasts have finite volume. -/
lemma confVol_past (h : Start E d t₁ C L) (z : Mink d) : E.confVol d t₁ (Iic z) < ∞ := by
  have hm : MeasurableSet (Iic z) :=
    (measurable_id.prodMk measurable_const) Mink.measurableSet_le'
  rw [← vol_conf h.mem hm]
  by_cases hz : ∃ t ∈ E.I, E.eta t₁ t = z.t
  · obtain ⟨t, ht, hz⟩ := hz
    let p : E.Spacetime d := ⟨(t, z.x), ht⟩
    have hp : E.conf d t₁ p = z := Mink.ext hz rfl
    have h1 : E.conf d t₁ ⁻¹' Iic z = Iic p := by
      ext q
      rw [mem_preimage, ← hp]
      exact conf_le_iff h.mem
    rw [h1]; exact h.past p
  · have h1 : E.conf d t₁ ⁻¹' Iic z = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => hz ?_
      have h2 : ‖z.x - (E.conf d t₁ p).x‖ ≤ z.t - (E.conf d t₁ p).t := hp
      have h3 : E.eta t₁ p.time ≤ z.t := by
        have := (norm_nonneg _).trans h2
        rw [conf_t] at this; linarith
      obtain ⟨t, htI, -, h4⟩ := h.reach _ (le_max_right z.t 0)
      have h5 : E.eta t₁ p.time ≤ E.eta t₁ t := by rw [h4]; exact h3.trans (le_max_left _ _)
      have h6 := ((eta_strictMonoOn h.mem).le_iff_le p.time_mem htI).1 h5
      obtain ⟨u, hu, h7⟩ := intermediate_value_Icc h6
        ((continuousOn_eta h.mem).mono (I_ordConnected.out p.time_mem htI))
        ⟨h3, by rw [h4]; exact le_max_left _ _⟩
      exact ⟨u, I_ordConnected.out p.time_mem htI hu, h7⟩
    rw [h1, measure_empty]; exact ENNReal.zero_lt_top

/-- **The expansion in conformal coordinates.** -/
noncomputable def toReg (h : Start E d t₁ C L) : Reg d where
  μ := E.confVol d t₁
  v := confV E d t₁
  g := confG E d t₁
  g₀ := 1 / L
  C₀ := C
  η₁ := 0
  g₀_pos := one_div_pos.2 h.L_pos
  g_ge := h.g_ge
  deriv_v := h.hasDerivAt_confV
  one_le_v := by rw [confV_zero]; exact h.one_le
  regular _ _ := h.regular_confG
  dens S hS hS1 := by
    let ρ : ℝ → ℝ≥0∞ := fun η => ENNReal.ofReal (confG E d t₁ η * Real.exp (confV E d t₁ η))
    have hv : Continuous (confV E d t₁) :=
      continuous_iff_continuousAt.2 fun η => (h.hasDerivAt_confV η).continuousAt
    have hρ : Measurable ρ :=
      (h.continuous_confG.mul (Real.continuous_exp.comp hv)).measurable.ennreal_ofReal
    have h1 : (E.confTime d t₁).restrict (Ici 0) = (volume.restrict (Ici 0)).withDensity ρ := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.restrict_apply hB, withDensity_apply _ hB, Measure.restrict_restrict hB]
      exact h.confTime_dens (hB.inter measurableSet_Ici) fun η hη => hη.2
    have h2 : (E.confVol d t₁).restrict (Ici 0 ×ˢ univ)
        = (volume.restrict (Ici 0 ×ˢ univ)).withDensity fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          ρ z.1 := by
      have h3 := prod_withDensity_left₀ (μ := volume.restrict (Ici (0 : ℝ)))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hρ.aemeasurable
      rw [← h1] at h3
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, ← h3]
      have h4 := Measure.prod_restrict (μ := E.confTime d t₁)
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Ici 0) univ
      rw [Measure.restrict_univ] at h4
      exact h4.symm
    have hsub : S ∩ (Ici 0 ×ˢ univ : Set (ℝ × EuclideanSpace ℝ (Fin d))) = S :=
      inter_eq_left.2 fun z hz => ⟨hS1 z hz, trivial⟩
    have h5 := congrArg (fun m : Measure (ℝ × EuclideanSpace ℝ (Fin d)) => m S) h2
    have e1 : (E.confVol d t₁).restrict (Ici 0 ×ˢ univ) S = E.confVol d t₁ S := by
      refine (Measure.restrict_apply hS).trans ?_
      rw [hsub]
    have hS' : MeasurableSet (α := ℝ × EuclideanSpace ℝ (Fin d)) S := hS
    refine e1.symm.trans (h5.trans ?_)
    rw [withDensity_apply _ hS', Measure.restrict_restrict hS']
    exact congrArg (fun T : Set (ℝ × EuclideanSpace ℝ (Fin d)) => ∫⁻ z in T, ρ z.1) hsub
  vol η hη Q _ := by
    rw [← h.confTime_Iic hη]
    exact Measure.prod_prod (μ := E.confTime d t₁) (ν := volume) (Iic η) Q
  trans y _ hS := confVol_trans y hS
  past := h.confVol_past
  ac := (confTime_ac h.mem).prod Measure.AbsolutelyContinuous.rfl

end Start

end RConf

end UniverseBirth
