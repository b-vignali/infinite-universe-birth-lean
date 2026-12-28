/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.ConformalTransfer
public import UniverseBirth.Threshold.ConformalTime
public import UniverseBirth.Threshold.OrderIsomorphism

/-!
# Theorem B (1): conformal coordinates

The birth blur is the sum of an integral on a compact interval of times and of the tail
`∫ ℓ dη` after `t₁`. So the two are finite together, and the statements for `Reg` give those for
expansions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

namespace RConf

open Expansion

variable {E : Expansion} {d : ℕ}

/-- The volume tends to `0` at the beginning. -/
lemma exists_V_lt_one (hE : E.FinitePasts d) {t₁ : ℝ} (h₁ : t₁ ∈ E.I) :
    ∃ s ∈ E.I, s ≤ t₁ ∧ E.V d s < 1 := by
  let S : EReal → Set ℝ := fun r => {t | t ∈ E.I ∧ (t : EReal) ≤ r}
  have hS : ∀ r, MeasurableSet (S r) := fun r =>
    measurableSet_I.inter (measurable_coe_real_ereal measurableSet_Iic)
  have hV : ∀ t : ℝ, E.timeMeas d (S t) = E.V d t := fun t => by
    rw [timeMeas_apply (hS _), V]
    congr 2
    ext u
    change (u ∈ E.I ∧ u ∈ E.I ∧ (u : EReal) ≤ t) ↔ u ∈ E.I ∧ u ≤ t
    rw [EReal.coe_le_coe_iff]; tauto
  have h1 := tendsto_measure_biInter_gt (μ := E.timeMeas d) (s := S) (a := E.tmin)
    (fun r _ => (hS r).nullMeasurableSet) (fun i j _ hij t ht => ⟨ht.1, ht.2.trans hij⟩)
    ⟨t₁, h₁.1, by rw [hV]; exact (V_lt_top hE h₁).ne⟩
  have h2 : ⋂ r > E.tmin, S r = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => ?_
    have h3 : t ∈ E.I := (mem_iInter₂.1 ht t₁ h₁.1).1
    obtain ⟨q, h4, h5⟩ := exists_between h3.1
    exact absurd (mem_iInter₂.1 ht q h4).2 (not_le.2 h5)
  rw [h2, measure_empty] at h1
  have h3 : ∀ᶠ r : EReal in 𝓝[>] E.tmin, r < t₁ := nhdsWithin_le_nhds (gt_mem_nhds h₁.1)
  have : (𝓝[>] E.tmin).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, h₁.1⟩
  obtain ⟨r, h4, h5, h6⟩ := ((h1.eventually (gt_mem_nhds one_pos)).and
    (h3.and self_mem_nhdsWithin)).exists
  obtain ⟨q, h7, h8⟩ := EReal.exists_rat_btwn_of_lt (show E.tmin < r from h6)
  have h9 : ((q : ℝ) : EReal) < t₁ := h8.trans h5
  refine ⟨q, ⟨h7, h9.trans h₁.2⟩, (by exact_mod_cast h9.le), ?_⟩
  rw [← hV]
  have h10 : S (q : ℝ) ⊆ S r := fun t ht => ⟨ht.1, ht.2.trans h8.le⟩
  exact (measure_mono h10).trans_lt h4

/-- The density of the birth blur in proper time. -/
lemma blur_density {t : ℝ} (ht : t ∈ E.I) :
    E.ell d t ^ 2 * (E.a t ^ d / (E.V d t).toReal) = E.v d t / E.a t ^ (d + 2) := by
  have h1 := E.pos t ht.1 ht.2
  rw [ell]
  change (E.v d t / _) ^ 2 * (_ / E.v d t) = _
  rcases eq_or_ne (E.v d t) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp; ring

namespace Start

variable {t₁ C L : ℝ}

/-- The tail of the birth blur, in proper time. -/
lemma tail_eq (h : Start E d t₁ C L) : h.toReg.tail h.toReg.η₁ = ∫⁻ t in E.I ∩ Ici t₁,
    ENNReal.ofReal (E.ell d t ^ 2 * (E.a t ^ d / (E.V d t).toReal)) := by
  have hm : MeasurableSet (E.I ∩ Ici t₁) := measurableSet_I.inter measurableSet_Ici
  have h1 : (fun s => E.eta t₁ s) '' (E.I ∩ Ici t₁) = Ici 0 := by
    ext η
    constructor
    · rintro ⟨s, hs, rfl⟩; exact (h.eta_nonneg_iff hs.1).2 hs.2
    · intro hη
      obtain ⟨t, ht, h2, h3⟩ := h.reach η hη
      exact ⟨t, ⟨ht, h2⟩, h3⟩
  change ∫⁻ η in Ici 0, ENNReal.ofReal (1 / confG E d t₁ η) = _
  rw [← h1, lintegral_eta h.mem hm inter_subset_left]
  refine setLIntegral_congr_fun hm fun t ht => ?_
  have h2 := E.pos t ht.1.1 ht.1.2
  have h3 := h.v_pos ht.1 ht.2
  simp only [blur_density ht.1, h.confG_eta ht.1 ht.2]
  rw [← ENNReal.ofReal_mul (inv_pos.2 h2).le, rate]
  congr 1
  field_simp; ring

/-- **The birth blur and its tail are finite together.** -/
lemma blur_lt_top_iff (h : Start E d t₁ C L) :
    E.blur d < ∞ ↔ h.toReg.tail h.toReg.η₁ < ∞ := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (E.ell d t ^ 2 * (E.a t ^ d / (E.V d t).toReal))
  obtain ⟨s, hs, hs1, hs2⟩ := exists_V_lt_one h.past h.mem
  have hsub : Icc s t₁ ⊆ E.I := I_ordConnected.out hs h.mem
  have hK : ∫⁻ t in Icc s t₁, f t < ∞ := by
    have hc : ContinuousOn (fun t => E.v d t / E.a t ^ (d + 2)) (Icc s t₁) :=
      ContinuousOn.div (fun t ht => (hasDerivAt_v h.past (hsub ht)).continuousAt.continuousWithinAt)
        ((E.lipschitz.continuousOn.mono hsub).pow (d + 2))
        fun t ht => (pow_pos (E.pos t (hsub ht).1 (hsub ht).2) (d + 2)).ne'
    rw [setLIntegral_congr_fun measurableSet_Icc fun t ht =>
      congrArg ENNReal.ofReal (blur_density (d := d) (hsub ht))]
    exact (hc.integrableOn_compact isCompact_Icc).lintegral_lt_top
  have h1 : E.I ∩ Ici t₁ ⊆ {t ∈ E.I | 1 ≤ E.V d t} := fun t ht => ⟨ht.1, by
    have := h.one_le_v ht.1 ht.2
    rw [← ENNReal.ofReal_toReal (V_lt_top h.past ht.1).ne, ENNReal.one_le_ofReal]
    exact this⟩
  have h2 : {t ∈ E.I | 1 ≤ E.V d t} ⊆ Icc s t₁ ∪ (E.I ∩ Ici t₁) := by
    rintro t ⟨ht, h3⟩
    rcases le_total t₁ t with h4 | h4
    · exact Or.inr ⟨ht, h4⟩
    · refine Or.inl ⟨?_, h4⟩
      by_contra h5
      refine absurd (h3.trans ?_) (not_le.2 hs2)
      exact lintegral_mono_set (inter_subset_inter_right _ (Iic_subset_Iic.2 (not_le.1 h5).le))
  rw [h.tail_eq]
  refine ⟨fun h3 => (lintegral_mono_set h1).trans_lt h3, fun h3 => ?_⟩
  exact ((lintegral_mono_set h2).trans (lintegral_union_le _ _ _)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hK, h3⟩)

end Start

/-- A late instant from the hypotheses. -/
lemma exists_start (hR : RegLog) (hd : 1 ≤ d) (hE : E.FinitePasts d) (hreg : E.RegularLate d)
    (hH : ¬ E.Horizon) (hell : EllBounded E d) : ∃ t₁ C L, Start E d t₁ C L := by
  obtain ⟨t₀, h₀, C, hC, h1, hr⟩ := hR d hd E hE hreg
  obtain ⟨t₂, h₂, L, hL⟩ := hell
  have hm : max t₀ t₂ ∈ E.I := by
    rcases max_choice t₀ t₂ with h | h <;> rw [h] <;> assumption
  have hv0 : 0 < E.v d t₀ := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h => ?_
    have h1' : 1 ≤ Real.log (E.v d t₀) := h1
    rw [← h, Real.log_zero] at h1'
    linarith
  refine ⟨max t₀ t₂, C, max L 1, hE, hm, fun η hη => exists_eta hH hm hη,
    h1.trans (Real.log_le_log hv0 (v_mono hE h₀ hm (le_max_left _ _))),
    lt_max_of_lt_right one_pos,
    fun t ht h => (hL t ht ((le_max_right _ _).trans h)).trans (le_max_left _ _),
    fun s hs t ht h hst => hr s hs t ht ((le_max_left _ _).trans h) hst⟩

/-- **Conformal coordinates.** -/
theorem conformal (hR : RegLog) : Conformal.{u} := by
  intro hB hN d hd E hE hreg hH hell Ω _ Pr _ X hX
  obtain ⟨t₁, C, L, h⟩ := exists_start hR hd hE hreg hH hell
  let f := confEmb d h.mem
  have hf : MeasurableEmbedding f := (measurable_conf h.mem).measurableEmbedding f.injective
  have hX' : IsPoissonProcess h.toReg.μ Pr fun ω => f '' X ω :=
    hX.image (measurable_conf h.mem) f.injective fun _ hA => vol_conf h.mem hA
  let e : ∀ ω, X ω ≃ᵐ f '' X ω := fun ω => hf.equivImage (X ω)
  have he : ∀ ω a b, e ω a ≤ e ω b ↔ a ≤ b := fun ω a b => f.le_iff_le
  have he' : ∀ ω a b, (e ω).symm a ≤ (e ω).symm b ↔ a ≤ b := fun ω a b => by
    rw [← he, (e ω).apply_symm_apply, (e ω).apply_symm_apply]
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have ht : h.toReg.tail h.toReg.η₁ = ∞ := by
      by_contra hc
      exact (h.blur_lt_top_iff.2 (lt_top_iff_ne_top.2 hc)).ne hb
    filter_upwards [hN d hd h.toReg ht Ω Pr _ hX'] with ω h1
    rintro ⟨m, hm⟩
    exact h1 ⟨_, isOrderInvariant_map (e ω) (he ω) hm⟩
  · filter_upwards [hB d hd h.toReg (h.blur_lt_top_iff.1 hb) Ω Pr _ hX'] with ω h1
    obtain ⟨m, hm, hm'⟩ := h1
    exact ⟨_, isOrderInvariant_map (e ω).symm (he' ω) hm, isFaithful_map (e ω).symm hm'⟩

end RConf

end UniverseBirth
