/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Horizon.TheoremB2

/-!
# Expansions with bounded derivative

If `|a'| ≤ C` at late times, then `|log a(t) - log a(s)| ≤ C (η(t) - η(s))`, conformal time is
unbounded, and the volume `V` grows by at most a constant factor in a bounded conformal time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Expansion

variable {E : Expansion} {d : ℕ}

/-- `V`, as a real number. -/
noncomputable def v (E : Expansion) (d : ℕ) (t : ℝ) : ℝ := (E.V d t).toReal

lemma measurable_pow_a : AEMeasurable (fun s => ENNReal.ofReal (E.a s ^ d)) (volume.restrict E.I) :=
  ((E.lipschitz.continuousOn.pow d).aemeasurable measurableSet_I).ennreal_ofReal

lemma intervalIntegrable_pow {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (n : ℕ) :
    IntervalIntegrable (fun u => E.a u ^ n) volume s t :=
  ((E.lipschitz.continuousOn.mono (I_ordConnected.uIcc_subset hs ht)).pow n).intervalIntegrable

lemma V_add {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t) :
    E.V d t = E.V d s + ENNReal.ofReal (∫ u in s..t, E.a u ^ d) := by
  have h1 : E.I ∩ Iic t = (E.I ∩ Iic s) ∪ Ioc s t := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt u s with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h1, h2.trans hst⟩
      · exact ⟨I_ordConnected.out hs ht (Ioc_subset_Icc_self h), h.2⟩
  have h2 : Disjoint (E.I ∩ Iic s) (Ioc s t) :=
    Set.disjoint_left.2 fun u hu hu' => absurd hu.2 (not_le.2 hu'.1)
  rw [V, h1, lintegral_union measurableSet_Ioc h2, V, intervalIntegral.integral_of_le hst,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_pow hs ht d).1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
  have := I_ordConnected.out hs ht (Ioc_subset_Icc_self hu)
  exact (pow_pos (E.pos u this.1 this.2) d).le

lemma v_sub (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t) :
    E.v d t - E.v d s = ∫ u in s..t, E.a u ^ d := by
  have h0 : 0 ≤ ∫ u in s..t, E.a u ^ d := intervalIntegral.integral_nonneg hst fun u hu => by
    have := I_ordConnected.out hs ht hu
    exact (pow_pos (E.pos u this.1 this.2) d).le
  rw [v, v, V_add hs ht hst, ENNReal.toReal_add (V_lt_top hE hs).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h0]
  ring

lemma v_mono (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t) :
    E.v d s ≤ E.v d t := by
  have h0 : 0 ≤ ∫ u in s..t, E.a u ^ d := intervalIntegral.integral_nonneg hst fun u hu => by
    have := I_ordConnected.out hs ht hu
    exact (pow_pos (E.pos u this.1 this.2) d).le
  linarith [v_sub hE hs ht hst]

lemma slab_Ioc (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t) :
    (∫⁻ u in E.I ∩ Ioc s t, ENNReal.ofReal (E.a u ^ d)) = ENNReal.ofReal (E.v d t - E.v d s) := by
  rw [v_sub hE hs ht hst, inter_eq_right.2 (Ioc_subset_Icc_self.trans (I_ordConnected.out hs ht)),
    intervalIntegral.integral_of_le hst,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_pow hs ht d).1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
  have := I_ordConnected.out hs ht (Ioc_subset_Icc_self hu)
  exact (pow_pos (E.pos u this.1 this.2) d).le

/-- Comparison of `∫ a^d dt` with conformal time, if `a ≤ M`. -/
lemma integral_pow_le {s t M : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t)
    (hM : ∀ u ∈ Icc s t, E.a u ≤ M) : ∫ u in s..t, E.a u ^ d ≤ M ^ (d + 1) * E.eta s t := by
  rw [eta, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hst (intervalIntegrable_pow hs ht d)
    ((intervalIntegrable_inv hs ht).const_mul _) fun u hu => ?_
  have h1 := I_ordConnected.out hs ht hu
  have h2 := E.pos u h1.1 h1.2
  rw [← div_eq_mul_inv, le_div_iff₀ h2, ← pow_succ]
  exact pow_le_pow_left₀ h2.le (hM u hu) _

lemma le_integral_pow {s t M : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t) (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ Icc s t, M ≤ E.a u) : M ^ (d + 1) * E.eta s t ≤ ∫ u in s..t, E.a u ^ d := by
  rw [eta, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hst ((intervalIntegrable_inv hs ht).const_mul _)
    (intervalIntegrable_pow hs ht d) fun u hu => ?_
  have h1 := I_ordConnected.out hs ht hu
  have h2 := E.pos u h1.1 h1.2
  rw [← div_eq_mul_inv, div_le_iff₀ h2, ← pow_succ]
  exact pow_le_pow_left₀ hM0 (hM u hu) _

lemma eta_mono {r s t u : ℝ} (hr : r ∈ E.I) (hs : s ∈ E.I) (ht : t ∈ E.I) (hu : u ∈ E.I)
    (hrs : r ≤ s) (htu : t ≤ u) : E.eta s t ≤ E.eta r u := by
  have h1 := eta_add hr hs hu
  have h2 := eta_add hs ht hu
  have h3 := eta_nonneg hr hs hrs
  have h4 := eta_nonneg ht hu htu
  linarith

lemma continuousOn_eta {t₀ : ℝ} (h₀ : t₀ ∈ E.I) : ContinuousOn (fun t => E.eta t₀ t) E.I := by
  have hop : IsOpen E.I :=
    (isOpen_Ioo (a := E.tmin) (b := E.tmax)).preimage continuous_coe_real_ereal
  intro t ht
  have := intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv h₀ ht)
    (continuousOn_inv.stronglyMeasurableAtFilter hop t ht)
    (continuousOn_inv.continuousAt (hop.mem_nhds ht))
  exact this.continuousAt.continuousWithinAt

/-- An intermediate instant. -/
lemma exists_eta_eq {s t R : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t) (h0 : 0 ≤ R)
    (hR : R ≤ E.eta s t) : ∃ u ∈ Icc s t, E.eta s u = R := by
  have h1 := (continuousOn_eta hs).mono (I_ordConnected.out hs ht)
  have h2 := intermediate_value_Icc hst h1
  exact h2 ⟨by simpa [eta] using h0, hR⟩

/-- Late times, when the derivative of `a` is bounded by `C`. -/
structure Late (E : Expansion) (t₁ C : ℝ) : Prop where
  mem : ∀ t, t₁ ≤ t → t ∈ E.I
  nonneg : 0 ≤ C
  bound : ∀ᵐ t, t₁ ≤ t → |deriv E.a t| ≤ C

namespace Late

variable {t₁ C : ℝ}

lemma a_pos (h : E.Late t₁ C) {t : ℝ} (ht : t₁ ≤ t) : 0 < E.a t :=
  E.pos t (h.mem t ht).1 (h.mem t ht).2

/-- `log a` is Lipschitz in conformal time. -/
lemma abs_log_sub (h : E.Late t₁ C) {s t : ℝ} (hs : t₁ ≤ s) (hst : s ≤ t) :
    |Real.log (E.a t) - Real.log (E.a s)| ≤ C * E.eta s t := by
  have hsub : Icc s t ⊆ E.I := fun u hu => h.mem u (hs.trans hu.1)
  obtain ⟨K, hK⟩ := (E.lipschitz.mono hsub).exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, hst⟩ hK.continuousOn
  have hm : 0 < E.a u₀ := h.a_pos (hs.trans hu₀.1)
  -- the logarithm is Lipschitz above the minimum
  have hlog : LipschitzOnWith (Real.toNNReal (E.a u₀)⁻¹) Real.log (Ici (E.a u₀)) := by
    refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Ici _)
      (f' := fun x => x⁻¹) (fun x hx => (Real.hasDerivAt_log
        (hm.trans_le hx).ne').hasDerivWithinAt) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (inv_pos.2 (hm.trans_le hx)).le,
      Real.coe_toNNReal _ (inv_pos.2 hm).le]
    exact inv_anti₀ hm hx
  have hL := hlog.comp hK fun u hu => hmin hu
  have hac : AbsolutelyContinuousOnInterval (Real.log ∘ E.a) s t :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hst])
  have h1 := hac.integral_deriv_eq_sub
  have h2 : ∀ᵐ u, u ∈ Ioc s t → ‖deriv (Real.log ∘ E.a) u‖ ≤ C * (E.a u)⁻¹ := by
    filter_upwards [h.bound] with u hu hut
    have hu1 := hs.trans hut.1.le
    have hpos := h.a_pos hu1
    by_cases hd : DifferentiableAt ℝ E.a u
    · have h3 : deriv (Real.log ∘ E.a) u = deriv E.a u / E.a u := deriv.log hd hpos.ne'
      rw [h3, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hu hu1) (inv_pos.2 hpos).le
    · have h3 : ¬ DifferentiableAt ℝ (Real.log ∘ E.a) u := fun h4 => hd (by
        have h5 := h4.exp
        refine h5.congr_of_eventuallyEq ?_
        have hc : ContinuousAt E.a u :=
          (E.lipschitz.continuousOn.continuousAt (((isOpen_Ioo (a := E.tmin)
            (b := E.tmax)).preimage continuous_coe_real_ereal).mem_nhds (h.mem u hu1)))
        filter_upwards [hc.eventually (lt_mem_nhds hpos)] with x hx
        exact (Real.exp_log hx).symm)
      rw [deriv_zero_of_not_differentiableAt h3, norm_zero]
      exact mul_nonneg h.nonneg (inv_pos.2 hpos).le
  have h3 := intervalIntegral.norm_integral_le_of_norm_le hst h2
    ((intervalIntegrable_inv (h.mem s hs) (h.mem t (hs.trans hst))).const_mul C)
  rw [h1, intervalIntegral.integral_const_mul] at h3
  exact h3

lemma a_le (h : E.Late t₁ C) {s t : ℝ} (hs : t₁ ≤ s) (hst : s ≤ t) :
    E.a t ≤ E.a s * Real.exp (C * E.eta s t) := by
  have h1 := (abs_le.1 (h.abs_log_sub hs hst)).2
  rw [← Real.log_le_log_iff (h.a_pos (hs.trans hst)) (by have := h.a_pos hs; positivity),
    Real.log_mul (h.a_pos hs).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

lemma le_a (h : E.Late t₁ C) {s t : ℝ} (hs : t₁ ≤ s) (hst : s ≤ t) :
    E.a s ≤ E.a t * Real.exp (C * E.eta s t) := by
  have h1 := (abs_le.1 (h.abs_log_sub hs hst)).1
  have h2 := h.a_pos (hs.trans hst)
  rw [← Real.log_le_log_iff (h.a_pos hs) (by positivity),
    Real.log_mul h2.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-- Conformal time is unbounded: light can go everywhere. -/
lemma exists_eta_ge (h : E.Late t₁ C) {s : ℝ} (hs : t₁ ≤ s) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t, s ≤ t ∧ E.eta s t = R := by
  have key : ∃ t, s ≤ t ∧ R ≤ E.eta s t := by
    by_contra hc
    push Not at hc
    set A := E.a s * Real.exp (C * R)
    have hA : 0 < A := mul_pos (h.a_pos hs) (Real.exp_pos _)
    have hle : s ≤ s + R * A := by nlinarith
    have h1 : ∫ _ in s..(s + R * A), A⁻¹ ≤ E.eta s (s + R * A) := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (intervalIntegrable_inv (h.mem s hs) (h.mem _ (hs.trans hle))) fun u hu => ?_
      refine inv_anti₀ (h.a_pos (hs.trans hu.1)) ((h.a_le hs hu.1).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h.a_pos hs).le
      exact mul_le_mul_of_nonneg_left (hc u hu.1).le h.nonneg
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      mul_assoc, mul_inv_cancel₀ hA.ne', mul_one] at h1
    exact absurd (hc _ hle) (not_lt.2 h1)
  obtain ⟨t, h1, h2⟩ := key
  obtain ⟨u, hu, h3⟩ := exists_eta_eq (h.mem s hs) (h.mem t (hs.trans h1)) h1 hR h2
  exact ⟨u, hu.1, h3⟩

/-- An earlier instant. -/
lemma exists_eta_before (h : E.Late t₁ C) {t R : ℝ} (ht : t₁ ≤ t) (hR : 0 ≤ R)
    (hRt : R ≤ E.eta t₁ t) : ∃ s, t₁ ≤ s ∧ s ≤ t ∧ E.eta s t = R := by
  have h1 := h.mem t₁ le_rfl
  have h2 := h.mem t ht
  obtain ⟨u, hu, h3⟩ := exists_eta_eq h1 h2 ht (sub_nonneg.2 hRt) (by linarith)
  have := eta_add h1 (h.mem u hu.1) h2
  exact ⟨u, hu.1, hu.2, by linarith⟩

/-- `ϱ ≤ e^{C(d+1)} V` at conformal distance one from `t₁`. -/
lemma pow_le_v (h : E.Late t₁ C) (hE : E.FinitePasts d) {s : ℝ} (hs : t₁ ≤ s)
    (h1 : 1 ≤ E.eta t₁ s) : E.a s ^ (d + 1) ≤ Real.exp C ^ (d + 1) * E.v d s := by
  obtain ⟨r, hr1, hr2, hr3⟩ := h.exists_eta_before hs zero_le_one h1
  have hr := h.mem r hr1
  have hs' := h.mem s hs
  have h2 := le_integral_pow (d := d) hr hs' hr2 (M := E.a s / Real.exp C)
    (div_nonneg (h.a_pos hs).le (Real.exp_pos _).le) fun u hu => by
      have hu1 := hr1.trans hu.1
      have h3 := h.a_le hu1 hu.2
      have h4 : E.eta u s ≤ 1 := hr3 ▸ eta_mono hr (h.mem u hu1) hs' hs' hu.1 le_rfl
      rw [div_le_iff₀ (Real.exp_pos _)]
      refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h.a_pos hu1).le)
      nlinarith [h.nonneg]
  have h5 := v_sub hE hr hs' hr2
  have h6 : 0 ≤ E.v d r := ENNReal.toReal_nonneg
  rw [hr3, mul_one, div_pow, ← h5, div_le_iff₀ (by positivity)] at h2
  nlinarith [pow_pos (Real.exp_pos C) (d + 1)]

lemma v_pos (h : E.Late t₁ C) (hE : E.FinitePasts d) {s : ℝ} (hs : t₁ ≤ s)
    (h1 : 1 ≤ E.eta t₁ s) : 0 < E.v d s := by
  have h2 := h.pow_le_v (d := d) hE hs h1
  have h3 := pow_pos (h.a_pos hs) (d + 1)
  exact (pos_iff_pos_of_mul_pos (h3.trans_le h2)).1 (by positivity)

/-- In a conformal time `2` the volume grows by at most a constant factor. -/
lemma exists_v_le (h : E.Late t₁ C) (hE : E.FinitePasts d) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧
    ∀ s t, t₁ ≤ s → s ≤ t → 1 ≤ E.eta t₁ s → E.eta s t ≤ 2 → E.v d t ≤ C₂ * E.v d s := by
  refine ⟨1 + (Real.exp (C * 2) * Real.exp C) ^ (d + 1) * 2, by
    have : 0 ≤ (Real.exp (C * 2) * Real.exp C) ^ (d + 1) * 2 := by positivity
    linarith, fun s t hs hst h1 h2 => ?_⟩
  have hsI := h.mem s hs
  have htI := h.mem t (hs.trans hst)
  have h3 := integral_pow_le (d := d) hsI htI hst (M := E.a s * Real.exp (C * 2)) fun u hu => by
    refine (h.a_le hs hu.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h.a_pos hs).le)
    exact mul_le_mul_of_nonneg_left
      ((eta_mono hsI hsI (h.mem u (hs.trans hu.1)) htI le_rfl hu.2).trans h2) h.nonneg
  have h4 := v_sub hE hsI htI hst
  have h5 := h.pow_le_v (d := d) hE hs h1
  have h6 := eta_nonneg hsI htI hst
  have h7 : 0 ≤ (E.a s * Real.exp (C * 2)) ^ (d + 1) := by have := h.a_pos hs; positivity
  have h8 : (E.a s * Real.exp (C * 2)) ^ (d + 1)
      ≤ (Real.exp (C * 2) * Real.exp C) ^ (d + 1) * E.v d s := by
    rw [mul_pow, mul_pow]
    have : 0 ≤ Real.exp (C * 2) ^ (d + 1) := by positivity
    nlinarith
  nlinarith

/-- When `ϱ / V` is small, going back a long conformal time costs at most half of the volume. -/
lemma half_le_v (h : E.Late t₁ C) (hE : E.FinitePasts d) {s t : ℝ} (hs : t₁ ≤ s) (hst : s ≤ t)
    (hsmall : (E.a t * Real.exp (C * E.eta s t)) ^ (d + 1) * E.eta s t ≤ E.v d t / 2) :
    E.v d t / 2 ≤ E.v d s := by
  have hsI := h.mem s hs
  have htI := h.mem t (hs.trans hst)
  have h3 := integral_pow_le (d := d) hsI htI hst (M := E.a t * Real.exp (C * E.eta s t))
    fun u hu => by
      have hu1 := hs.trans hu.1
      refine (h.le_a hu1 hu.2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (h.a_pos (hs.trans hst)).le)
      exact mul_le_mul_of_nonneg_left (eta_mono hsI (h.mem u hu1) htI htI hu.1 le_rfl) h.nonneg
  linarith [v_sub hE hsI htI hst]

end Late

end Expansion

end UniverseBirth
