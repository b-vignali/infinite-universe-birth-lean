/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.LogRegularity

/-!
# The birth blur of a regular expansion (Theorem B (1))

By regularity `ℓ` loses at most a constant factor when the level `log V` doubles. With a horizon this
bounds `ℓ`, and `∫ ℓ² dv ≤ (sup ℓ) ∫ ℓ dv`. If `ℓ` is unbounded, `∫ ℓ² dv` is infinite.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Hyp

open Expansion

variable {E : Expansion} {d : ℕ}

/-- The conclusion of `RegLog`, for given constants. -/
structure Regular (E : Expansion) (d : ℕ) (t₀ C : ℝ) : Prop where
  mem : t₀ ∈ E.I
  nonneg : 0 ≤ C
  one_le : 1 ≤ Real.log (E.v d t₀)
  bound : ∀ s ∈ E.I, ∀ t ∈ E.I, t₀ ≤ s → s ≤ t →
    |Real.log (E.ell d t) - Real.log (E.ell d s)| ≤
      C * (Real.log (Real.log (E.v d t)) - Real.log (Real.log (E.v d s)))

lemma exists_regular (hd : 1 ≤ d) (hE : E.FinitePasts d) (hR : E.RegularLate d) :
    ∃ t₀ C, Regular E d t₀ C := by
  obtain ⟨t₀, h1, C, h2, h3, h4⟩ := regLog d hd E hE hR
  exact ⟨t₀, C, h1, h2, h3, h4⟩

namespace Regular

variable {t₀ C : ℝ}

lemma level_ge (h : Regular E d t₀ C) (hE : E.FinitePasts d) {t : ℝ} (ht : t ∈ E.I) (h0 : t₀ ≤ t) :
    1 ≤ Real.log (E.v d t) := h.one_le.trans (level_mono hE h.mem ht h0)

/-- When the level is multiplied by at most `r`, `ℓ` keeps a proportion at least `r^{-C}`. -/
lemma ell_ge (h : Regular E d t₀ C) (hE : E.FinitePasts d) {s t r : ℝ} (hs : s ∈ E.I)
    (ht : t ∈ E.I) (h0 : t₀ ≤ s) (hst : s ≤ t) (hr : Real.log (E.v d t) ≤ r * Real.log (E.v d s)) :
    E.ell d s * Real.exp (-(C * Real.log r)) ≤ E.ell d t := by
  have h1 := h.level_ge hE hs h0
  have h2 := h.level_ge hE ht (h0.trans hst)
  have hr0 : 0 < r := by
    by_contra hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (zero_le_one.trans h1)]
  have h3 := Real.log_le_log (by linarith) hr
  rw [Real.log_mul hr0.ne' (by linarith)] at h3
  have h4 := (abs_le.1 (h.bound s hs t ht h0 hst)).1
  have h5 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 h3) h.nonneg
  rw [← Real.log_le_log_iff (mul_pos (ell_pos hE hs) (Real.exp_pos _)) (ell_pos hE ht),
    Real.log_mul (ell_pos hE hs).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

end Regular

lemma continuousOn_level_deriv (hE : E.FinitePasts d) :
    ContinuousOn (fun u => E.a u ^ d / E.v d u) E.I :=
  (E.lipschitz.continuousOn.pow d).div (continuousOn_v hE) fun _ hu => (v_pos hE hu).ne'

lemma continuousOn_ell (hE : E.FinitePasts d) : ContinuousOn (E.ell d) E.I :=
  (continuousOn_v hE).div (E.lipschitz.continuousOn.pow (d + 1))
    fun _ hu => (pow_pos (a_pos hu) _).ne'

lemma intervalIntegrable_level (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) :
    IntervalIntegrable (fun u => E.a u ^ d / E.v d u) volume s t :=
  ((continuousOn_level_deriv hE).mono (I_ordConnected.uIcc_subset hs ht)).intervalIntegrable

lemma integral_level (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) :
    ∫ u in s..t, E.a u ^ d / E.v d u = Real.log (E.v d t) - Real.log (E.v d s) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hu => hasDerivAt_level hE (I_ordConnected.uIcc_subset hs ht hu))
    (intervalIntegrable_level hE hs ht)

/-- `dη = ℓ dv`. -/
lemma ell_mul_level (hE : E.FinitePasts d) {u : ℝ} (hu : u ∈ E.I) :
    E.ell d u * (E.a u ^ d / E.v d u) = (E.a u)⁻¹ := by
  have h1 := a_pos hu
  have h2 := v_pos hE hu
  change E.v d u / E.a u ^ (d + 1) * _ = _
  rw [pow_succ]; field_simp

lemma level_deriv_pos (hE : E.FinitePasts d) {u : ℝ} (hu : u ∈ E.I) : 0 < E.a u ^ d / E.v d u :=
  div_pos (pow_pos (a_pos hu) d) (v_pos hE hu)

/-- The conformal time elapsed while the level grows, if `ℓ ≥ m`. -/
lemma eta_ge (hE : E.FinitePasts d) {s t m : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t)
    (hm : ∀ u ∈ Icc s t, m ≤ E.ell d u) :
    m * (Real.log (E.v d t) - Real.log (E.v d s)) ≤ E.eta s t := by
  rw [← integral_level hE hs ht, eta, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hst ((intervalIntegrable_level hE hs ht).const_mul _)
    (intervalIntegrable_inv hs ht) fun u hu => ?_
  have hI := I_ordConnected.out hs ht hu
  rw [← ell_mul_level hE hI]
  exact mul_le_mul_of_nonneg_right (hm u hu) (level_deriv_pos hE hI).le

lemma one_le_V (hE : E.FinitePasts d) {t : ℝ} (ht : t ∈ E.I) (h : 1 ≤ Real.log (E.v d t)) :
    1 ≤ E.V d t := by
  have h1 : 1 ≤ E.v d t := by
    by_contra hc
    linarith [Real.log_nonpos (v_pos hE ht).le (not_le.1 hc).le]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_of_le_toReal h1

/-- The blur while the level grows, if `ℓ ≥ m`. -/
lemma blur_ge (hE : E.FinitePasts d) {s t m : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t)
    (h1 : 1 ≤ Real.log (E.v d s)) (hm0 : 0 ≤ m) (hm : ∀ u ∈ Icc s t, m ≤ E.ell d u) :
    ENNReal.ofReal (m ^ 2 * (Real.log (E.v d t) - Real.log (E.v d s))) ≤ E.blur d := by
  have hsub : Ioc s t ⊆ {u ∈ E.I | 1 ≤ E.V d u} := fun u hu => by
    have hI := I_ordConnected.out hs ht (Ioc_subset_Icc_self hu)
    exact ⟨hI, one_le_V hE hI (h1.trans (level_mono hE hs hI hu.1.le))⟩
  rw [← integral_level hE hs ht, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_level hE hs ht).const_mul _).1
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu =>
        mul_nonneg (sq_nonneg m) (level_deriv_pos hE
          (I_ordConnected.out hs ht (Ioc_subset_Icc_self hu))).le))]
  refine (setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_).trans
    (lintegral_mono_set hsub)
  have hu := Ioc_subset_Icc_self hu
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 (hm u hu) 2)
    (level_deriv_pos hE (I_ordConnected.out hs ht hu)).le

/-- `ℓ` until the level doubles. -/
lemma Regular.exists_double {t₀ C : ℝ} (h : Regular E d t₀ C) (hE : E.FinitePasts d)
    (hV : E.InfiniteVolume d) {s : ℝ} (hs : s ∈ E.I) (h0 : t₀ ≤ s) :
    ∃ t ∈ E.I, s ≤ t ∧ 1 ≤ Real.log (E.v d t) - Real.log (E.v d s) ∧
      ∀ u ∈ Icc s t, E.ell d s * Real.exp (-(C * Real.log 2)) ≤ E.ell d u := by
  have h1 := h.level_ge hE hs h0
  obtain ⟨t, ht, hst, h2⟩ := exists_level hE hV hs (u := 2 * Real.log (E.v d s)) (by linarith)
  refine ⟨t, ht, hst, by linarith, fun u hu => ?_⟩
  have hI := I_ordConnected.out hs ht hu
  exact h.ell_ge hE hs hI h0 hu.1 ((level_mono hE hI ht hu.2).trans_eq h2)

/-- If `ℓ` is unbounded at late times, the birth blur is infinite. -/
theorem unboundedBlur : UnboundedBlur := by
  intro d hd E hE hR hL
  obtain ⟨t₀, C, h⟩ := exists_regular hd hE hR
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  set q := Real.exp (-(C * Real.log 2))
  have hq : 0 < q := Real.exp_pos _
  unfold EllBounded at hL
  push Not at hL
  obtain ⟨s, hs, h0, h1⟩ := hL t₀ h.mem ((r + 1) / q)
  obtain ⟨t, ht, hst, h2, h3⟩ := h.exists_double hE hR.1 hs h0
  have h4 := blur_ge hE hs ht hst (h.level_ge hE hs h0)
    (mul_nonneg (ell_pos hE hs).le hq.le) h3
  refine le_trans ?_ h4
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_lt_iff₀ hq] at h1
  have hr : (0 : ℝ) ≤ r := r.2
  have h5 : (r : ℝ) ≤ (E.ell d s * q) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (E.ell d s * q)]

/-- The volume before `t` tends to zero at the beginning. -/
lemma exists_V_lt (hE : E.FinitePasts d) : ∃ t ∈ E.I, E.V d t < 1 := by
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (E.a s ^ d)
  let ν := (volume.restrict E.I).withDensity f
  have hν : ∀ t, ν (Iic t) = E.V d t := fun t => by
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Expansion.V]
  obtain ⟨t₀, h₀⟩ := E.nonempty
  have h₀ : t₀ ∈ E.I := h₀
  obtain ⟨q₀, hq₀, -⟩ := exists_earlier h₀
  let ι := {q : ℚ // (q : ℝ) ∈ E.I}
  have h1 : ν (⋂ q : ι, Iic ((q : ℚ) : ℝ)) = ⨅ q : ι, ν (Iic ((q : ℚ) : ℝ)) := by
    refine Directed.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet)
      (fun p q => ?_) ⟨⟨q₀, hq₀⟩, ?_⟩
    · rcases le_total (p : ℚ) q with h | h
      · exact ⟨p, le_rfl, Iic_subset_Iic.2 (by exact_mod_cast h)⟩
      · exact ⟨q, Iic_subset_Iic.2 (by exact_mod_cast h), le_rfl⟩
    · rw [hν]; exact (V_lt_top hE hq₀).ne
  have h2 : ν (⋂ q : ι, Iic ((q : ℚ) : ℝ)) = 0 := by
    have h3 : ν E.Iᶜ = 0 := (withDensity_absolutelyContinuous _ _) (by
      rw [Measure.restrict_apply measurableSet_I.compl, compl_inter_self, measure_empty])
    refine measure_mono_null (t := E.Iᶜ) (fun t ht => ?_) h3
    rw [mem_compl_iff]
    intro hI
    obtain ⟨q, hq, hqt⟩ := exists_earlier hI
    exact absurd (mem_iInter.1 ht ⟨q, hq⟩) (not_le.2 hqt)
  rw [h2] at h1
  obtain ⟨q, hq⟩ := iInf_lt_iff.1 (h1.symm.trans_lt one_pos)
  exact ⟨q.1, q.2, by rwa [hν] at hq⟩

/-- The part of the blur before a given instant is finite. -/
lemma blur_early (hE : E.FinitePasts d) {t₀ : ℝ} (h₀ : t₀ ∈ E.I) :
    ∫⁻ t in {t ∈ E.I | 1 ≤ E.V d t} ∩ Iic t₀,
      ENNReal.ofReal (E.ell d t ^ 2 * (E.a t ^ d / E.v d t)) < ∞ := by
  obtain ⟨r, hr, hr1⟩ := exists_V_lt hE
  have h1 : {t ∈ E.I | 1 ≤ E.V d t} ∩ Iic t₀ ⊆ Icc r t₀ := fun t ht => by
    refine ⟨?_, ht.2⟩
    by_contra hc
    have : E.V d t ≤ E.V d r :=
      lintegral_mono_set (inter_subset_inter_right _ (Iic_subset_Iic.2 (not_le.1 hc).le))
    exact absurd (ht.1.2.trans this) (not_le.2 hr1)
  have h2 : ContinuousOn (fun t => E.ell d t ^ 2 * (E.a t ^ d / E.v d t)) (Icc r t₀) :=
    (((continuousOn_ell hE).pow 2).mul (continuousOn_level_deriv hE)).mono
      (I_ordConnected.out hr h₀)
  exact (lintegral_mono_set h1).trans_lt
    (h2.integrableOn_compact isCompact_Icc).lintegral_lt_top

/-- With a horizon the birth blur is finite. -/
theorem horizonBlur : HorizonBlur := by
  intro d hd E hE hR hH
  obtain ⟨t₀, C, h⟩ := exists_regular hd hE hR
  set q := Real.exp (-(C * Real.log 2))
  have hq : 0 < q := Real.exp_pos _
  -- `ℓ` is bounded
  have hL : ∀ s ∈ E.I, t₀ ≤ s → E.ell d s ≤ E.rem t₀ / q := by
    intro s hs h0
    obtain ⟨t, ht, hst, h2, h3⟩ := h.exists_double hE hR.1 hs h0
    have h4 := eta_ge hE hs ht hst h3
    have h5 := eta_mono h.mem hs ht ht h0 le_rfl
    rw [eta_eq_rem hH h.mem ht (h0.trans hst)] at h5
    have h6 := rem_nonneg (E := E) (t := t)
    have h7 := mul_pos (ell_pos hE hs) hq
    rw [le_div_iff₀ hq]
    nlinarith
  have hsplit : {t ∈ E.I | 1 ≤ E.V d t}
      ⊆ ({t ∈ E.I | 1 ≤ E.V d t} ∩ Iic t₀) ∪ (E.I ∩ Ioi t₀) := fun t ht => by
    rcases le_or_gt t t₀ with h1 | h1
    · exact Or.inl ⟨ht, h1⟩
    · exact Or.inr ⟨ht.1, h1⟩
  refine (lintegral_mono_set hsplit).trans_lt ((lintegral_union_le _ _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨blur_early hE h.mem, ?_⟩))
  refine (setLIntegral_mono' (measurableSet_I.inter measurableSet_Ioi)
    (g := fun t => ENNReal.ofReal (E.rem t₀ / q * (E.a t)⁻¹)) fun t ht =>
      ENNReal.ofReal_le_ofReal ?_).trans_lt
    ((integrable_rem hH h.mem).const_mul _).lintegral_lt_top
  change E.ell d t ^ 2 * (E.a t ^ d / E.v d t) ≤ _
  rw [sq, mul_assoc, ell_mul_level hE ht.1]
  exact mul_le_mul_of_nonneg_right (hL t ht.1 ht.2.le) (inv_pos.2 (a_pos ht.1)).le

end Hyp

end UniverseBirth
