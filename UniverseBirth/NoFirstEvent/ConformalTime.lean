/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Outline

/-!
# Conformal time (Theorem A, second case)

If `|a'| ≤ C` and `ℓ ≤ L` at late times, the growth rate `a^{d+1} / V`, as a function of the
conformal time `η`, lies between two positive constants and is Lipschitz, and `log V` is its
integral. No almost everywhere derivative is needed: `log a` and `log V` are compared with `η`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Expansion

variable {E : Expansion} {d : ℕ}

lemma isOpen_I : IsOpen E.I :=
  (isOpen_Ioo (a := E.tmin) (b := E.tmax)).preimage continuous_coe_real_ereal

lemma hasDerivAt_eta {t₀ t : ℝ} (h₀ : t₀ ∈ E.I) (ht : t ∈ E.I) :
    HasDerivAt (fun s => E.eta t₀ s) (E.a t)⁻¹ t :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv h₀ ht)
    (continuousOn_inv.stronglyMeasurableAtFilter isOpen_I t ht)
    (continuousOn_inv.continuousAt (isOpen_I.mem_nhds ht))

lemma eta_strictMonoOn {t₀ : ℝ} (h₀ : t₀ ∈ E.I) : StrictMonoOn (fun s => E.eta t₀ s) E.I := by
  intro s hs t ht hst
  have h1 := eta_add h₀ hs ht
  have h2 := eta_pos hs ht hst
  change E.eta t₀ s < E.eta t₀ t
  linarith

lemma hasDerivAt_v (hE : E.FinitePasts d) {t : ℝ} (ht : t ∈ E.I) :
    HasDerivAt (E.v d) (E.a t ^ d) t := by
  have hc : ContinuousOn (fun s => E.a s ^ d) E.I := E.lipschitz.continuousOn.pow d
  have h1 : HasDerivAt (fun s => ∫ u in t..s, E.a u ^ d) (E.a t ^ d) t :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_pow ht ht d)
      (hc.stronglyMeasurableAtFilter isOpen_I t ht) (hc.continuousAt (isOpen_I.mem_nhds ht))
  refine (h1.const_add (E.v d t)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_I.mem_nhds ht] with s hs
  rcases le_total t s with h | h
  · linarith [v_sub hE ht hs h]
  · rw [intervalIntegral.integral_symm]; linarith [v_sub hE hs ht h]

/-- The growth rate `a^{d+1} / V = 1 / ℓ` at the time `t`. -/
noncomputable def rate (E : Expansion) (d : ℕ) (t : ℝ) : ℝ := E.a t ^ (d + 1) / E.v d t

/-- The time as a function of the conformal time elapsed since `t₀`. -/
noncomputable def ofEta (E : Expansion) (t₀ : ℝ) : ℝ → ℝ :=
  Function.invFunOn (fun s => E.eta t₀ s) E.I

lemma ofEta_eta {t₀ t : ℝ} (h₀ : t₀ ∈ E.I) (ht : t ∈ E.I) : E.ofEta t₀ (E.eta t₀ t) = t :=
  (eta_strictMonoOn h₀).injOn.leftInvOn_invFunOn ht

namespace Late

variable {t₁ C : ℝ}

/-- After `t₁`, all conformal times are reached. -/
lemma exists_eta (h : E.Late t₁ C) {η : ℝ} (hη : 0 ≤ η) : ∃ t, t₁ ≤ t ∧ E.eta t₁ t = η :=
  h.exists_eta_ge le_rfl hη

lemma ofEta_spec (h : E.Late t₁ C) {η : ℝ} (hη : 0 ≤ η) :
    t₁ ≤ E.ofEta t₁ η ∧ E.eta t₁ (E.ofEta t₁ η) = η := by
  obtain ⟨t, h1, rfl⟩ := h.exists_eta hη
  rw [ofEta_eta (h.mem _ le_rfl) (h.mem _ h1)]
  exact ⟨h1, rfl⟩

lemma le_of_eta_le (h : E.Late t₁ C) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I)
    (hst : E.eta t₁ s ≤ E.eta t₁ t) : s ≤ t :=
  ((eta_strictMonoOn (h.mem _ le_rfl)).le_iff_le hs ht).1 hst

lemma rate_pos (h : E.Late t₁ C) (hE : E.FinitePasts d) {t : ℝ} (ht : t₁ ≤ t)
    (h1 : 1 ≤ E.eta t₁ t) : 0 < E.rate d t :=
  div_pos (pow_pos (h.a_pos ht) _) (h.v_pos hE ht h1)

lemma rate_le (h : E.Late t₁ C) (hE : E.FinitePasts d) {t : ℝ} (ht : t₁ ≤ t)
    (h1 : 1 ≤ E.eta t₁ t) : E.rate d t ≤ Real.exp C ^ (d + 1) :=
  (div_le_iff₀ (h.v_pos hE ht h1)).2 (h.pow_le_v hE ht h1)

lemma hasDerivAt_log_v (h : E.Late t₁ C) (hE : E.FinitePasts d) {t : ℝ} (ht : t₁ ≤ t)
    (h1 : 1 ≤ E.eta t₁ t) :
    HasDerivAt (fun s => Real.log (E.v d s)) (E.rate d t * (E.a t)⁻¹) t := by
  have h2 := (hasDerivAt_v hE (h.mem t ht)).log (h.v_pos hE ht h1).ne'
  convert h2 using 1
  have := h.a_pos ht
  rw [rate, pow_succ]; field_simp

/-- `log V` is Lipschitz in conformal time. -/
lemma abs_log_v_sub (h : E.Late t₁ C) (hE : E.FinitePasts d) {s t : ℝ} (hs : t₁ ≤ s)
    (h1 : 1 ≤ E.eta t₁ s) (hst : s ≤ t) :
    |Real.log (E.v d t) - Real.log (E.v d s)| ≤ Real.exp C ^ (d + 1) * E.eta s t := by
  have hm := h.mem t₁ le_rfl
  have hle : ∀ u ∈ Icc s t, t₁ ≤ u ∧ 1 ≤ E.eta t₁ u := fun u hu =>
    ⟨hs.trans hu.1, h1.trans (eta_mono hm hm (h.mem s hs) (h.mem u (hs.trans hu.1)) le_rfl hu.1)⟩
  have h2 := h.v_pos hE hs h1
  have h3 := Real.log_le_log h2 (v_mono hE (h.mem s hs) (h.mem t (hs.trans hst)) hst)
  have hd : ∀ u ∈ Icc s t, HasDerivAt
      (fun u => Real.exp C ^ (d + 1) * E.eta t₁ u - Real.log (E.v d u))
      (Real.exp C ^ (d + 1) * (E.a u)⁻¹ - E.rate d u * (E.a u)⁻¹) u := fun u hu =>
    ((hasDerivAt_eta hm (h.mem u (hle u hu).1)).const_mul _).sub
      (h.hasDerivAt_log_v hE (hle u hu).1 (hle u hu).2)
  have h4 : MonotoneOn (fun u => Real.exp C ^ (d + 1) * E.eta t₁ u - Real.log (E.v d u))
      (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt) fun u hu => ?_
    have h5 := hle u (interior_subset hu)
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (h.rate_le hE h5.1 h5.2)) (inv_pos.2 (h.a_pos h5.1)).le
  have h5 := h4 ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have h6 := eta_add hm (h.mem s hs) (h.mem t (hs.trans hst))
  simp only at h5
  rw [abs_of_nonneg (by linarith), ← sub_eq_of_eq_add' h6.symm]
  linarith

/-- The growth rate is Lipschitz in conformal time. -/
lemma abs_rate_sub (h : E.Late t₁ C) (hE : E.FinitePasts d) {s t : ℝ} (hs : t₁ ≤ s)
    (h1 : 1 ≤ E.eta t₁ s) (hst : s ≤ t) :
    |E.rate d t - E.rate d s|
      ≤ Real.exp C ^ (d + 1) * ((d + 1) * C + Real.exp C ^ (d + 1)) * E.eta s t := by
  have hm := h.mem t₁ le_rfl
  have ht := hs.trans hst
  have h1' : 1 ≤ E.eta t₁ t := h1.trans (eta_mono hm hm (h.mem s hs) (h.mem t ht) le_rfl hst)
  have hlog : ∀ u, t₁ ≤ u → 1 ≤ E.eta t₁ u →
      Real.log (E.rate d u) = (d + 1) * Real.log (E.a u) - Real.log (E.v d u) := fun u hu hu1 => by
    rw [rate, Real.log_div (pow_pos (h.a_pos hu) _).ne' (h.v_pos hE hu hu1).ne', Real.log_pow]
    push_cast; ring
  have h2 := h.abs_log_sub hs hst
  have h3 := h.abs_log_v_sub hE hs h1 hst
  have h4 : |Real.log (E.rate d t) - Real.log (E.rate d s)|
      ≤ ((d + 1) * C + Real.exp C ^ (d + 1)) * E.eta s t := by
    rw [hlog t ht h1', hlog s hs h1]
    have hd : (0 : ℝ) ≤ d + 1 := by positivity
    have h5 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 hd
    have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 hd
    have h7 := abs_le.1 h3
    rw [abs_le]; constructor <;> nlinarith
  have key : ∀ x y : ℝ, 0 < x → 0 < y → y ≤ Real.exp C ^ (d + 1) →
      y - x ≤ Real.exp C ^ (d + 1) * |Real.log y - Real.log x| := fun x y hx hy hyM => by
    have h5 := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne', inv_div] at h5
    have h6 : y - x = y * (1 - x / y) := by field_simp
    rw [h6]
    exact (mul_le_mul_of_nonneg_left (h5.trans (le_abs_self _)) hy.le).trans
      (mul_le_mul_of_nonneg_right hyM (abs_nonneg _))
  have p1 := h.rate_pos hE hs h1
  have p2 := h.rate_pos hE ht h1'
  have k1 := key _ _ p1 p2 (h.rate_le hE ht h1')
  have k2 := key _ _ p2 p1 (h.rate_le hE hs h1)
  rw [abs_sub_comm] at k2
  have h8 := mul_le_mul_of_nonneg_left h4 (pow_pos (Real.exp_pos C) (d + 1)).le
  rw [mul_assoc, abs_le]; constructor <;> linarith

end Late

/-! ### The functions of the conformal time -/

/-- The growth rate as a function of the conformal time, constant before `1`. -/
noncomputable def confG (E : Expansion) (d : ℕ) (t₁ η : ℝ) : ℝ := E.rate d (E.ofEta t₁ (max η 1))

/-- `log V` as a function of the conformal time, extended before `1`. -/
noncomputable def confV (E : Expansion) (d : ℕ) (t₁ η : ℝ) : ℝ :=
  Real.log (E.v d (E.ofEta t₁ 1)) + ∫ u in (1 : ℝ)..η, E.confG d t₁ u

namespace Late

variable {t₁ C : ℝ}

lemma ofEta_max (h : E.Late t₁ C) (η : ℝ) : t₁ ≤ E.ofEta t₁ (max η 1) ∧
    E.eta t₁ (E.ofEta t₁ (max η 1)) = max η 1 ∧ 1 ≤ E.eta t₁ (E.ofEta t₁ (max η 1)) := by
  have h1 := h.ofEta_spec (zero_le_one.trans (le_max_right η 1))
  exact ⟨h1.1, h1.2, (le_max_right η 1).trans_eq h1.2.symm⟩

lemma confG_lip (h : E.Late t₁ C) (hE : E.FinitePasts d) (η η' : ℝ) :
    |E.confG d t₁ η - E.confG d t₁ η'|
      ≤ Real.exp C ^ (d + 1) * ((d + 1) * C + Real.exp C ^ (d + 1)) * |η - η'| := by
  wlog hle : η' ≤ η generalizing η η'
  · rw [abs_sub_comm, abs_sub_comm η]; exact this η' η (le_of_not_ge hle)
  obtain ⟨a1, a2, a3⟩ := h.ofEta_max η
  obtain ⟨b1, b2, b3⟩ := h.ofEta_max η'
  have h1 : E.ofEta t₁ (max η' 1) ≤ E.ofEta t₁ (max η 1) :=
    h.le_of_eta_le (h.mem _ b1) (h.mem _ a1) (by rw [a2, b2]; exact max_le_max_right 1 hle)
  refine (h.abs_rate_sub hE b1 b3 h1).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · have h2 := eta_add (h.mem t₁ le_rfl) (h.mem _ b1) (h.mem _ a1)
    have h3 := abs_max_sub_max_le_abs η η' 1
    rw [a2, b2] at h2
    linarith [le_abs_self (max η 1 - max η' 1)]
  · have := h.nonneg
    positivity

lemma continuous_confG (h : E.Late t₁ C) (hE : E.FinitePasts d) : Continuous (E.confG d t₁) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal
    (Real.exp C ^ (d + 1) * ((d + 1) * C + Real.exp C ^ (d + 1)))) fun x y => ?_).continuous
  have := h.nonneg
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  exact h.confG_lip hE x y

lemma hasDerivAt_confV (h : E.Late t₁ C) (hE : E.FinitePasts d) (η : ℝ) :
    HasDerivAt (E.confV d t₁) (E.confG d t₁ η) η :=
  ((h.continuous_confG hE).integral_hasStrictDerivAt 1 η).hasDerivAt.const_add _

lemma confG_eta (h : E.Late t₁ C) {t : ℝ} (ht : t₁ ≤ t) (h1 : 1 ≤ E.eta t₁ t) :
    E.confG d t₁ (E.eta t₁ t) = E.rate d t := by
  rw [confG, max_eq_left h1, ofEta_eta (h.mem _ le_rfl) (h.mem _ ht)]

/-- **`e^v` is the volume.** -/
lemma exp_confV (h : E.Late t₁ C) (hE : E.FinitePasts d) {t : ℝ} (ht : t₁ ≤ t)
    (h1 : 1 ≤ E.eta t₁ t) : Real.exp (E.confV d t₁ (E.eta t₁ t)) = E.v d t := by
  have hm := h.mem t₁ le_rfl
  obtain ⟨a1, a2⟩ := h.ofEta_spec zero_le_one
  set s := E.ofEta t₁ 1 with hs
  have hst : s ≤ t := h.le_of_eta_le (h.mem _ a1) (h.mem _ ht) (by rw [a2]; exact h1)
  have hle : ∀ u ∈ Icc s t, t₁ ≤ u ∧ 1 ≤ E.eta t₁ u := fun u hu =>
    ⟨a1.trans hu.1, a2.symm.le.trans
      (eta_mono hm hm (h.mem s a1) (h.mem u (a1.trans hu.1)) le_rfl hu.1)⟩
  have hd : ∀ u ∈ Icc s t, HasDerivAt
      (fun u => E.confV d t₁ (E.eta t₁ u) - Real.log (E.v d u)) 0 u := fun u hu => by
    have h2 := hle u hu
    have h3 := (h.hasDerivAt_confV hE (E.eta t₁ u)).comp u (hasDerivAt_eta hm (h.mem u h2.1))
    rw [h.confG_eta h2.1 h2.2] at h3
    have h4 := h3.sub (h.hasDerivAt_log_v hE h2.1 h2.2)
    rw [sub_self] at h4
    exact h4
  have h5 := constant_of_has_deriv_right_zero
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) t ⟨hst, le_rfl⟩
  have h6 : E.confV d t₁ (E.eta t₁ s) = Real.log (E.v d s) := by
    rw [a2, confV, intervalIntegral.integral_same, add_zero]
  simp only [h6, sub_self] at h5
  rw [sub_eq_zero.1 h5, Real.exp_log (h.v_pos hE ht h1)]

/-- The density in conformal coordinates. -/
lemma confG_mul_exp (h : E.Late t₁ C) (hE : E.FinitePasts d) {t : ℝ} (ht : t₁ ≤ t)
    (h1 : 1 ≤ E.eta t₁ t) : E.confG d t₁ (E.eta t₁ t) * Real.exp (E.confV d t₁ (E.eta t₁ t))
      = E.a t ^ (d + 1) := by
  rw [h.exp_confV hE ht h1, h.confG_eta ht h1, rate, div_mul_cancel₀ _ (h.v_pos hE ht h1).ne']

end Late

end Expansion

end UniverseBirth
