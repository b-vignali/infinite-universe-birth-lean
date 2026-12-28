/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.ConformalTime
public import UniverseBirth.Threshold.Outline

/-!
# The regularity hypothesis, integrated (Theorem B (1))

`regLog`: regularity at late times, integrated. The level of the instant `t` is `log V(t)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Hyp

open Expansion

variable {E : Expansion} {d : ℕ}

lemma a_pos {t : ℝ} (ht : t ∈ E.I) : 0 < E.a t := E.pos t ht.1 ht.2

/-- There are earlier instants. -/
lemma exists_earlier {t : ℝ} (ht : t ∈ E.I) : ∃ q : ℚ, (q : ℝ) ∈ E.I ∧ (q : ℝ) < t := by
  obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt ht.1
  exact ⟨q, ⟨h1, h2.trans ht.2⟩, by exact_mod_cast h2⟩

lemma v_pos (hE : E.FinitePasts d) {t : ℝ} (ht : t ∈ E.I) : 0 < E.v d t := by
  obtain ⟨s, hs, hst⟩ := exists_earlier ht
  have h1 := v_sub hE hs ht hst.le
  have h2 : 0 < ∫ u in (s : ℝ)..t, E.a u ^ d :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_pow hs ht d)
      (fun u hu => pow_pos (a_pos (I_ordConnected.out hs ht (Ioo_subset_Icc_self hu))) d) hst
  have h3 : 0 ≤ E.v d s := ENNReal.toReal_nonneg
  linarith

lemma hasDerivAt_level (hE : E.FinitePasts d) {t : ℝ} (ht : t ∈ E.I) :
    HasDerivAt (fun s => Real.log (E.v d s)) (E.a t ^ d / E.v d t) t :=
  (hasDerivAt_v hE ht).log (v_pos hE ht).ne'

lemma continuousOn_v (hE : E.FinitePasts d) : ContinuousOn (E.v d) E.I := fun _ ht =>
  (hasDerivAt_v hE ht).continuousAt.continuousWithinAt

lemma level_mono (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (h : s ≤ t) :
    Real.log (E.v d s) ≤ Real.log (E.v d t) :=
  Real.log_le_log (v_pos hE hs) (v_mono hE hs ht h)

/-- All the levels are reached. -/
lemma exists_level (hE : E.FinitePasts d) (hV : E.InfiniteVolume d) {t : ℝ} (ht : t ∈ E.I) {u : ℝ}
    (hu : Real.log (E.v d t) ≤ u) : ∃ s ∈ E.I, t ≤ s ∧ Real.log (E.v d s) = u := by
  have h1 : ENNReal.ofReal (Real.exp u) < ⨆ s ∈ E.I, E.V d s := by
    rw [hV]; exact ENNReal.ofReal_lt_top
  obtain ⟨r, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hr, h2⟩ := lt_iSup_iff.1 h2
  have h3 : Real.exp u < E.v d r := (ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos u).le
    (V_lt_top hE hr).ne).1 h2
  have h4 : u < Real.log (E.v d r) := (Real.lt_log_iff_exp_lt (v_pos hE hr)).2 h3
  have h5 : t ≤ r := by
    by_contra hc
    linarith [level_mono hE hr ht (not_le.1 hc).le]
  have h6 : ContinuousOn (fun s => Real.log (E.v d s)) (Icc t r) := fun s hs =>
    (hasDerivAt_level hE (I_ordConnected.out ht hr hs)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, h7⟩ := intermediate_value_Icc h5 h6 ⟨hu, h4.le⟩
  exact ⟨s, I_ordConnected.out ht hr hs, hs.1, h7⟩

lemma ell_pos (hE : E.FinitePasts d) {t : ℝ} (ht : t ∈ E.I) : 0 < E.ell d t :=
  div_pos (v_pos hE ht) (pow_pos (a_pos ht) _)

/-- `log ℓ` is Lipschitz on compact intervals. -/
lemma lipschitz_log_ell (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) :
    ∃ K, LipschitzOnWith K (fun u => Real.log (E.ell d u)) (Icc s t) := by
  have hsub : Icc s t ⊆ E.I := I_ordConnected.out hs ht
  -- the logarithm of a positive locally Lipschitz function
  have key : ∀ f : ℝ → ℝ, LocallyLipschitzOn (Icc s t) f → (∀ u ∈ Icc s t, 0 < f u) →
      LocallyLipschitzOn (Icc s t) fun u => Real.log (f u) := by
    intro f hf hpos u hu
    obtain ⟨K, hK⟩ : ∃ K, ∃ V ∈ 𝓝 (f u), LipschitzOnWith K Real.log V :=
      (Real.contDiffAt_log.2 (hpos u hu).ne' : ContDiffAt ℝ 1 Real.log (f u)).exists_lipschitzOnWith
    obtain ⟨V, hV, hK⟩ := hK
    obtain ⟨K', W, hW, hK'⟩ := hf hu
    exact ⟨K * K', W ∩ f ⁻¹' V, inter_mem hW (hf.continuousOn u hu hV),
      hK.comp (hK'.mono inter_subset_left) fun x hx => hx.2⟩
  have ha := key E.a (E.lipschitz.mono hsub) fun u hu => a_pos (hsub hu)
  obtain ⟨K₁, h1⟩ := ha.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hc : ContinuousOn (fun u => E.a u ^ d / E.v d u) (Icc s t) :=
    ((E.lipschitz.continuousOn.pow d).mono hsub).div ((continuousOn_v hE).mono hsub)
      fun u hu => (v_pos hE (hsub hu)).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h2 : LipschitzOnWith (Real.toNNReal B) (fun u => Real.log (E.v d u)) (Icc s t) :=
    (convex_Icc s t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun u hu => (hasDerivAt_level hE (hsub hu)).hasDerivWithinAt) fun u hu => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hB u hu).trans (Real.le_coe_toNNReal B)
  refine ⟨Real.toNNReal B + (d + 1) * K₁, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have h3 := h1.dist_le_mul x hx y hy
  have h4 := h2.dist_le_mul x hx y hy
  have h5 : ∀ u ∈ Icc s t, Real.log (E.ell d u)
      = Real.log (E.v d u) - (d + 1) * Real.log (E.a u) := fun u hu => by
    change Real.log (E.v d u / E.a u ^ (d + 1)) = _
    rw [Real.log_div (v_pos hE (hsub hu)).ne' (pow_pos (a_pos (hsub hu)) _).ne', Real.log_pow]
    push_cast; rfl
  rw [h5 x hx, h5 y hy]
  rw [Real.dist_eq] at h3 h4 ⊢
  push_cast
  have h6 : Real.log (E.v d x) - (d + 1) * Real.log (E.a x)
      - (Real.log (E.v d y) - (d + 1) * Real.log (E.a y))
      = (Real.log (E.v d x) - Real.log (E.v d y)) - (d + 1) * (Real.log (E.a x) - Real.log (E.a y)) := by
    ring
  rw [h6]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d + 1)]
  have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ d + 1)
  linarith

/-- The variation of `log ℓ` is at most `C` times that of `log v`. -/
theorem regLog : RegLog := by
  intro d _ E hE hR
  obtain ⟨hV, C, t₁, ht₁, hC⟩ := hR
  obtain ⟨t₀, ht₀, h10, hl⟩ := exists_level hE hV ht₁
    (le_max_left (Real.log (E.v d t₁)) 1)
  refine ⟨t₀, ht₀, |C|, abs_nonneg _, (le_max_right _ _).trans_eq hl.symm, ?_⟩
  intro s hs t ht h0s hst
  have hsub : Icc s t ⊆ E.I := I_ordConnected.out hs ht
  have hlv : ∀ u ∈ Icc s t, 1 ≤ Real.log (E.v d u) := fun u hu =>
    ((le_max_right _ _).trans_eq hl.symm).trans (level_mono hE ht₀ (hsub hu) (h0s.trans hu.1))
  obtain ⟨K, hK⟩ := lipschitz_log_ell hE hs ht
  have hac : AbsolutelyContinuousOnInterval (fun u => Real.log (E.ell d u)) s t :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hst])
  let G : ℝ → ℝ := fun u => |C| * (E.a u ^ d / E.v d u / Real.log (E.v d u))
  have hG : ContinuousOn G (uIcc s t) := by
    rw [uIcc_of_le hst]
    refine continuousOn_const.mul (ContinuousOn.div (((E.lipschitz.continuousOn.pow d).mono hsub).div
      ((continuousOn_v hE).mono hsub) fun u hu => (v_pos hE (hsub hu)).ne') (fun u hu =>
        (hasDerivAt_level hE (hsub hu)).continuousAt.continuousWithinAt)
        fun u hu => (zero_lt_one.trans_le (hlv u hu)).ne')
  have h2 : ∀ᵐ u, u ∈ Ioc s t → ‖deriv (fun u => Real.log (E.ell d u)) u‖ ≤ G u := by
    filter_upwards [hC] with u hu hut
    have hut := Ioc_subset_Icc_self hut
    have hI := hsub hut
    have h3 := hu hI (h10.trans (h0s.trans hut.1))
    have h4 : deriv (fun s => Real.log (E.V d s).toReal) u = E.a u ^ d / E.v d u :=
      (hasDerivAt_level hE hI).deriv
    have h5 : 0 < E.a u ^ d / E.v d u := div_pos (pow_pos (a_pos hI) d) (v_pos hE hI)
    have h6 := zero_lt_one.trans_le (hlv u hut)
    have h7 : C / Real.log (E.V d u).toReal ≤ |C| / Real.log (E.v d u) :=
      div_le_div_of_nonneg_right (le_abs_self C) h6.le
    have h3 := h3.trans h7
    rw [h4, abs_div, abs_of_pos h5, div_le_iff₀ h5] at h3
    rw [Real.norm_eq_abs]
    refine h3.trans_eq ?_
    simp only [G]; ring
  have h3 := intervalIntegral.norm_integral_le_of_norm_le hst h2 hG.intervalIntegrable
  have h4 : ∫ u in s..t, G u = |C| * (Real.log (Real.log (E.v d t)) - Real.log (Real.log (E.v d s))) := by
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => |C| * Real.log (Real.log (E.v d u))) (f' := G) (a := s) (b := t)
      (fun u hu => ?_) hG.intervalIntegrable
    · rw [h5]; ring
    · rw [uIcc_of_le hst] at hu
      exact ((hasDerivAt_level hE (hsub hu)).log
        (zero_lt_one.trans_le (hlv u hu)).ne').const_mul _
  rw [hac.integral_deriv_eq_sub, h4] at h3
  exact h3

end Hyp

end UniverseBirth
