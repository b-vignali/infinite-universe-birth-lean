/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.Cutoff
public import UniverseBirth.Volume.UpperBoundBoxes

/-!
# The choice of a grid

An inequality that holds on average over the position of a grid holds for one position.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

/-- Some position of the grid is at least as good as the average. -/
lemma exists_offset {α : ℝ} (hα : 0 < α) {Φ : Mink d → ℝ} (hΦ : Integrable Φ) {N : Set (Mink d)}
    (hN : ∀ c, Φ c ≠ 0 → c ∈ N) {K : Finset (Idx d)}
    (hK : ∀ k, ∀ c ∈ halfBox α α, tile α α k + c ∈ N → k ∈ K) :
    ∃ g ∈ (halfBox α α : Set (Mink d)), α ^ (d + 1) * ∑ k ∈ K, Φ (tile α α k + g) ≤ ∫ c, Φ c := by
  classical
  have hinj : Function.Injective (tile α α : Idx d →+ Mink d) := by
    intro j k hjk
    obtain ⟨i, -, hi⟩ := existsUnique_tile hα hα (-tile α α j : Mink d)
    have h0 : (0 : Mink d) ∈ halfBox α α := ⟨⟨le_rfl, hα⟩, fun i => ⟨by
      change -(α / 2) ≤ (0 : ℝ); linarith, by change (0 : ℝ) < α / 2; linarith⟩⟩
    have h1 := hi j (by change _ ∈ _; rwa [add_neg_cancel])
    have h2 := hi k (by change _ ∈ _; rwa [hjk, add_neg_cancel])
    exact h1.trans h2.symm
  let e : Idx d ≃ (tile α α : Idx d →+ Mink d).range := Equiv.ofInjective _ hinj
  have hF := isAddFundamentalDomain (d := d) hα hα
  have hC : Countable (tile α α : Idx d →+ Mink d).range := e.symm.injective.countable
  have hi : ∀ k : Idx d, Integrable fun a => Φ (tile α α k + a) := fun k => hΦ.comp_add_left _
  have h1 : ∫ c, Φ c = ∫ a in halfBox α α, ∑ k ∈ K, Φ (tile α α k + a) := by
    rw [hF.integral_eq_tsum'' Φ hΦ, ← e.tsum_eq, integral_finsetSum _ fun k _ => (hi k).integrableOn]
    refine tsum_eq_sum fun k hk => ?_
    refine (setIntegral_congr_fun (measurableSet_halfBox α α) (g := fun _ => 0) fun a ha => ?_).trans
      (by simp)
    by_contra hne
    exact hk (hK k a ha (hN _ hne))
  have hv : volume (halfBox α α : Set (Mink d)) = ENNReal.ofReal (α ^ (d + 1)) := by
    rw [volume_halfBox, ← ENNReal.ofReal_pow hα.le, ← ENNReal.ofReal_mul hα.le, pow_succ']
  have hp : 0 < α ^ (d + 1) := by positivity
  obtain ⟨g, hg, h2⟩ := exists_le_setAverage (μ := volume) (s := (halfBox α α : Set (Mink d)))
    (f := fun a => ∑ k ∈ K, Φ (tile α α k + a)) (by rw [hv]; simpa using hp)
    (by rw [hv]; exact ENNReal.ofReal_ne_top) (integrable_finsetSum _ fun k _ => (hi k)).integrableOn
  refine ⟨g, hg, ?_⟩
  rw [h1]
  rw [setAverage_eq, Measure.real, hv, ENNReal.toReal_ofReal hp.le, smul_eq_mul] at h2
  have := mul_le_mul_of_nonneg_left h2 hp.le
  rwa [mul_inv_cancel_left₀ hp.ne'] at this

/-- The exchange of the two integrals. -/
lemma integral_exchange {χ : Mink d → ℝ} (hχ : Continuous χ) (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (hχi : Integrable χ)
    {u : Mink d → ℝ} (hu : Measurable u) (hu0 : ∀ v, 0 ≤ u v) {C : ℝ} (huC : ∀ v, u v ≤ C)
    (hui : Integrable u) {N : Set (Mink d)} (hN : MeasurableSet N) (hNf : volume N < ∞)
    {s : Mink d → ℝ} (hs : Measurable s) {S : ℝ} (hs0 : ∀ c ∈ N, 0 ≤ s c) (hsS : ∀ c ∈ N, s c ≤ S)
    {h : Mink d → Mink d} (hh : Measurable h) :
    Integrable (fun c => N.indicator (fun c => s c * ∫ v, χ (v - c) * (u v - u (v + h c))) c) ∧
    Integrable (fun v => u v * ∫ c in N, s c * (χ (v - c) - χ (v - h c - c))) ∧
    ∫ c, N.indicator (fun c => s c * ∫ v, χ (v - c) * (u v - u (v + h c))) c =
      ∫ v, u v * ∫ c in N, s c * (χ (v - c) - χ (v - h c - c)) := by
  let f : Mink d × Mink d → ℝ := fun q =>
    (N.indicator s q.1 * (χ (q.2 - q.1) - χ (q.2 - h q.1 - q.1))) * u q.2
  have hsm : Measurable (N.indicator s) := hs.indicator hN
  have hsb : ∀ c, |N.indicator s c| ≤ N.indicator (fun _ => S) c := fun c => by
    by_cases hc : c ∈ N
    · rw [indicator_of_mem hc, indicator_of_mem hc, abs_of_nonneg (hs0 c hc)]; exact hsS c hc
    · rw [indicator_of_notMem hc, indicator_of_notMem hc, abs_zero]
  have hfm : Measurable f := by
    refine ((hsm.comp measurable_fst).mul (((hχ.measurable.comp
      (measurable_snd.sub measurable_fst))).sub (hχ.measurable.comp
      ((measurable_snd.sub (hh.comp measurable_fst)).sub measurable_fst)))).mul
      (hu.comp measurable_snd)
  have hfi : Integrable f (volume.prod volume) := by
    have h1 : Integrable (fun q : Mink d × Mink d => N.indicator (fun _ => S) q.1 * u q.2)
        (volume.prod volume) :=
      Integrable.mul_prod ((integrable_indicator_iff hN).2 (integrableOn_const hNf.ne)) hui
    refine h1.mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hu0 _)]
    refine mul_le_mul_of_nonneg_right ?_ (hu0 _)
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hsb _)
    exact abs_le.2 ⟨by linarith [hχ0 (q.2 - q.1), hχ1 (q.2 - h q.1 - q.1)],
      by linarith [hχ1 (q.2 - q.1), hχ0 (q.2 - h q.1 - q.1)]⟩
  have hint : ∀ a b : Mink d, Integrable fun v => χ (v - a) * u (v + b) := fun a b => by
    refine (hχi.comp_sub_right a).mul_bdd (c := C)
      (hu.comp (measurable_add_const b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (hu0 _)]; exact huC _
  have h1 : ∀ c, N.indicator (fun c => s c * ∫ v, χ (v - c) * (u v - u (v + h c))) c =
      ∫ v, f (c, v) := by
    intro c
    by_cases hc : c ∈ N
    · have e1 : ∫ v, χ (v - c) * (u v - u (v + h c)) =
          (∫ v, χ (v - c) * u v) - ∫ v, χ (v - h c - c) * u v := by
        have e2 : ∫ v, χ (v - h c - c) * u v = ∫ v, χ (v - c) * u (v + h c) := by
          rw [← integral_add_right_eq_self _ (h c)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun v => by
            change χ (v + h c - h c - c) * _ = _; rw [add_sub_cancel_right])
        rw [e2, ← integral_sub (by simpa using hint c 0) (hint c (h c))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun v => mul_sub _ _ _)
      have e3 : Integrable fun v => χ (v - h c - c) * u v := by
        have := hint (c + h c) 0
        simp only [add_zero] at this
        refine this.congr (Filter.Eventually.of_forall fun v => ?_)
        change χ (v - (c + h c)) * _ = _
        congr 2; abel
      rw [indicator_of_mem hc, e1, ← integral_sub (by simpa using hint c 0) e3, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      change _ = N.indicator s c * _ * u v
      rw [indicator_of_mem hc]; ring
    · rw [indicator_of_notMem hc]
      refine (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)).symm
      change N.indicator s c * _ * u v = 0
      rw [indicator_of_notMem hc]; ring
  suffices h2 : ∀ v, ∫ c, f (c, v) = u v * ∫ c in N, s c * (χ (v - c) - χ (v - h c - c)) by
    refine ⟨hfi.integral_prod_left.congr (Filter.Eventually.of_forall fun c => (h1 c).symm),
      hfi.integral_prod_right.congr (Filter.Eventually.of_forall h2), ?_⟩
    simp only [h1]
    rw [integral_integral_swap (f := fun c v => f (c, v)) hfi]
    exact integral_congr_ae (Filter.Eventually.of_forall h2)
  intro v
  rw [← integral_const_mul, ← integral_indicator hN]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  change N.indicator s c * _ * u v = _
  by_cases hc : c ∈ N
  · rw [indicator_of_mem hc, indicator_of_mem hc]; ring
  · rw [indicator_of_notMem hc, indicator_of_notMem hc]; ring

end UniverseBirth
