/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Statements

/-!
# Poisson processes: finite and infinite counts

Almost surely, `X` has finitely many points in a set of finite measure and infinitely many in a
set of infinite measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

variable {M : Type*} [MeasurableSpace M] {m : Measure M} {Ω : Type*} [MeasurableSpace Ω]
  {Pr : Measure Ω} {X : Ω → Set M}

namespace IsPoissonProcess

lemma ae_finite [IsProbabilityMeasure Pr] (hX : IsPoissonProcess m Pr X) {A : Set M}
    (hA : MeasurableSet A) (h : m A < ∞) : ∀ᵐ ω ∂Pr, (X ω ∩ A).Finite := by
  have h1 : Pr (⋃ n : ℕ, {ω | (X ω ∩ A).encard = n}) = 1 := by
    rw [measure_iUnion]
    · simp only [hX.law_count A hA h]
      have := Measure.tsum_indicator_apply_singleton (poissonMeasure (m A).toNNReal) univ .univ
      simpa using this
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro ω a b
      exact hij (by exact_mod_cast (a : (X ω ∩ A).encard = i).symm.trans b)
    · exact fun n => hX.measurable_count A hA (measurableSet_singleton _)
  have h2 : MeasurableSet (⋃ n : ℕ, {ω | (X ω ∩ A).encard = n}) :=
    MeasurableSet.iUnion fun n => hX.measurable_count A hA (measurableSet_singleton _)
  filter_upwards [(mem_ae_iff_prob_eq_one h2).2 h1] with ω hω
  obtain ⟨n, hn⟩ := mem_iUnion.1 hω
  exact finite_of_encard_eq_coe hn

lemma ae_infinite (hX : IsPoissonProcess m Pr X) {A : Set M} {B : ℕ → Set M}
    (hB : ∀ j, MeasurableSet (B j)) (hBA : ∀ j, B j ⊆ A) (hfin : ∀ j, m (B j) < ∞)
    (hlim : Tendsto (fun j => m (B j)) atTop (𝓝 ∞)) : ∀ᵐ ω ∂Pr, (X ω ∩ A).Infinite := by
  have h1 : ∀ n : ℕ, ∀ᵐ ω ∂Pr, (X ω ∩ A).encard ≠ n := by
    intro n
    rw [ae_iff]
    have hr : Tendsto (fun j => (m (B j)).toReal) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [hlim.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := b)))] with j hj
      exact (ENNReal.ofReal_le_iff_le_toReal (hfin j).ne).1 hj.le
    have h2 : ∀ j, Pr {ω | ¬ (X ω ∩ A).encard ≠ n} ≤ ∑ i ∈ Finset.range (n + 1),
        poissonMeasure (m (B j)).toNNReal {i} := by
      intro j
      have h3 : {ω | ¬ (X ω ∩ A).encard ≠ n} ⊆
          ⋃ i ∈ Finset.range (n + 1), {ω | (X ω ∩ B j).encard = i} := by
        intro ω hω
        simp only [ne_eq, not_not, mem_ofPred_eq] at hω
        have h4 : (X ω ∩ B j).encard ≤ n := hω ▸ encard_le_encard (inter_subset_inter_right _ (hBA j))
        obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.1 (h4.trans_lt (ENat.coe_lt_top n)).ne
        rw [← hi] at h4
        exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le (by exact_mod_cast h4)), hi.symm⟩
      refine (measure_mono h3).trans ((measure_biUnion_finset_le _ _).trans ?_)
      exact Finset.sum_le_sum fun i _ => (hX.law_count _ (hB j) (hfin j) i).le
    have h5 : Tendsto (fun j => ∑ i ∈ Finset.range (n + 1),
        poissonMeasure (m (B j)).toNNReal {i}) atTop (𝓝 (∑ i ∈ Finset.range (n + 1), 0)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      simp only [poissonMeasure_singleton]
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h6 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp hr).div_const
        (i.factorial : ℝ)
      rw [zero_div] at h6
      refine h6.congr fun j => ?_
      simp only [Function.comp_apply, ENNReal.coe_toNNReal_eq_toReal]
      ring
    rw [Finset.sum_const_zero] at h5
    exact le_antisymm (ge_of_tendsto' h5 h2) zero_le
  filter_upwards [ae_all_iff.2 h1] with ω hω hf
  exact hω _ hf.cast_ncard_eq.symm

end IsPoissonProcess

end UniverseBirth
