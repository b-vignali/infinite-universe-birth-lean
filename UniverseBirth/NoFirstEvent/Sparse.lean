/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Escape
public import UniverseBirth.Volume.OneBox

/-!
# Late events with few predecessors are rare

For a set `A` of possible events whose pasts all contain a set `P` disjoint from `A`, the mean number
of events in `A` with at most `K` predecessors is at most `m A` times the probability that `P`
contains at most `K` events. This replaces the Mecke formula of the article.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

local instance : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩

section general

variable {M : Type*} [MeasurableSpace M] {m : Measure M} {Ω : Type*} [MeasurableSpace Ω]
  {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set M}

lemma encard_iUnion_le_tsum {ι α : Type*} (s : ι → Set α) :
    ((⋃ i, s i).encard : ℝ≥0∞) ≤ ∑' i, ((s i).encard : ℝ≥0∞) := by
  simp only [← ENNReal.tsum_set_one]
  exact ENNReal.tsum_iUnion_le_tsum (fun _ => 1) s

lemma measurable_encard (hX : IsPoissonProcess m Pr X) {A : Set M} (hA : MeasurableSet A) :
    Measurable fun ω => ((X ω ∩ A).encard : ℝ≥0∞) :=
  (measurable_of_countable (ENat.toENNReal)).comp (hX.measurable_count A hA)

lemma lintegral_encard (hX : IsPoissonProcess m Pr X) {A : Set M} (hA : MeasurableSet A)
    (h : m A < ∞) : ∫⁻ ω, ((X ω ∩ A).encard : ℝ≥0∞) ∂Pr = m A := by
  have h1 : (fun ω => ((X ω ∩ A).encard : ℝ≥0∞)) =ᵐ[Pr]
      fun ω => ENNReal.ofReal ((X ω ∩ A).ncard : ℝ) := by
    filter_upwards [hX.ae_finite hA h] with ω hω
    rw [ENNReal.ofReal_natCast, ← hω.cast_ncard_eq]; simp
  rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal (integrable_ncard hX hA h)
    (Eventually.of_forall fun _ => Nat.cast_nonneg _), integral_ncard hX hA h,
    ENNReal.ofReal_toReal h.ne]

/-- A Poisson variable is rarely at most half of its mean. -/
lemma prob_few (hX : IsPoissonProcess m Pr X) {P : Set M} (hP : MeasurableSet P) (h : m P < ∞)
    {K : ℕ} (hK : 2 * (K : ℝ) ≤ (m P).toReal) :
    Pr {ω | (X ω ∩ P).encard ≤ K} ≤ ENNReal.ofReal (Real.exp (-((m P).toReal / 8))) := by
  set v := (m P).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have h1 : {ω | (X ω ∩ P).encard ≤ K} ⊆
      ⋃ n ∈ Finset.range (K + 1), {ω | (X ω ∩ P).encard = n} := by
    intro ω hω
    have hω : (X ω ∩ P).encard ≤ K := hω
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hω.trans_lt (ENat.coe_lt_top K)).ne
    rw [← hn] at hω
    exact mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le (by exact_mod_cast hω)), hn.symm⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ n ∈ Finset.range (K + 1), Pr {ω | (X ω ∩ P).encard = n}
      ≤ ENNReal.ofReal (Real.exp (K - v) * ((v / Real.exp 1) ^ n / n.factorial)) := by
    intro n hn
    rw [hX.law_count P hP h n, poissonMeasure_singleton]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn' : (n : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have h3 : ((m P).toNNReal : ℝ) = v := rfl
    rw [h3, div_pow, ← Real.exp_nat_mul, mul_one]
    have h4 : Real.exp (-v) ≤ Real.exp (K - v) / Real.exp n := by
      rw [← Real.exp_sub]; exact Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-v) * v ^ n / n.factorial
        ≤ Real.exp (K - v) / Real.exp n * v ^ n / n.factorial := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h5 : v / Real.exp 1 ≤ v * (3 / 8) := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    have := Real.exp_one_gt_d9
    nlinarith
  linarith

/-- Two disjoint regions. -/
lemma lintegral_few (hX : IsPoissonProcess m Pr X) {A P : Set M} (hA : MeasurableSet A)
    (hAf : m A < ∞) (hP : MeasurableSet P) (hPf : m P < ∞) (hd : Disjoint A P) {K : ℕ}
    (hK : 2 * (K : ℝ) ≤ (m P).toReal) :
    ∫⁻ ω, ((X ω ∩ A).encard : ℝ≥0∞) * {ω | (X ω ∩ P).encard ≤ K}.indicator 1 ω ∂Pr
      ≤ m A * ENNReal.ofReal (Real.exp (-((m P).toReal / 8))) := by
  have hi := hX.indep_count 2 ![A, P] (fun i => by fin_cases i <;> simp [hA, hP]) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, disjoint_comm])
  have hi2 := hi.indepFun (i := 0) (j := 1) (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hi2
  let g : ℕ∞ → ℝ≥0∞ := fun n => if n ≤ K then 1 else 0
  have h1 : {ω | (X ω ∩ P).encard ≤ K}.indicator (1 : Ω → ℝ≥0∞)
      = g ∘ fun ω => (X ω ∩ P).encard := by
    ext1 ω; simp [g, indicator_apply]
  have hg : Measurable g := measurable_of_countable _
  have hme := hX.measurable_count P hP
  have h2 : MeasurableSet {ω | (X ω ∩ P).encard ≤ K} := hme (MeasurableSet.of_discrete (s := Iic (K : ℕ∞)))
  have h3 := hi2.comp (measurable_of_countable ENat.toENNReal) hg
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (measurable_encard hX hA).aemeasurable
    (by rw [h1]; exact (hg.comp hme).aemeasurable) (by rw [h1]; exact h3),
    lintegral_encard hX hA hAf, lintegral_indicator_one h2]
  exact mul_le_mul_right (prob_few hX hP hPf hK) _

end general

open Expansion

variable {E : Expansion} {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
  [IsProbabilityMeasure Pr] {X : Ω → Set (E.Spacetime d)}

/-- The volume `∫_J a^d dt` of a time interval per unit of comoving space. -/
noncomputable def slab (E : Expansion) (d : ℕ) (J : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ s in E.I ∩ J, ENNReal.ofReal (E.a s ^ d)

/-- Late events with few predecessors: space is cut into small cells. -/
lemma lintegral_slab_few (hX : IsPoissonProcess (E.vol d) Pr X) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : slab E d J < ∞) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q)
    (hQf : volume Q < ∞) {K : ℕ} {e : ℝ}
    (P : EuclideanSpace ℝ (Fin d) → Set (E.Spacetime d))
    (hP : ∀ c, MeasurableSet (P c)) (hPf : ∀ c, E.vol d (P c) < ∞)
    (hPJ : ∀ c, ∀ p ∈ P c, p.time ∉ J)
    (hPpast : ∀ c, ∀ x : E.Spacetime d, x.time ∈ J → ‖x.position - c‖ ≤ 1 / 2 → P c ⊆ Iic x)
    (hK : ∀ c, 2 * (K : ℝ) ≤ (E.vol d (P c)).toReal) (he : ∀ c, e ≤ (E.vol d (P c)).toReal) :
    ∃ g : Ω → ℝ≥0∞, Measurable g ∧
      (∀ ω, (({x ∈ X ω | x.time ∈ J ∧ x.position ∈ Q ∧ (X ω ∩ Iic x).encard ≤ K}).encard : ℝ≥0∞)
        ≤ g ω) ∧
      ∫⁻ ω, g ω ∂Pr ≤ slab E d J * volume Q * ENNReal.ofReal (Real.exp (-(e / 8))) := by
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
  let b : ℕ → Set (EuclideanSpace ℝ (Fin d)) := disjointed fun i => Metric.ball (c i) (1 / 2)
  have hb : ∀ i, MeasurableSet (b i) := MeasurableSet.disjointed fun i => measurableSet_ball
  have hbd : Pairwise (Function.onFun Disjoint b) := disjoint_disjointed _
  have hbU : ⋃ i, b i = univ := by
    rw [iUnion_disjointed]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := hc.exists_dist_lt x (by norm_num : (0 : ℝ) < 1 / 2)
    exact mem_iUnion.2 ⟨i, hi⟩
  let A : ℕ → Set (E.Spacetime d) := fun i => {p | p.time ∈ J ∧ p.position ∈ Q ∩ b i}
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    (measurable_time hJ).inter (measurable_position (hQ.inter (hb i)))
  have hAv : ∀ i, E.vol d (A i) = slab E d J * volume (Q ∩ b i) := fun i =>
    vol_prod hJ (hQ.inter (hb i))
  have hAf : ∀ i, E.vol d (A i) < ∞ := fun i => by
    rw [hAv]; exact ENNReal.mul_lt_top hJf ((measure_mono inter_subset_left).trans_lt hQf)
  let g : ℕ → Ω → ℝ≥0∞ := fun i ω => ((X ω ∩ A i).encard : ℝ≥0∞) *
    {ω | (X ω ∩ P (c i)).encard ≤ K}.indicator 1 ω
  have hg : ∀ i, Measurable (g i) := fun i => (measurable_encard hX (hA i)).mul
    (measurable_one.indicator (hX.measurable_count _ (hP _)
      (MeasurableSet.of_discrete (s := Iic (K : ℕ∞)))))
  refine ⟨fun ω => ∑' i, g i ω, by
      simp only [ENNReal.tsum_eq_iSup_sum]
      exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun i _ => hg i, fun ω => ?_, ?_⟩
  · let S : ℕ → Set (E.Spacetime d) := fun i => {x ∈ X ω ∩ A i | (X ω ∩ Iic x).encard ≤ K}
    have h1 : {x ∈ X ω | x.time ∈ J ∧ x.position ∈ Q ∧ (X ω ∩ Iic x).encard ≤ K} ⊆ ⋃ i, S i := by
      rintro x ⟨h1, h2, h3, h4⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hbU ▸ mem_univ x.position)
      exact mem_iUnion.2 ⟨i, ⟨h1, h2, h3, hi⟩, h4⟩
    refine le_trans (by exact_mod_cast encard_le_encard h1) ((encard_iUnion_le_tsum S).trans ?_)
    refine tsum_le_tsum fun i => ?_
    rcases (S i).eq_empty_or_nonempty with h | ⟨x, hx, hxK⟩
    · rw [h]; simp
    · have h2 : ω ∈ {ω | (X ω ∩ P (c i)).encard ≤ K} := by
        refine (encard_le_encard (inter_subset_inter_right _ (hPpast (c i) x hx.2.1 ?_))).trans hxK
        have := disjointed_subset _ _ hx.2.2.2
        rw [Metric.mem_ball, dist_eq_norm] at this
        exact this.le
      simp only [g, indicator_of_mem h2, Pi.one_apply, mul_one]
      exact_mod_cast encard_le_encard (sep_subset _ _)
  · rw [lintegral_tsum fun i => (hg i).aemeasurable]
    have h2 : ∀ i, ∫⁻ ω, g i ω ∂Pr ≤
        slab E d J * volume (Q ∩ b i) * ENNReal.ofReal (Real.exp (-(e / 8))) := by
      intro i
      refine (lintegral_few hX (hA i) (hAf i) (hP _) (hPf _) ?_ (hK _)).trans ?_
      · exact Set.disjoint_left.2 fun p hp hp' => hPJ _ p hp' hp.1
      · rw [hAv]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
        have := he (c i)
        linarith
    refine (tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    refine mul_le_mul_left (mul_le_mul_right ?_ _) _
    rw [← measure_iUnion (fun i j hij => (hbd hij).mono inter_subset_right inter_subset_right)
      fun i => hQ.inter (hb i)]
    exact measure_mono (iUnion_subset fun i => inter_subset_left)

end UniverseBirth
