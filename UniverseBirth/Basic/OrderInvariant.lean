/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.LinearExtension.Contraction

/-!
# Order-invariant measures (Definition 1.1) and the averaging over `Ξ_K`
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace UniverseBirth

open Classical

variable {P : Type*} [PartialOrder P]

/-- `Ξ_k = {x_1, …, x_k}`; the births are indexed from `0`. -/
def Xi (k : ℕ) (ω : ℕ → P) : Set P := ω '' Set.Iio k

/-- **Definition 1.1.** `μ` is the law of a random sequence of distinct elements of `P` such that,
for every `k`, (1) `Ξ_k` contains every predecessor of each of its elements, and (2) conditionally
on `Ξ_k`, the order `(x_1, …, x_k)` is uniform among the orders of `Ξ_k` compatible with that of
`P`. The article applies it to countably infinite orders with finite pasts. These properties are not
assumed here; in Theorems A and B they hold for almost every sprinkling. Condition (2) has its usual
meaning when `P` is countable with measurable singletons. -/
structure IsOrderInvariant [MeasurableSpace P] (μ : Measure (ℕ → P)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  distinct : ∀ᵐ ω ∂μ, Function.Injective ω
  lower : ∀ᵐ ω ∂μ, ∀ k, IsLowerSet (Xi k ω)
  uniform : ∀ (k : ℕ) (D : Finset P), μ {ω | Xi k ω = D} ≠ 0 → ∀ w ∈ LinExt k D,
    μ[{ω | ∀ i : Fin k, ω i = w i} | {ω | Xi k ω = D}] = ((LinExt k D).ncard : ℝ≥0∞)⁻¹

omit [PartialOrder P] in
lemma Xi_eq_range (k : ℕ) (ω : ℕ → P) : Xi k ω = range fun i : Fin k => ω i := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩

omit [PartialOrder P] in
lemma Xi_finite (k : ℕ) (ω : ℕ → P) : (Xi k ω).Finite := (Set.finite_Iio k).image _

/-- Under (1), the first `k` births form a compatible order of `Ξ_k`. -/
lemma prefix_mem {k : ℕ} {D : Finset P} {ω : ℕ → P} (hi : Function.Injective ω)
    (hl : ∀ k, IsLowerSet (Xi k ω)) (hD : Xi k ω = D) :
    (fun i : Fin k => ω i) ∈ LinExt k D := by
  refine ⟨fun a b h => Fin.ext (hi h), by rw [← Xi_eq_range, hD], fun a b hab => ?_⟩
  have h : ω a ∈ Xi (b + 1) ω := hl (b + 1) hab.le ⟨b, Nat.lt_succ_self _, rfl⟩
  obtain ⟨c, hc, hca⟩ := h
  have hc' : c = a := hi hca
  have hc1 : c < b + 1 := hc
  have hne : (a : ℕ) ≠ b := fun h => hab.ne (congrArg ω h)
  exact Fin.lt_def.2 (by omega)

section measure
variable [Countable P] [MeasurableSpace P] [DiscreteMeasurableSpace P]

omit [PartialOrder P] in
lemma measurableSet_Xi (k : ℕ) (D : Finset P) : MeasurableSet {ω : ℕ → P | Xi k ω = D} := by
  have hm : Measurable fun ω : ℕ → P => fun i : Fin k => ω i  := by fun_prop
  have : {ω : ℕ → P | Xi k ω = D}
      = (fun ω : ℕ → P => fun i : Fin k => ω i) ⁻¹' {w | range w = (D : Set P)} := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, Xi_eq_range]
  rw [this]
  exact hm (Set.to_countable _).measurableSet

omit [PartialOrder P] in
lemma measurableSet_prefix {k : ℕ} (w : Fin k → P) :
    MeasurableSet {ω : ℕ → P | ∀ i : Fin k, ω i = w i} := by
  have : {ω : ℕ → P | ∀ i : Fin k, ω i = w i}
      = ⋂ i : Fin k, (fun ω : ℕ → P => ω i) ⁻¹' {w i} := by ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply (i : ℕ) (measurableSet_singleton (w i))

variable {μ : Measure (ℕ → P)}

/-- Given `Ξ_k = D`, the first birth has law `p_D`. -/
lemma first_birth (h : IsOrderInvariant μ) {k : ℕ} (hk : 0 < k) {D : Finset P} (hD : D.card = k)
    (x : P) : μ ({ω | Xi k ω = D} ∩ {ω | ω 0 = x})
      = ENNReal.ofReal (firstProb D x) * μ {ω | Xi k ω = D} := by
  have := h.isProbabilityMeasure
  subst hD
  by_cases h0 : μ {ω | Xi D.card ω = D} = 0
  · rw [h0, mul_zero]; exact measure_mono_null inter_subset_left h0
  set S := LinExt D.card D ∩ {w | ∃ h : 0 < D.card, w ⟨0, h⟩ = x}
  have hS : S.Finite := (LinExt_finite _ _).subset inter_subset_left
  have e : ({ω | Xi D.card ω = D} ∩ {ω | ω 0 = x} : Set (ℕ → P))
      =ᵐ[μ] ⋃ w ∈ hS.toFinset, {ω | Xi D.card ω = D} ∩ {ω | ∀ i : Fin D.card, ω i = w i} := by
    filter_upwards [h.distinct, h.lower] with ω h1 h2
    constructor
    · rintro ⟨a, b⟩
      exact mem_iUnion₂.2 ⟨fun i => ω i, hS.mem_toFinset.2 ⟨prefix_mem h1 h2 a, hk, b⟩, a, fun _ => rfl⟩
    · intro hh
      obtain ⟨w, hw, a, b⟩ := mem_iUnion₂.1 hh
      obtain ⟨-, _, hx⟩ := hS.mem_toFinset.1 hw
      exact ⟨a, (b ⟨0, hk⟩).trans hx⟩
  rw [measure_congr e, measure_biUnion_finset]
  · have hw : ∀ w ∈ hS.toFinset, μ ({ω | Xi D.card ω = D} ∩ {ω | ∀ i : Fin D.card, ω i = w i})
        = ((LinExt D.card D).ncard : ℝ≥0∞)⁻¹ * μ {ω | Xi D.card ω = D} := by
      intro w hw
      rw [← h.uniform _ D h0 w (hS.mem_toFinset.1 hw).1,
        cond_mul_eq_inter (measurableSet_Xi _ _)]
    rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Set.ncard_eq_toFinset_card _ hS, firstProb,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast ncard_LinExt_pos D),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
  · intro w _ w' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, a⟩ ⟨-, b⟩
    exact hne (funext fun i => (a i).symm.trans (b i))
  · exact fun w _ => (measurableSet_Xi _ _).inter (measurableSet_prefix w)

/-- Averaging over `Ξ_K`: if the first birth lies in `S` with probability more than `1/2`, then
for every `K` some down-set `D` of size `K` gives to `S` a probability at least `1/2`. -/
theorem exists_downset (h : IsOrderInvariant μ) {S : Set P} (hS : 1 / 2 < μ {ω | ω 0 ∈ S})
    {K : ℕ} (hK : 0 < K) :
    ∃ D : Finset P, D.card = K ∧ IsLowerSet (D : Set P) ∧
      1 / 2 ≤ ∑ x ∈ D with x ∈ S, firstProb D x := by
  have := h.isProbabilityMeasure
  by_contra hcon
  push Not at hcon
  refine absurd hS (not_lt.2 ?_)
  have hD : ∀ D : Finset P, μ ({ω | Xi K ω = D} ∩ {ω | ω 0 ∈ S})
      ≤ 1 / 2 * μ {ω | Xi K ω = D} := by
    intro D
    by_cases h0 : μ {ω | Xi K ω = D} = 0
    · rw [h0, mul_zero]; exact (measure_mono_null inter_subset_left h0).le
    obtain ⟨ω, hω, h1, h2⟩ : ∃ ω : ℕ → P, Xi K ω = (D : Set P) ∧ Function.Injective ω ∧ ∀ k, IsLowerSet (Xi k ω) := by
      have hf : ∃ᵐ ω ∂μ, Xi K ω = (D : Set P) := fun hn => h0 (by
        have := ae_iff.1 hn
        simpa using this)
      obtain ⟨ω, a, b, c⟩ := (hf.and_eventually (h.distinct.and h.lower)).exists
      exact ⟨ω, a, b, c⟩
    have hc : D.card = K := by
      have hh := prefix_mem h1 h2 hω
      rw [← Set.ncard_coe_finset, ← hω, Xi, Set.ncard_image_of_injective _ h1,
        ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    have hlt := hcon D hc (hω ▸ h2 K)
    have hsub : ({ω | Xi K ω = D} ∩ {ω | ω 0 ∈ S} : Set (ℕ → P))
        ⊆ ⋃ x ∈ D.filter (· ∈ S), {ω | Xi K ω = D} ∩ {ω | ω 0 = x} := by
      rintro ω ⟨a, b⟩
      have : ω 0 ∈ (D : Set P) := by
        rw [← show Xi K ω = D from a]; exact ⟨0, hK, rfl⟩
      exact mem_biUnion (x := ω 0) (Finset.mem_filter.2 ⟨this, b⟩) ⟨a, rfl⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [Finset.sum_congr rfl fun x _ => first_birth h hK hc x, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun x _ => firstProb_nonneg D x]
    gcongr
    refine (ENNReal.ofReal_le_ofReal hlt.le).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hcov : ({ω | ω 0 ∈ S} : Set (ℕ → P)) ⊆ ⋃ D : Finset P, {ω | Xi K ω = D} ∩ {ω | ω 0 ∈ S} :=
    fun ω hω => mem_iUnion.2 ⟨(Xi_finite K ω).toFinset, by simp, hω⟩
  calc μ {ω | ω 0 ∈ S} ≤ ∑' D : Finset P, μ ({ω | Xi K ω = D} ∩ {ω | ω 0 ∈ S}) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' D : Finset P, 1 / 2 * μ {ω | Xi K ω = D} := tsum_le_tsum hD
    _ = 1 / 2 * μ (⋃ D : Finset P, {ω | Xi K ω = D}) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion _ fun D => measurableSet_Xi K D]
        intro D D' hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω a b
        exact hne (Finset.coe_injective ((show Xi K ω = D from a).symm.trans b))
    _ ≤ 1 / 2 := by
        refine (mul_le_mul_right prob_le_one _).trans_eq (mul_one _)

end measure

end UniverseBirth
