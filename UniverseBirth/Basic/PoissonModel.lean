/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic
public import UniverseBirth.Basic.PoissonExistence
public import UniverseBirth.Volume.OneBox

/-!
# Two models of a Poisson process

* two processes `X₁ ⊆ X₂` with intensities `m₁ ≤ m₂` (superposition);
* for a finite intensity, a Poisson number of independent points.

Consequences for functions of finitely many points: equality in law, and monotonicity of the mean
in the intensity.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {M : Type u} [MeasurableSpace M]

/-- Superposition: a process and a larger one. -/
theorem exists_coupling [StandardBorelSpace M] (m₁ m₂ : Measure M) [IsFiniteMeasure m₂]
    [NullSingletonClass m₂] (h : m₁ ≤ m₂) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₁ X₂ : Ω → Set M), IsPoissonProcess m₁ P X₁ ∧ IsPoissonProcess m₂ P X₂ ∧
        ∀ᵐ ω ∂P, X₁ ω ⊆ X₂ ω := by
  have : IsFiniteMeasure m₁ := isFiniteMeasure_of_le m₂ h
  have : NullSingletonClass m₁ := ⟨fun x => measure_mono_null (t := {x}) le_rfl
    (le_antisymm ((h {x}).trans_eq (measure_singleton x)) zero_le)⟩
  let Λ : Fin 2 → Measure M := ![m₁, m₂ - m₁]
  have : ∀ i, IsFiniteMeasure (Λ i) := by
    intro i; fin_cases i
    · exact ‹IsFiniteMeasure m₁›
    · exact inferInstanceAs (IsFiniteMeasure (m₂ - m₁))
  let P : Measure (Fin 2 → Measure M) := Measure.pi fun i => (Λ i).poissonLaw
  have hev : ∀ i, TauCeti.Probability.IsPoissonRandomMeasure P (fun ω => ω i) (Λ i) := by
    intro i
    refine (Measure.isPoissonRandomMeasure_poissonLaw (Λ i)).of_identDistrib
      (measurable_pi_apply i) ⟨measurable_id.aemeasurable, (measurable_pi_apply i).aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact ((measurePreserving_eval (fun i => (Λ i).poissonLaw) i).map_eq).symm
  have hind : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → Measure M) => ω i) P :=
    iIndepFun_pi (μ := fun i => (Λ i).poissonLaw) (X := fun _ => id) fun _ => aemeasurable_id
  have hsum := TauCeti.Probability.isPoissonRandomMeasure_finsetSum (s := Finset.univ)
    (fun i _ => hev i) (hind.precomp Subtype.val_injective)
  have hΛ : ∑ i, Λ i = m₂ := by
    rw [Fin.sum_univ_two]
    change m₁ + (m₂ - m₁) = m₂
    rw [add_comm]; exact Measure.sub_add_cancel_of_le h
  rw [hΛ] at hsum
  obtain ⟨X₁, h1, h1'⟩ := exists_set (m := m₁) (hev 0)
  obtain ⟨X₂, h2, h2'⟩ := exists_set hsum
  refine ⟨_, inferInstance, P, inferInstance, X₁, X₂, h1, h2, ?_⟩
  filter_upwards [h1', h2'] with ω e1 e2
  rw [e1, e2]
  intro x hx
  have hx' : ω 0 {x} ≠ 0 := hx
  change (∑ i, ω i) {x} ≠ 0
  rw [Fin.sum_univ_two, Measure.add_apply]
  exact fun h0 => hx' (add_eq_zero.1 h0).1

/-- A Poisson number of independent points. -/
theorem exists_iid [StandardBorelSpace M] (m : Measure M) [IsFiniteMeasure m] [NeZero m]
    [NullSingletonClass m] :
    ∃ X : ℕ × (ℕ → M) → Set M, IsPoissonProcess m ((poissonMeasure (m univ).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => (m univ)⁻¹ • m)) X ∧
      ∀ᵐ p ∂((poissonMeasure (m univ).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => (m univ)⁻¹ • m)), X p = range fun i : Fin p.1 => p.2 i := by
  classical
  set P := (poissonMeasure (m univ).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => (m univ)⁻¹ • m)
  let N : ℕ × (ℕ → M) → Measure M := fun p => ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
  have hN : Measurable N := by
    refine measurable_from_prod_countable_right fun n => ?_
    change Measurable fun y : ℕ → M => ∑ i ∈ Finset.range n, Measure.dirac (y i)
    exact Finset.measurable_fun_sum _ fun i _ =>
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hlaw : m.finitePoissonLawOf = P.map N := by
    rw [Measure.finitePoissonLawOf_def, TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi]
  have h1 : TauCeti.Probability.IsPoissonRandomMeasure m.finitePoissonLawOf id m :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun f hf => Measure.laplaceFunctional_finitePoissonLawOf m hf
  have h2 : TauCeti.Probability.IsPoissonRandomMeasure P N m :=
    h1.of_identDistrib hN ⟨measurable_id.aemeasurable, hN.aemeasurable, by rw [Measure.map_id, hlaw]⟩
  obtain ⟨X, hX, hX'⟩ := exists_set h2
  refine ⟨X, hX, hX'.mono fun p hp => ?_⟩
  rw [hp]
  ext x
  have hsum : N p {x} = ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i) {x} := by
    simp only [N, FunLike.coe_sum, Finset.sum_apply]
  simp only [mem_ofPred_eq, hsum, Measure.dirac_apply' _
    (measurableSet_singleton x), ne_eq, Finset.sum_eq_zero_iff, not_forall, mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨⟨i, Finset.mem_range.1 hi⟩, ?_⟩
    by_contra hc
    exact h (indicator_of_notMem (fun h' => hc h') _)
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_range.2 i.2, ?_⟩
    rw [indicator_of_mem (show p.2 i ∈ ({x} : Set M) from hi)]
    exact one_ne_zero

/-! ### Functions of finitely many points -/

/-- A function of finite sets that is a measurable function of a list of the points. -/
def LawF (F : Set M → ℝ) : Prop := ∀ n, Measurable fun v : Fin n → M => F (range v)

section Law

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω}
  {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr']

/-- Equality in law. -/
theorem identDistrib_law {M' : Type*} [MeasurableSpace M'] [StandardBorelSpace M'] [Nonempty M']
    {m : Measure M} {m' : Measure M'} {X : Ω → Set M} {X' : Ω' → Set M'}
    (hX : IsPoissonProcess m Pr X) (hX' : IsPoissonProcess m' Pr' X') {Φ : M → M'}
    (hΦ : MeasurableEmbedding Φ) {B' : Set M'} (hB' : MeasurableSet B') (hfin : m' B' < ∞)
    (hm : ∀ A ⊆ B', MeasurableSet A → m (Φ ⁻¹' A) = m' A) {F : Set M → ℝ} {F' : Set M' → ℝ}
    (hF' : LawF F') (hFF' : ∀ S : Set M, S.Finite → F' (Φ '' S) = F S) :
    IdentDistrib (fun ω => F (X ω ∩ Φ ⁻¹' B')) (fun ω => F' (X' ω ∩ B')) Pr Pr' := by
  obtain ⟨G, c, c', hG, hc, hc', hlaw, h1, h2⟩ := law_eq hX hX' hΦ hB' hfin hm hF' hFF'
  have h3 : IdentDistrib (G ∘ c) (G ∘ c') Pr Pr' :=
    (IdentDistrib.mk hc.aemeasurable hc'.aemeasurable hlaw).comp hG
  exact (IdentDistrib.of_ae_eq (hG.comp hc).aemeasurable (Filter.EventuallyEq.symm h1)).symm.trans
    (h3.trans (IdentDistrib.of_ae_eq (hG.comp hc').aemeasurable (Filter.EventuallyEq.symm h2)))

/-- Equality in law on the same space. -/
theorem identDistrib_law' [StandardBorelSpace M] {m m' : Measure M} {X : Ω → Set M}
    {X' : Ω' → Set M} (hX : IsPoissonProcess m Pr X) (hX' : IsPoissonProcess m' Pr' X')
    {B : Set M} (hB : MeasurableSet B) (hfin : m' B < ∞)
    (hm : ∀ A ⊆ B, MeasurableSet A → m A = m' A) {F : Set M → ℝ} (hF : LawF F) :
    IdentDistrib (fun ω => F (X ω ∩ B)) (fun ω => F (X' ω ∩ B)) Pr Pr' := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have h0 : ∀ S : Set M, S = ∅ := fun S => eq_empty_of_isEmpty S
    simp only [h0]
    refine ⟨aemeasurable_const, aemeasurable_const, ?_⟩
    rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  · exact identDistrib_law hX hX' MeasurableEmbedding.id hB hfin hm hF fun S _ => by simp

omit [IsProbabilityMeasure Pr] in
lemma IsPoissonProcess.restrict {m : Measure M} {X : Ω → Set M} (hX : IsPoissonProcess m Pr X)
    {B : Set M} (hB : MeasurableSet B) :
    IsPoissonProcess (m.restrict B) Pr fun ω => X ω ∩ B where
  measurable_count A hA := by
    simp only [inter_assoc]; exact hX.measurable_count _ (hB.inter hA)
  law_count A hA h n := by
    rw [Measure.restrict_apply hA, inter_comm] at h ⊢
    simp only [inter_assoc]; exact hX.law_count _ (hB.inter hA) h n
  indep_count n A hA hd := by
    simp only [inter_assoc]
    exact hX.indep_count n (fun i => B ∩ A i) (fun i => hB.inter (hA i)) fun i j hij =>
      (hd hij).mono inter_subset_right inter_subset_right

/-- **More points, smaller mean**, for a decreasing function of the set of points. -/
theorem integral_anti [StandardBorelSpace M] {m₁ m₂ : Measure M} [NullSingletonClass m₂]
    {X₁ : Ω → Set M} {X₂ : Ω' → Set M} (h1 : IsPoissonProcess m₁ Pr X₁)
    (h2 : IsPoissonProcess m₂ Pr' X₂) {B : Set M} (hB : MeasurableSet B) (hfin : m₂ B < ∞)
    (hm : ∀ A ⊆ B, MeasurableSet A → m₁ A ≤ m₂ A) {F : Set M → ℝ} (hF : LawF F)
    (hanti : ∀ S T : Set M, T.Finite → T ⊆ B → S ⊆ T → F T ≤ F S)
    (hi1 : Integrable (fun ω => F (X₁ ω ∩ B)) Pr) (hi2 : Integrable (fun ω => F (X₂ ω ∩ B)) Pr') :
    ∫ ω, F (X₂ ω ∩ B) ∂Pr' ≤ ∫ ω, F (X₁ ω ∩ B) ∂Pr := by
  have : IsFiniteMeasure (m₂.restrict B) := isFiniteMeasure_restrict.2 hfin.ne
  have hle : m₁.restrict B ≤ m₂.restrict B := Measure.le_iff.2 fun A hA => by
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact hm _ inter_subset_right (hA.inter hB)
  obtain ⟨Ω₀, _, P, _, Y₁, Y₂, hY1, hY2, hsub⟩ := exists_coupling _ _ hle
  have hr : ∀ m : Measure M, ∀ A ⊆ B, MeasurableSet A → m A = m.restrict B A := fun m A hAB hA => by
    rw [Measure.restrict_apply hA, inter_eq_self_of_subset_left hAB]
  have hf1 : m₁ B < ∞ := lt_of_le_of_lt (hm B le_rfl hB) hfin
  have e1 := identDistrib_law' h1 hY1 hB (by rw [← hr _ B le_rfl hB]; exact hf1) (hr m₁) hF
  have e2 := identDistrib_law' h2 hY2 hB (by rw [← hr _ B le_rfl hB]; exact hfin) (hr m₂) hF
  rw [e1.integral_eq, e2.integral_eq]
  refine integral_mono_ae (e2.integrable_iff.1 hi2) (e1.integrable_iff.1 hi1) ?_
  filter_upwards [hsub, hY2.ae_finite hB (by rw [← hr _ B le_rfl hB]; exact hfin)] with ω h h'
  exact hanti _ _ h' inter_subset_right (inter_subset_inter_left _ h)

end Law

end UniverseBirth
