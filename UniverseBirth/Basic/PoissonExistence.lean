/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import TauCeti.Probability.PointProcess.Poisson.Simplicity
public import UniverseBirth.Basic.Translation

/-!
# Poisson processes exist

For a σ-finite measure without atoms on a standard Borel space there is a Poisson process in the
sense of `IsPoissonProcess`. The random measure is that of the library Tau Ceti; here it is read as
a random set. So the hypothesis on `X` in the theorems can be satisfied.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {M : Type u} [MeasurableSpace M]

/-- A σ-finite integer-valued measure with masses at most one counts its atoms. -/
lemma measure_eq_encard [StandardBorelSpace M] {ξ : Measure M} [SigmaFinite ξ]
    (h : ξ.IsIntegerValued) (h1 : ∀ x, ξ {x} ≤ 1) {A : Set M} (hA : MeasurableSet A) :
    ξ A = (({x | ξ {x} ≠ 0} ∩ A).encard : ℝ≥0∞) := by
  have hone : ∀ x : ξ.positiveSingletons, ξ {(x : M)} = 1 := fun x =>
    le_antisymm (h1 x) (h.one_le_apply ((Measure.mem_positiveSingletons_iff ξ x).1 x.2))
  have h2 := congrArg (fun ν : Measure M => ν A) h.eq_sum_smul_dirac
  simp only [Measure.sum_apply _ hA, Measure.smul_apply, Measure.dirac_apply' _ hA, hone,
    smul_eq_mul, one_mul] at h2
  rw [h2, tsum_subtype ξ.positiveSingletons (A.indicator (1 : M → ℝ≥0∞)), ← ENNReal.tsum_set_one,
    tsum_subtype ({x | ξ {x} ≠ 0} ∩ A) (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun x => ?_
  have hp : ξ.positiveSingletons = {x | ξ {x} ≠ 0} := ext fun x => ξ.mem_positiveSingletons_iff x
  rw [indicator_indicator, hp]
  rfl

/-- The natural number, or infinity, equal to an extended real number. -/
noncomputable def toENatFloor (x : ℝ≥0∞) : ℕ∞ := if x = ∞ then ⊤ else (⌊x.toNNReal⌋₊ : ℕ∞)

lemma measurable_toENatFloor : Measurable toENatFloor := by
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact (measurable_of_countable (Nat.cast : ℕ → ℕ∞)).comp
    (Nat.measurable_floor.comp ENNReal.measurable_toNNReal)

lemma toENatFloor_coe (n : ℕ∞) : toENatFloor (n : ℝ≥0∞) = n := by
  induction n with
  | top => simp [toENatFloor]
  | coe n => simp [toENatFloor]

/-- **From random measures to random sets.** -/
theorem exists_set [StandardBorelSpace M] {m : Measure M} [SigmaFinite m] [NullSingletonClass m]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure M}
    (hP : TauCeti.Probability.IsPoissonRandomMeasure P N m) :
    ∃ X : Ω → Set M, IsPoissonProcess m P X ∧ ∀ᵐ ω ∂P, X ω = {x | N ω {x} ≠ 0} := by
  classical
  have hgood : ∀ᵐ ω ∂P, SigmaFinite (N ω) ∧ (N ω).IsIntegerValued ∧ ∀ x, N ω {x} ≤ 1 := by
    filter_upwards [hP.ae_sigmaFinite, hP.ae_isIntegerValued, hP.ae_forall_singleton_le_one]
      with ξ h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨G, hG1, hG2, hG3⟩ : ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      ∀ ω ∈ G, SigmaFinite (N ω) ∧ (N ω).IsIntegerValued ∧ ∀ x, N ω {x} ≤ 1 := by
    obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
    refine ⟨Nᶜ, h2.compl, ?_, fun ξ hξ => ?_⟩
    · rw [ae_iff]; simpa using h3
    · by_contra hc; exact hξ (h1 hc)
  let X : Ω → Set M := fun ω => if ω ∈ G then {x | N ω {x} ≠ 0} else ∅
  have hX : ∀ ω ∈ G, ∀ A, MeasurableSet A → ((X ω ∩ A).encard : ℝ≥0∞) = N ω A := by
    intro ω hω A hA
    obtain ⟨h1, h2, h3⟩ := hG3 ω hω
    simp only [X, ite_eq_left hω]
    exact (measure_eq_encard h2 h3 hA).symm
  have hval : ∀ A, MeasurableSet A → (fun ω => toENatFloor (N ω A)) =ᵐ[P]
      fun ω => (X ω ∩ A).encard := by
    intro A hA
    filter_upwards [hG2] with ω hω
    rw [← hX ω hω A hA, toENatFloor_coe]
  have hN : ∀ A, MeasurableSet A → Measurable fun ω => N ω A := fun A hA =>
    (Measure.measurable_coe hA).comp hP.measurable
  refine ⟨X, ⟨fun A hA => ?_, fun A hA hf n => ?_, fun n A hA hd => ?_⟩, ?_⟩
  · have h1 : (fun ω => (X ω ∩ A).encard) = fun ω => if ω ∈ G then toENatFloor (N ω A) else 0 := by
      ext1 ω
      split_ifs with h
      · rw [← hX ω h A hA, toENatFloor_coe]
      · simp [X, h]
    rw [h1]
    exact Measurable.ite hG1 (measurable_toENatFloor.comp (hN A hA)) measurable_const
  · have h1 := hP.hasLaw hA hf
    have h2 := congrArg (fun ν : Measure ℝ≥0∞ => ν {(n : ℝ≥0∞)}) h1.map_eq
    rw [Measure.map_apply (hN A hA) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at h2
    have h3 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(n : ℝ≥0∞)} = {n} := by ext k; simp
    rw [h3] at h2
    rw [← h2]
    refine measure_congr ?_
    filter_upwards [hG2] with ω hω
    change (X ω ∩ A).encard = n ↔ N ω A = n
    rw [← hX ω hω A hA]
    exact_mod_cast Iff.rfl
  · have h1 := hP.iIndepFun_eval hA hd
    exact (h1.comp (fun _ => toENatFloor) fun _ => measurable_toENatFloor).congr
      fun i => hval _ (hA i)
  · filter_upwards [hG2] with ω hω
    simp only [X, ite_eq_left hω]

/-- **Existence of Poisson processes.** -/
theorem exists_poisson [StandardBorelSpace M] (m : Measure M) [SigmaFinite m]
    [NullSingletonClass m] : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
      (_ : IsProbabilityMeasure Pr) (X : Ω → Set M), IsPoissonProcess m Pr X := by
  obtain ⟨X, hX, -⟩ := exists_set (Measure.isPoissonRandomMeasure_poissonLaw m)
  exact ⟨Measure M, inferInstance, m.poissonLaw, inferInstance, X, hX⟩

/-! ### Sprinklings in an expansion -/

namespace Expansion

variable (E : Expansion) (d : ℕ)

instance : NullSingletonClass (E.vol d) := ⟨fun p => by
  refine measure_mono_null (t := {q | q.time ∈ ({p.time} : Set ℝ) ∧ q.position ∈ univ})
    (fun q hq => ⟨congrArg Spacetime.time hq, mem_univ _⟩) ?_
  rw [vol_prod (measurableSet_singleton _) .univ]
  have : (∫⁻ s in E.I ∩ {p.time}, ENNReal.ofReal (E.a s ^ d)) = 0 :=
    setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right Real.volume_singleton)
  rw [this, zero_mul]⟩

variable {E d}

/-- Finite pasts make the volume σ-finite. -/
lemma sigmaFinite_vol (h : E.FinitePasts d) : SigmaFinite (E.vol d) := by
  obtain ⟨Q, hQ, hcov⟩ := exists_cover (E := E) (d := d)
  refine Measure.sigmaFinite_of_countable (S := Iic '' Q) (hQ.image _) ?_ ?_
  · rintro _ ⟨q, -, rfl⟩; exact h q
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨q, hq, hpq⟩ := hcov p
    exact mem_sUnion.2 ⟨_, ⟨q, hq, rfl⟩, hpq⟩

/-- **Sprinklings exist**: the hypotheses of Theorems A and B on `X` can be satisfied. -/
theorem exists_sprinkling (h : E.FinitePasts d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω)
    (Pr : Measure Ω) (_ : IsProbabilityMeasure Pr) (X : Ω → Set (E.Spacetime d)),
    IsPoissonProcess (E.vol d) Pr X :=
  have := sigmaFinite_vol h
  exists_poisson (E.vol d)

end Expansion

end UniverseBirth
