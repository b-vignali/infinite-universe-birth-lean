/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.OrderInvariant

/-!
# Statements of Theorems A and B

They are Theorems A and B of the article *How the expansion of space shapes order-invariant
and Gibbs measures on sprinkled causal sets*. This file contains
the definitions, the few lemmas needed to write them, and the statements: `TheoremA`, `TheoremB1` and
`TheoremB2` are propositions, proved in `NoFirstEvent/TheoremA.lean`, `Threshold/TheoremB1.lean` and
`Horizon/TheoremB2.lean`. The same definitions are repeated in `Challenge.lean` at the root.

Everything is written in proper time `t`, directly from the metric `-dt² + a(t)² |dx|²`:
* the volume element is `a(t)^d dt dx`;
* `(t, x)` precedes `(t', x')` when `t ≤ t'` and light, whose comoving speed is `1 / a`, has the
  time to go from `x` to `x'`, that is `|x' - x| ≤ ∫_t^{t'} ds / a(s) = η(t') - η(t)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

/-! ### Expanding universes -/

/-- A spatially flat universe with metric `-dt² + a(t)² |dx|²`. Proper time runs over the open
interval `(tmin, tmax)`, which may be bounded or not on each side; `a` is positive and locally
Lipschitz there, and it need not increase. The values of `a` outside the interval are irrelevant. -/
structure Expansion where
  tmin : EReal
  tmax : EReal
  a : ℝ → ℝ
  nonempty : ∃ t : ℝ, tmin < t ∧ (t : EReal) < tmax
  pos : ∀ t : ℝ, tmin < t → (t : EReal) < tmax → 0 < a t
  lipschitz : LocallyLipschitzOn {t : ℝ | tmin < t ∧ (t : EReal) < tmax} a

namespace Expansion

variable (E : Expansion) (d : ℕ)

/-- The interval of proper time. -/
def I : Set ℝ := {t : ℝ | E.tmin < t ∧ (t : EReal) < E.tmax}

/-- The conformal time elapsed between `s` and `t`, `η(t) - η(s) = ∫_s^t du / a(u)`. -/
noncomputable def eta (s t : ℝ) : ℝ := ∫ u in s..t, (E.a u)⁻¹

/-- The spacetime `(tmin, tmax) × ℝ^d`, in coordinates (proper time, comoving position). -/
def Spacetime : Type := {p : ℝ × EuclideanSpace ℝ (Fin d) // p.1 ∈ E.I}

variable {E d}

/-- Proper time of an event. -/
def Spacetime.time (p : E.Spacetime d) : ℝ := p.1.1

/-- Comoving position of an event. -/
def Spacetime.position (p : E.Spacetime d) : EuclideanSpace ℝ (Fin d) := p.1.2

instance : MeasurableSpace (E.Spacetime d) := inferInstanceAs (MeasurableSpace (Subtype _))

lemma I_ordConnected : E.I.OrdConnected :=
  ⟨fun _ hs _ ht _ hu => ⟨hs.1.trans_le (by exact_mod_cast hu.1),
    lt_of_le_of_lt (by exact_mod_cast hu.2) ht.2⟩⟩

lemma continuousOn_inv : ContinuousOn (fun u => (E.a u)⁻¹) E.I :=
  E.lipschitz.continuousOn.inv₀ fun t ht => (E.pos t ht.1 ht.2).ne'

lemma intervalIntegrable_inv {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) :
    IntervalIntegrable (fun u => (E.a u)⁻¹) volume s t :=
  (continuousOn_inv.mono (I_ordConnected.uIcc_subset hs ht)).intervalIntegrable

lemma eta_add {r s t : ℝ} (hr : r ∈ E.I) (hs : s ∈ E.I) (ht : t ∈ E.I) :
    E.eta r s + E.eta s t = E.eta r t :=
  intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_inv hr hs)
    (intervalIntegrable_inv hs ht)

/-- The causal order. -/
instance : PartialOrder (E.Spacetime d) where
  le p q := p.time ≤ q.time ∧ ‖q.position - p.position‖ ≤ E.eta p.time q.time
  le_refl p := ⟨le_rfl, by simp [eta]⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, by
    have h : E.eta p.time q.time + E.eta q.time r.time = E.eta p.time r.time :=
      eta_add p.2 q.2 r.2
    rw [← h, ← sub_add_sub_cancel' q.position p.position r.position]
    exact (norm_add_le _ _).trans (add_le_add hpq.2 hqr.2)⟩
  le_antisymm p q hpq hqp := by
    have h : p.time = q.time := le_antisymm hpq.1 hqp.1
    have h2 := hpq.2
    rw [h, eta, intervalIntegral.integral_same] at h2
    exact Subtype.ext (Prod.ext h (sub_eq_zero.1 (norm_le_zero_iff.1 h2)).symm)

variable (E d)

/-- The spacetime volume `a(t)^d dt dx`. -/
noncomputable def vol : Measure (E.Spacetime d) :=
  ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).withDensity
    fun p => ENNReal.ofReal (E.a p.1 ^ d)).comap Subtype.val

/-- Causal pasts have finite volume (standing assumption of the article, Section 1.1). -/
def FinitePasts : Prop := ∀ x : E.Spacetime d, E.vol d (Iic x) < ∞

/-- `V(t) = ∫_{tmin}^t a^d ds`, the volume elapsed before `t` per unit of comoving space; the
article writes it `∫ a^{d+1} dη`. -/
noncomputable def V (t : ℝ) : ℝ≥0∞ := ∫⁻ s in E.I ∩ Iic t, ENNReal.ofReal (E.a s ^ d)

/-- `V → ∞` at late times. -/
def InfiniteVolume : Prop := ⨆ t ∈ E.I, E.V d t = ∞

/-- There is a future horizon: `η₊ < ∞`, that is `∫^{tmax} dt / a` converges. -/
def Horizon : Prop := ∃ t₀ ∈ E.I, IntegrableOn (fun t => (E.a t)⁻¹) (E.I ∩ Ici t₀)

/-- `ℓ = V / a^{d+1}`. -/
noncomputable def ell (t : ℝ) : ℝ := (E.V d t).toReal / E.a t ^ (d + 1)

/-- "For almost every late time". -/
def AELate (p : ℝ → Prop) : Prop := ∃ t₀ ∈ E.I, ∀ᵐ t, t ∈ E.I → t₀ ≤ t → p t

/-- **Definition 1.3**, "nearly linear at late times": `V → ∞` and, for some constant `C`,
`|d log ℓ / dv| ≤ C / v` for almost every large `v = log V`. Here the derivative with respect to
`v` is the quotient of the derivatives with respect to `t`. "Almost every `v`" and "almost every `t`"
agree, because `v = log V(t)` is `C¹` with a positive derivative; and `log ℓ` is locally Lipschitz, so
the points where it is not differentiable, at which `deriv` takes its default value `0`, form a null set. The definition is used only
together with `FinitePasts`, which makes `V` finite (otherwise `toReal` and `log` would take default
values). It does not ask that `ℓ` be bounded, unlike the class (R) of the article. -/
def RegularLate : Prop := E.InfiniteVolume d ∧ ∃ C : ℝ, E.AELate fun t =>
  |deriv (fun s => Real.log (E.ell d s)) t / deriv (fun s => Real.log (E.V d s).toReal) t|
    ≤ C / Real.log (E.V d t).toReal

/-- **Definition 1.2**, the birth blur `𝔟 = ∫ ℓ² dv` over the levels `v = log V ≥ 0`, with
`dv = (a^d / V) dt`. It has this meaning only if `V` is finite and tends to infinity. -/
noncomputable def blur : ℝ≥0∞ := ∫⁻ t in {t ∈ E.I | 1 ≤ E.V d t},
  ENNReal.ofReal (E.ell d t ^ 2 * (E.a t ^ d / (E.V d t).toReal))

end Expansion

/-! ### Sprinklings -/

/-- `X` is a Poisson process with intensity `m`: the number of points in a measurable set `A` is a
random variable, it has the Poisson law of mean `m A` when `m A` is finite, and the numbers of
points in finitely many pairwise disjoint measurable sets are independent. Points are not
counted with multiplicity: `X ω` is a set, so the definition is meant for measures without atoms. When
`m A = ∞` and `m` is σ-finite, it follows that the number is almost surely infinite. -/
structure IsPoissonProcess {M : Type*} [MeasurableSpace M] (m : Measure M)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) (X : Ω → Set M) : Prop where
  measurable_count : ∀ A, MeasurableSet A → Measurable fun ω => (X ω ∩ A).encard
  law_count : ∀ A, MeasurableSet A → m A < ∞ → ∀ n : ℕ,
    Pr {ω | (X ω ∩ A).encard = n} = poissonMeasure (m A).toNNReal {n}
  indep_count : ∀ (n : ℕ) (A : Fin n → Set M), (∀ i, MeasurableSet (A i)) →
    Pairwise (Function.onFun Disjoint A) → iIndepFun (fun i ω => (X ω ∩ A i).encard) Pr

/-- An order-invariant measure is faithful if almost surely every element is born. -/
def IsFaithful {P : Type*} [MeasurableSpace P] (μ : Measure (ℕ → P)) : Prop :=
  ∀ᵐ x ∂μ, ∀ p, ∃ i, x i = p

/-- The probability that the first element of a uniform linear extension of `D` has its position in
`B`. -/
noncomputable def firstIn {E : Expansion} {d : ℕ} {S : Set (E.Spacetime d)} (D : Finset S)
    (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  open Classical in ∑ x ∈ D with Expansion.Spacetime.position x.1 ∈ B, firstProb D x

/-! ### The theorems -/

/-- **Theorem A (No first event).** -/
def TheoremA : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.tmin = 0 → E.tmax = ⊤ → E.FinitePasts d →
  (∃ t₁ C : ℝ, ∀ᵐ t, t₁ ≤ t → |deriv E.a t| ≤ C) →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
  ∀ᵐ ω ∂Pr, (¬ ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ∧
    ∀ B : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
      ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) → K ≤ D.card → firstIn D B ≤ ε

/-- **Theorem B (1) (Threshold).** -/
def TheoremB1 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → E.RegularLate d →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
  ∀ᵐ ω ∂Pr, ((∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ↔ E.blur d < ∞) ∧
    (E.blur d < ∞ → ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ)

/-- **Theorem B (2) (Horizon).** -/
def TheoremB2 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → E.Horizon → E.InfiniteVolume d →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
  ∀ᵐ ω ∂Pr, ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ

end UniverseBirth
