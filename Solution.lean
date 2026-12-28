/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth

/-!
# Proofs of the statements of `Challenge.lean`

The three theorems have the same names and the same statements as in `Challenge.lean`, and the definitions
come from the library `UniverseBirth`, where they are written in the same way. `lake comparator` checks that
they agree.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

/-- **Theorem A.** Let time run over `(0, ∞)`, let the causal pasts have finite volume, and suppose that
`a'`, which exists almost everywhere, is essentially bounded at late times. Then almost surely
* the sprinkling carries no order-invariant measure;
* the first element of a uniform linear extension of a finite down-set `D` has its position in a given
  bounded set `B` with a probability that tends to `0` when the number of elements of `D` tends to
  infinity, uniformly in `D`. -/
theorem no_first_event (d : ℕ) (hd : 1 ≤ d) (E : Expansion) (h₀ : E.tmin = 0) (h₁ : E.tmax = ⊤)
    (hpast : E.FinitePasts d) (ha : ∃ t₁ C : ℝ, ∀ᵐ t, t₁ ≤ t → |deriv E.a t| ≤ C)
    (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)) (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, (¬ ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
        ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) → K ≤ D.card → firstIn D B ≤ ε :=
  theoremA d hd E h₀ h₁ hpast ha Ω Pr X hX

/-- **Theorem B (1).** Let the expansion be nearly linear at late times (`RegularLate`), with causal pasts
of finite volume. Then almost surely the sprinkling carries an order-invariant measure if and only if the
birth blur is finite, and in that case it carries one for which every event is born. -/
theorem birth_threshold (d : ℕ) (hd : 1 ≤ d) (E : Expansion) (hpast : E.FinitePasts d)
    (hreg : E.RegularLate d)
    (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)) (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, ((∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ↔ E.blur d < ∞) ∧
      (E.blur d < ∞ → ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ) :=
  theoremB1 d hd E hpast hreg Ω Pr X hX

/-- **Theorem B (2).** Let the causal pasts have finite volume. If there is a future horizon and the volume
per unit of comoving space is infinite, then almost surely the sprinkling carries an order-invariant measure for
which every event is born. No regularity at late times is assumed. -/
theorem birth_of_horizon (d : ℕ) (hd : 1 ≤ d) (E : Expansion) (hpast : E.FinitePasts d)
    (hhor : E.Horizon) (hvol : E.InfiniteVolume d)
    (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)) (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ :=
  theoremB2 d hd E hpast hhor hvol Ω Pr X hX

end UniverseBirth
