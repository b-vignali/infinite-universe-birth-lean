/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Labeling.BadProbability
public import UniverseBirth.NoFirstEvent.SlowGrowth

/-!
# Theorem A when the growth rate stays away from zero: outline of the proof

This file contains definitions and intermediate statements (`def … : Prop`). Each of them is proved:
`Transfer` in `ConformalTransfer.lean`, `DescentStep` in `DescentStep.lean`, `Departure` in
`Departure.lean`, `LowCount` in `LowCeilingCount.lean`; `TheoremA.lean` puts them together.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

/-- **An expansion of the second case, in conformal coordinates** `(η, x)`. For `η ≥ η₁`,
`e^{v η}` is the volume before the time `η` per unit of space, and the growth rate `g = v'` lies
between two positive constants and is Lipschitz. The values of `v` and `g` before `η₁` have no
meaning: there the volume `μ` is only homogeneous in space, with finite pasts. -/
structure Uni (d : ℕ) where
  μ : Measure (Mink d)
  v : ℝ → ℝ
  g : ℝ → ℝ
  (g₀ g₁ Lg η₁ : ℝ)
  g₀_pos : 0 < g₀
  g_ge : ∀ η, g₀ ≤ g η
  g_le : ∀ η, g η ≤ g₁
  g_lip : ∀ η η', |g η - g η'| ≤ Lg * |η - η'|
  deriv_v : ∀ η, HasDerivAt v (g η) η
  /-- density after `η₁` -/
  dens : ∀ S, MeasurableSet S → (∀ z ∈ S, η₁ ≤ z.t) →
    μ S = ∫⁻ z in S, ENNReal.ofReal (g z.t * Real.exp (v z.t))
  /-- volume before `t` -/
  vol : ∀ t, η₁ ≤ t → ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q →
    μ {z | z.t ≤ t ∧ z.x ∈ Q} = ENNReal.ofReal (Real.exp (v t)) * volume Q
  /-- homogeneity in space -/
  trans : ∀ (y : EuclideanSpace ℝ (Fin d)) (S : Set (Mink d)), MeasurableSet S →
    μ {z | ((z.t, z.x + y) : Mink d) ∈ S} = μ S
  past : ∀ z, μ (Iic z) < ∞
  ac : μ ≪ volume

/-- Positions in the cube `[-s, s)^d`. -/
def slabCube (d : ℕ) (s : ℕ) : Set (Mink d) := {z | ∀ i, z.x i ∈ Ico (-(s : ℝ)) s}

/-- First births escape, uniformly over the down-sets with many elements. -/
def UniEscape (d : ℕ) : Prop :=
  1 ≤ d → ∀ (U : Uni d) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ∀ s : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) →
    K ≤ D.card → massIn D {x : X ω | (x : Mink d) ∈ slabCube d s} ≤ ε

/-- **Transfer.** The second case in conformal coordinates, with `theoremA_slow`, gives
Theorem A. -/
def Transfer : Prop := (∀ d : ℕ, UniEscape.{u} d) → TheoremA.{u}

/-- **One step of the descent**, for an arbitrary ordered set. `X` is the set of events,
`D` a finite down-set, `H` an up-set, `R` a part of `H` with finitely many events that contains
the elements of `D` in `H`. If the labels of the events in `R` are above `W - g` with high
probability, then the elements of `D` with label at most `1/2` form, for a suitable choice of the
labels, a down-set `A` of about `|D| / 2` elements that lies under `W < 1/2 + g` in `H`, and whose
first birth is almost as likely to be in `B`. -/
def DescentStep : Prop :=
  ∀ (M : Type) [PartialOrder M] (X H R : Set M) (D : Finset X) (W : M → ℝ) (g ε t : ℝ),
    IsLowerSet (D : Set X) → IsUpperSet H → R ⊆ H →
    (X ∩ R).Finite → (∀ x ∈ D, (x : M) ∈ H → (x : M) ∈ R) →
    badProb (X ∩ R) W g ≤ ε → 0 < t → t < D.card / 2 →
    (X ∩ R).ncard * ε + D.card / (4 * t ^ 2) < 1 →
  ∀ B : Set X, ∃ A ⊆ D, IsLowerSet (A : Set X) ∧ |(A.card : ℝ) - D.card / 2| ≤ t ∧
    (∀ x ∈ A, (x : M) ∈ H → W x < 1 / 2 + g) ∧
    massIn D B ≤ massIn A B + ((X ∩ R).ncard * ε + D.card / (4 * t ^ 2))

/-- **Departure.** Almost surely, from some level on, a down-set contains a fixed
proportion of the volume in the past of its elements, and these volumes add up over the unit
cells of space. -/
def Departure (d : ℕ) : Prop :=
  ∀ U : Uni d, ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ∃ L₀ : ℝ, ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) → ∀ F ⊆ D,
    (∀ x ∈ F, L₀ ≤ U.v (x : Mink d).t ∧ ‖(x : Mink d).x‖ ≤ U.v (x : Mink d).t ^ 4) →
    (∀ x ∈ F, ∀ y ∈ F, (∀ i, ⌊(x : Mink d).x i⌋ = ⌊(y : Mink d).x i⌋) → x = y) →
    ∑ x ∈ F, Real.exp (U.v (x : Mink d).t) ≤ C * D.card

/-- The events under a low ceiling, except far away: at most the volume `max (θ K) (e^{v η₁})`
per unit of space is before them. -/
def Uni.low {d : ℕ} (U : Uni d) (c : ℝ) (K : ℕ) (θ : ℝ) : Set (Mink d) :=
  {z | Real.exp (U.v z.t) ≤ θ * K} ∪
    {z | Real.log K ^ 2 ≤ ‖z.x‖ ∧ U.v z.t ≤ c * (1 + √‖z.x‖)}

/-- **Counting under a low ceiling.** Almost surely, for infinitely many scales, no
down-set of `K j` elements under a low ceiling has a localized first birth. -/
def LowCount (d : ℕ) : Prop :=
  ∀ (U : Uni d) (c : ℝ) (K : ℕ → ℕ) (θ : ℕ → ℝ), Tendsto K atTop atTop → (∀ j, 0 < θ j) →
    Tendsto θ atTop (𝓝 0) →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ∀ s : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∀ A : Finset (X ω),
    IsLowerSet (A : Set (X ω)) → A.card = K j → (∀ x ∈ A, (x : Mink d) ∈ U.low c (K j) (θ j)) →
    massIn A {x : X ω | (x : Mink d) ∈ slabCube d s} ≤ ε

end UniverseBirth
