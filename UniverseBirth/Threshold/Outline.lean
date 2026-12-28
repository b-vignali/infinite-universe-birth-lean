/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Horizon.TheoremB2
public import UniverseBirth.NoFirstEvent.DescentStep
public import UniverseBirth.NoFirstEvent.Outline

/-!
# Theorem B (1): outline of the proof

This file contains definitions and intermediate statements (`def … : Prop`). Each of them is proved in
its own file, and `TheoremB1.lean` puts them together.

Existence (`𝔟 < ∞`, no horizon) uses one explicit ceiling, `Reg.score`. It gives one faithful measure,
not all the final distributions of births, and no Brownian motion is needed for the early times.
Nonexistence (`𝔟 = ∞`) uses a barrier made of sums of Gaussian functions, `mix`, which sinks to zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

/-! ### Reading the hypothesis -/

/-- Regularity at late times, integrated: the variation of `log ℓ` is at most `C` times
that of `log v`. -/
def RegLog : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → E.RegularLate d →
  ∃ t₀ ∈ E.I, ∃ C : ℝ, 0 ≤ C ∧ 1 ≤ Real.log (E.V d t₀).toReal ∧
    ∀ s ∈ E.I, ∀ t ∈ E.I, t₀ ≤ s → s ≤ t →
      |Real.log (E.ell d t) - Real.log (E.ell d s)| ≤
        C * (Real.log (Real.log (E.V d t).toReal) - Real.log (Real.log (E.V d s).toReal))

/-- With a horizon the birth blur is finite. -/
def HorizonBlur : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → E.RegularLate d → E.Horizon →
    E.blur d < ∞

/-- `ℓ` is bounded at late times. -/
def EllBounded (E : Expansion) (d : ℕ) : Prop :=
  ∃ t₀ ∈ E.I, ∃ L : ℝ, ∀ t ∈ E.I, t₀ ≤ t → E.ell d t ≤ L

/-- If `ℓ` is unbounded at late times, the birth blur is infinite. -/
def UnboundedBlur : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → E.RegularLate d → ¬ EllBounded E d →
    E.blur d = ∞

/-- If `ℓ` is unbounded at late times, there is no order-invariant measure. Here `ℓ` may
oscillate and `a'` may be unbounded, so `theoremA_slow` does not apply. -/
def UnboundedNoBirth : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → E.RegularLate d → ¬ EllBounded E d →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
  ∀ᵐ ω ∂Pr, ¬ ∃ m : Measure (ℕ → X ω), IsOrderInvariant m

/-! ### Regular expansions in conformal coordinates -/

/-- **A regular expansion without a horizon, with `ℓ` bounded, in conformal coordinates** `(η, x)`.
As in `Uni`, for `η ≥ η₁` the number `e^{v η}` is the volume before `η` per unit of space and
`g = v' = 1 / ℓ`; but here `g` may tend to infinity. The values of `v` and `g` before `η₁` have no
meaning as a volume and a rate; only `v η < v η₁` is used there. -/
structure Reg (d : ℕ) where
  μ : Measure (Mink d)
  v : ℝ → ℝ
  g : ℝ → ℝ
  (g₀ C₀ η₁ : ℝ)
  g₀_pos : 0 < g₀
  g_ge : ∀ η, g₀ ≤ g η
  deriv_v : ∀ η, HasDerivAt v (g η) η
  one_le_v : 1 ≤ v η₁
  /-- regularity: `|d log ℓ| ≤ C₀ d log v` -/
  regular : ∀ η η', η₁ ≤ η → η ≤ η' →
    |Real.log (g η') - Real.log (g η)| ≤ C₀ * (Real.log (v η') - Real.log (v η))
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

namespace Reg

variable {d : ℕ} (U : Reg d)

/-- The birth blur after `t`, for `t ≥ η₁`: `∫_t^∞ ℓ dη = ∫ ℓ² dv`. -/
noncomputable def tail (t : ℝ) : ℝ≥0∞ := ∫⁻ η in Ici t, ENNReal.ofReal (1 / U.g η)

/-- The time of the level `s`, that is, the solution of `v η = s`. -/
noncomputable def time (s : ℝ) : ℝ := Function.invFun U.v s

/-- `ℓ` at the level `s`. -/
noncomputable def len (s : ℝ) : ℝ := 1 / U.g (U.time s)

/-- The birth blur between the levels `s` and `s'`. -/
noncomputable def clock (s s' : ℝ) : ℝ := ∫ η in U.time s..U.time s', 1 / U.g η

/-- The events far from the center are early. -/
def Far {S : Set (Mink d)} (y : ℝ) (D : Finset S) : Prop :=
  ∀ z ∈ D, y ^ 4 < ‖(z : Mink d).x‖ → U.v (z : Mink d).t ≤ ‖(z : Mink d).x‖ ^ (1 / 3 : ℝ)

end Reg

/-- Existence, in conformal coordinates: if the birth blur is finite, then almost surely there is a
faithful order-invariant measure. -/
def RegBirth (d : ℕ) : Prop :=
  1 ≤ d → ∀ U : Reg d, U.tail U.η₁ < ∞ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ∃ m : Measure (ℕ → X ω), IsOrderInvariant m ∧ IsFaithful m

/-- Nonexistence, in conformal coordinates: if the birth blur is infinite, then almost surely there is
no order-invariant measure. -/
def RegNoBirth (d : ℕ) : Prop :=
  1 ≤ d → ∀ U : Reg d, U.tail U.η₁ = ∞ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ¬ ∃ m : Measure (ℕ → X ω), IsOrderInvariant m

/-- **Conformal coordinates.** The two statements above give the threshold for an expansion without a
horizon and with `ℓ` bounded. -/
def Conformal : Prop :=
  (∀ d, RegBirth.{u} d) → (∀ d, RegNoBirth.{u} d) →
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → E.RegularLate d → ¬ E.Horizon →
    EllBounded E d →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
  (E.blur d = ∞ → ∀ᵐ ω ∂Pr, ¬ ∃ m : Measure (ℕ → X ω), IsOrderInvariant m) ∧
    (E.blur d < ∞ → ∀ᵐ ω ∂Pr, ∃ m : Measure (ℕ → X ω), IsOrderInvariant m ∧ IsFaithful m)

/-! ### Finite orders -/

open Classical in
/-- **The law of the first half.** One can take for `w A` the probability that `A` is the set of the
elements of `D` with label at most `1/2`, for uniform increasing labels. Given this set, its order is
uniform. The last property is the comparison of labels in `DescentStep`. -/
def HalvingLaw : Prop :=
  ∀ (M : Type) [PartialOrder M] (X : Set M) (D : Finset X), IsLowerSet (D : Set X) →
  ∃ w : Finset X → ℝ, (∀ A, 0 ≤ w A) ∧ (∀ A, w A ≠ 0 → A ⊆ D ∧ IsLowerSet (A : Set X)) ∧
    ∑ A ∈ D.powerset, w A = 1 ∧
    (∀ (k : ℕ) (p : Fin k → X),
      ∑ A ∈ D.powerset with k ≤ A.card, w A * wordProb A p ≤ wordProb D p) ∧
    (∀ F : Set X, IsUpperSet F →
      ∑ A ∈ D.powerset, w A * ((A.filter (· ∈ F)).card : ℝ) ≤ ((D.filter (· ∈ F)).card : ℝ) / 2) ∧
    (∀ t : ℝ, 0 < t →
      ∑ A ∈ D.powerset with t < |(A.card : ℝ) - D.card / 2|, w A ≤ D.card / (4 * t ^ 2)) ∧
    ∀ (H R : Set M) (W : M → ℝ) (g ε : ℝ), IsUpperSet H → R ⊆ H → (X ∩ R).Finite →
      (∀ x ∈ D, (x : M) ∈ H → (x : M) ∈ R) → badProb (X ∩ R) W g ≤ ε →
      ∑ A ∈ D.powerset with ∃ x : X, x ∈ A ∧ (x : M) ∈ H ∧ 1 / 2 + g ≤ W x, w A ≤ (X ∩ R).ncard * ε

/-! ### One step under a ceiling -/

/-- The conclusion of one step at the scale `y`: the hypotheses on `H`, `R`, `W` in `DescentStep` and in
the last part of `HalvingLaw` hold, with a very small error, for a function `W` that is large on `Above`. So the
elements of `D` with label at most `1/2` are unlikely to meet `Above`. -/
def Blocks {d : ℕ} (S : Set (Mink d)) (y : ℝ) (D : Finset S) (Above : Set (Mink d)) : Prop :=
  ∃ (H R : Set (Mink d)) (W : Mink d → ℝ), IsUpperSet H ∧ R ⊆ H ∧ (S ∩ R).Finite ∧
    ((S ∩ R).ncard : ℝ) ≤ Real.exp (2 * y) ∧ (∀ x ∈ D, (x : Mink d) ∈ H → (x : Mink d) ∈ R) ∧
    badProb (S ∩ R) W (1 / y ^ 4) ≤ Real.exp (-(4 * y)) ∧
    ∀ z ∈ Above, z ∈ H ∧ 1 / 2 + 1 / y ^ 4 ≤ W z

/-! ### Existence -/

/-- The explicit ceiling: `e^{score}` is the volume `e^v` divided by
`e^{c σ} (1 + |x|²)^{-(d+1)}`, where `σ` is the birth blur after `z`. -/
noncomputable def Reg.score {d : ℕ} (U : Reg d) (c : ℝ) (z : Mink d) : ℝ :=
  U.v z.t - c * (U.tail z.t).toReal + (d + 1) * Real.log (1 + ‖z.x‖ ^ 2)

/-- **One step under the explicit ceiling.** -/
def StaticStep (d : ℕ) : Prop :=
  1 ≤ d → ∀ U : Reg d, U.tail U.η₁ < ∞ → ∃ c : ℝ, 0 ≤ c ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ∃ y₀ : ℝ, 2 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) →
    (∀ z ∈ D, ‖(z : Mink d).x‖ ≤ y ^ 4 → U.score c z ≤ y + 1 / y) → U.Far y D →
    Blocks (X ω) y D {z | ‖z.x‖ ≤ (y - Real.log 2) ^ 4 ∧
      y - Real.log 2 + 1 / (y - Real.log 2) < U.score c z}

open Classical in
/-- **The first births stay near the center.** `D n` are finite down-sets which exhaust the events.
For large `v` and `n`, the order of `D n` is, up to a probability `ε`, a mixture of uniform orders of
sets `A` with about `e^v` elements, almost all of them in the cone `|x| + η < v⁴/2`, and under the
ceiling at the positions `|x| ≤ v⁴`. -/
def NearLaw (d : ℕ) : Prop :=
  1 ≤ d → ∀ U : Reg d, U.tail U.η₁ < ∞ → ∃ c c₁ c₂ : ℝ, 0 ≤ c ∧ 0 < c₁ ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ∃ D : ℕ → Finset (X ω), (∀ n, IsLowerSet (D n : Set (X ω))) ∧
    (∀ x, ∀ᶠ n in atTop, x ∈ D n) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ v : ℕ in atTop, ∀ᶠ n in atTop,
      ∃ (𝒜 : Finset (Finset (X ω))) (w : Finset (X ω) → ℝ), (∀ A, 0 ≤ w A) ∧
        1 - ε ≤ ∑ A ∈ 𝒜, w A ∧
        (∀ (k : ℕ) (p : Fin k → X ω), (∀ A ∈ 𝒜, k ≤ A.card) →
          ∑ A ∈ 𝒜, w A * wordProb A p ≤ wordProb (D n) p) ∧
        ∀ A ∈ 𝒜, IsLowerSet (A : Set (X ω)) ∧ c₁ * Real.exp v ≤ A.card ∧
          A.card ≤ c₂ * Real.exp v ∧
          ((A.filter fun z => (v : ℝ) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t).card : ℝ)
            ≤ ε * A.card ∧
          ∀ z ∈ A, ‖(z : Mink d).x‖ + (z : Mink d).t < (v : ℝ) ^ 4 / 2 →
            ‖(z : Mink d).x‖ ≤ (v : ℝ) ^ 4 → U.score c z ≤ v + 1 / v

/-- **Descent for existence.** One can take `D n = {t ≤ n, |x| + t ≤ n + 1}`. -/
def NearOfStep (d : ℕ) : Prop := HalvingLaw → StaticStep.{u} d → NearLaw.{u} d

/-- **The limit.** It uses `massIn_upper` and its version for words. -/
def BirthOfNear (d : ℕ) : Prop := NearLaw.{u} d → RegBirth.{u} d

/-! ### Nonexistence -/

/-- **Departure.** A down-set of at most `2 e^J` elements is low far from the center. The
volumes before some of its elements, at most one in each cell of a grid of mesh `ℓ(J)`, near the
center and above the level `J/2`, add up to at most `C e^J`. -/
def RegDeparture (d : ℕ) : Prop :=
  1 ≤ d → ∀ U : Reg d, ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J → ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) →
    (D.card : ℝ) ≤ 2 * Real.exp J → U.Far J D ∧
    ∀ F ⊆ D, (∀ x ∈ F, ‖(x : Mink d).x‖ ≤ J ^ 4 ∧ J / 2 ≤ U.v (x : Mink d).t) →
      (∀ x ∈ F, ∀ y ∈ F,
        (∀ i, ⌊(x : Mink d).x i / U.len J⌋ = ⌊(y : Mink d).x i / U.len J⌋) → x = y) →
      ∑ x ∈ F, Real.exp (U.v (x : Mink d).t) * U.len J ^ d ≤ C * Real.exp J

/-- The Gaussian function, a solution of `∂_t G = Δ G`. -/
noncomputable def gauss {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  t ^ (-(d : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * t)))

/-- A sum of Gaussian functions of increasing widths. It is a solution too, and its relative
derivatives are small, up to the distance `2^N √t₀`. -/
noncomputable def mix {d : ℕ} (t₀ : ℝ) (N : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m ∈ Finset.range N, (1 / 4) ^ m * gauss (t + 4 ^ m * t₀) x

/-- **Relative derivatives of the sums of Gaussian functions.** -/
def MixDeriv (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (t₀ t : ℝ) (N : ℕ), 0 < t₀ → 0 ≤ t →
  ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ≤ 4 ^ N * t₀ → ∀ i ≤ 4,
    ‖iteratedFDeriv ℝ i (mix t₀ N t) x‖ ≤
      C * ((1 + Real.log (1 + t / t₀)) / (t + t₀)) ^ ((i : ℝ) / 2) * mix t₀ N t x

/-- **Low sets.** From every down-set of a suitable size one can go down to a set of at least `e^v / 8`
elements under the height where the volume is `e^v / v^{d+3}`, with almost the same first birth. -/
def LowSet (d : ℕ) : Prop :=
  1 ≤ d → ∀ U : Reg d, U.tail U.η₁ = ∞ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
  ∀ᵐ ω ∂Pr, ∃ v₀ : ℝ, 1 ≤ v₀ ∧ ∀ v : ℝ, v₀ ≤ v → ∃ K : ℕ, 0 < K ∧
    ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) → D.card = K → ∀ B : Set (X ω),
    ∃ A ⊆ D, IsLowerSet (A : Set (X ω)) ∧ Real.exp v / 8 ≤ A.card ∧
      massIn D B ≤ massIn A B + Real.exp (-(v / 4)) ∧ U.Far v A ∧
      ∀ z ∈ A, ‖(z : Mink d).x‖ ≤ v ^ 4 → U.v (z : Mink d).t ≤ v - (d + 3) * Real.log v

/-- **Counting in a light cone.** No average over translations is needed. -/
def NoBirthOfLow (d : ℕ) : Prop := LowSet.{u} d → RegNoBirth.{u} d

end UniverseBirth
