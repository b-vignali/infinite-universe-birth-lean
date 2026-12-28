/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.CeilingRegularity
public import UniverseBirth.Threshold.Outline

/-!
# Sums of Gaussian functions: statements for the sinking barrier

Three auxiliary statements, each proved in its own file: `MixJet` in `GaussianSumCalculus.lean`,
`MixTail` in `GaussianSumTail.lean`, `FiniteNet` in `FiniteNet.lean`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

/-- **Calculus of the sums of Gaussian functions.** `u = mix t₀ N` solves `∂_t u = Δ u`. Here `G = ∇u`,
`L = D²u`, `h = Δu`, `Gh = ∇Δu`, `hh = Δ²u`, all the derivatives exist jointly in `(t, x)`, and the norms
are bounded by those of the iterated derivatives in space. -/
def MixJet (d : ℕ) : Prop :=
  ∀ (t₀ : ℝ) (N : ℕ), 0 < t₀ →
  ∃ (G Gh : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (h hh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
  ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), -t₀ < t →
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => mix t₀ N q.1 q.2) (dv (h t x) (G t x)) (t, x) ∧
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => G q.1 q.2) (dV (Gh t x) (L t x)) (t, x) ∧
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => h q.1 q.2) (dv (hh t x) (Gh t x)) (t, x) ∧
    tr (L t x) = h t x ∧
    ‖G t x‖ ≤ ‖iteratedFDeriv ℝ 1 (mix t₀ N t) x‖ ∧
    ‖L t x‖ ≤ ‖iteratedFDeriv ℝ 2 (mix t₀ N t) x‖ ∧
    ‖Gh t x‖ ≤ d * ‖iteratedFDeriv ℝ 3 (mix t₀ N t) x‖ ∧
    |hh t x| ≤ (d : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 4 (mix t₀ N t) x‖

/-- **Derivatives with a floor, for one sum of Gaussian functions**, at all the positions. `MixFloor`
follows by summation; here the times `t` may differ from one center to another. -/
def MixTail (d : ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∀ (s t₀ t : ℝ) (N : ℕ), 2 ≤ s → 0 < t₀ → 0 < t →
  ∀ x : EuclideanSpace ℝ (Fin d), ∀ i ≤ 4, 1 ≤ i →
    ‖iteratedFDeriv ℝ i (mix t₀ N t) x‖ ≤
      C * (Real.log s / t) ^ ((i : ℝ) / 2) * (mix t₀ N t x + s ^ (-K) * t ^ (-(d : ℝ) / 2))

/-- **Finite nets.** A family of functions with bounds of size `J ^ m` on a set of size `J ^ m` is, up to
`J ^ (-m)`, given by at most `exp (J ^ a)` of its own members. The exponent `a` depends on `d` and `m` only. -/
def FiniteNet (d : ℕ) : Prop :=
  ∀ m : ℕ, ∃ a : ℕ, ∃ J₀ : ℝ, 2 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J →
  ∀ s : Set (Mink d), (∀ z ∈ s, ‖z‖ ≤ J ^ m) →
  ∀ 𝓗 : Set (Mink d → ℝ), (∀ h ∈ 𝓗, Pb s J m h) →
  ∃ 𝓖 : Finset (Mink d → ℝ), (∀ g ∈ 𝓖, g ∈ 𝓗) ∧ (𝓖.card : ℝ) ≤ Real.exp (J ^ a) ∧
    ∀ h ∈ 𝓗, ∃ g ∈ 𝓖, ∀ z ∈ s, |h z - g z| ≤ (J ^ m)⁻¹

end UniverseBirth
