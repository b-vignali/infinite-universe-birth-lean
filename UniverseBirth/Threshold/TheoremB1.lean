/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.Existence
public import UniverseBirth.Threshold.NoBirth.LowSets
public import UniverseBirth.Threshold.UnboundedEll

/-!
# Theorem B (1)

Let `d ≥ 1` and let the expansion be nearly linear at late times (`RegularLate`), with finite causal pasts. Almost
surely, its sprinkling carries an order-invariant measure if and only if the birth blur is finite, and in that case
it carries a faithful one.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace UniverseBirth

/-- **Nonexistence.** If the expansion is nearly linear at late times, has finite pasts and has an infinite birth
blur, then almost surely the sprinkling carries no order-invariant measure. -/
theorem no_birth_of_blur_eq_top (d : ℕ) (hd : 1 ≤ d) (E : Expansion) (hE : E.FinitePasts d)
    (hR : E.RegularLate d) (hb : E.blur d = ∞) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (X : Ω → Set (E.Spacetime d)) (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, ¬ ∃ m : Measure (ℕ → X ω), IsOrderInvariant m := by
  by_cases hH : E.Horizon
  · exact ((Hyp.horizonBlur d hd E hE hR hH).ne hb).elim
  by_cases hell : EllBounded E d
  · exact (RConf.conformal Hyp.regLog regBirth Sink.regNoBirth d hd E hE hR hH hell Ω Pr X hX).1 hb
  · exact Hyp.unboundedNoBirth d hd E hE hR hell Ω Pr X hX

/-- **Theorem B (1).** -/
theorem theoremB1 : TheoremB1.{u} := by
  intro d hd E hE hR Ω _ Pr _ X hX
  rcases eq_or_ne (E.blur d) ∞ with hb | hb
  · filter_upwards [no_birth_of_blur_eq_top d hd E hE hR hb Ω Pr X hX] with ω hω
    exact ⟨⟨fun h => (hω h).elim, fun h => (h.ne hb).elim⟩, fun h => (h.ne hb).elim⟩
  · have hb := lt_top_iff_ne_top.2 hb
    filter_upwards [birth_of_blur_lt_top d hd E hE hR hb Ω Pr X hX] with ω hω
    exact ⟨⟨fun _ => hb, fun _ => hω.imp fun _ h => h.1⟩, fun _ => hω⟩

end UniverseBirth
