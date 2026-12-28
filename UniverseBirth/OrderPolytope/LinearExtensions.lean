/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import Mathlib
public import UniverseBirth.OrderPolytope.Stanley
public import UniverseBirth.OrderPolytope.Volume

/-!
# Numbers of linear extensions and volumes of order polytopes

Stanley's formula `e(P) = |P|! · vol O(P)`, for every set of elements of a finite order.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Pointwise

set_option linter.unusedSectionVars false

universe u

namespace UniverseBirth.OrderPolytope

variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- Linear extensions of the subposet on `s`, as order-compatible bijections onto `Fin |s|`. -/
def LinExt (s : Finset α) : Type u := {g : s ≃ Fin s.card // ∀ i j : s, (i : α) < j → g i < g j}

/-- Number of linear extensions `e(s)` of the subposet on `s`. -/
noncomputable def numLE (s : Finset α) : ℕ := Nat.card (LinExt s)

/-- Stanley's volume formula `e(s) = |s|! · vol O(s)` (Stanley, Discrete Comput. Geom. 1 (1986),
Cor. 4.2), for the subposets of `α`; it is proved below. -/
def StanleyVolume (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α] : Prop :=
  ∀ s : Finset α, (numLE s : ℝ≥0∞) = (s.card.factorial : ℝ≥0∞) * volume (OPs s)

/-- Stanley's formula holds (from `Stanley.lean`). -/
theorem stanleyVolume_holds : StanleyVolume α := by
  intro s
  exact Stanley.stanley (β := s) (Fintype.card_coe s)

end UniverseBirth.OrderPolytope
