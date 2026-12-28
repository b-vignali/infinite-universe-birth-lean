/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Labeling.Basic

/-!
# The probability that a labeling goes under a ceiling
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace UniverseBirth

/-- The proportion of the increasing labelings that go under `U - g` somewhere. -/
noncomputable def badProb {M : Type*} [PartialOrder M] (S : Set M) (U : M → ℝ) (g : ℝ) : ℝ :=
  open Classical in if h : S.Finite then
    haveI := h.fintype
    (volume {f ∈ labelings S 0 1 | ∃ x, f x + g ≤ U x}).toReal / Z S else 0

lemma badProb_eq {M : Type*} [PartialOrder M] (S : Set M) [i : Fintype S] (U : M → ℝ) (g : ℝ) :
    badProb S U g = (volume {f ∈ labelings S 0 1 | ∃ x, f x + g ≤ U x}).toReal / Z S := by
  have h : S.Finite := toFinite S
  rw [badProb, dite_eq_left h]
  have : h.fintype = i := Subsingleton.elim _ _
  rw [this]

end UniverseBirth
