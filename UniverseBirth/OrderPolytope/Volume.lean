/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import Mathlib

/-!
# Order polytopes

Order polytopes of subposets `s : Finset α` live in `s → ℝ`.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Pointwise

set_option linter.unusedSectionVars false

namespace UniverseBirth.OrderPolytope

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- Order polytope of the subposet on `s`, in `s → ℝ`. -/
def OPs (s : Finset α) : Set (s → ℝ) :=
  {f | (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ ∀ i j : s, (i : α) ≤ j → f i ≤ f j}

lemma OPs_subset_pi (s : Finset α) : OPs s ⊆ Set.pi univ (fun _ => Icc (0:ℝ) 1) :=
  fun f hf i _ => ⟨(hf.1 i).1, (hf.1 i).2⟩

lemma volume_OPs_le_one (s : Finset α) : volume (OPs s) ≤ 1 := by
  calc volume (OPs s) ≤ volume (Set.pi univ (fun _ : s => Icc (0:ℝ) 1)) := measure_mono (OPs_subset_pi s)
    _ = 1 := by rw [volume_pi_pi]; simp

end UniverseBirth.OrderPolytope
