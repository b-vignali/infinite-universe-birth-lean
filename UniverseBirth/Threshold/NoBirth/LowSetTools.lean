/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.ClockEstimates

/-!
# Choosing one highest element in each class
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth.LowB

variable {d : ℕ} (U : Reg d)

/-- One highest element for each value of `κ`. -/
lemma pick {ι κ : Type*} (D : Finset ι) (κ' : ι → κ) (f : ι → ℝ) :
    ∃ F ⊆ D, (∀ x ∈ F, ∀ y ∈ F, κ' x = κ' y → x = y) ∧ ∀ x ∈ D, ∃ y ∈ F, κ' y = κ' x ∧ f x ≤ f y := by
  classical
  have h : ∀ x : ι, ∃ y, x ∈ D → y ∈ D ∧ κ' y = κ' x ∧ ∀ z ∈ D, κ' z = κ' x → f z ≤ f y := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨y, hy, hm⟩ := Finset.exists_max_image (D.filter fun z => κ' z = κ' x) f
        ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      exact ⟨y, fun _ => ⟨h1, h2, fun z hz hzx => hm z (Finset.mem_filter.2 ⟨hz, hzx⟩)⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose m hm using h
  -- one representative of each class, then its highest element
  let r : κ → Option ι := fun c => if h : ∃ x ∈ D, κ' x = c then some (m h.choose) else none
  have hr : ∀ x ∈ D, ∃ y ∈ D, r (κ' x) = some y ∧ κ' y = κ' x ∧ f x ≤ f y := fun x hx => by
    have h : ∃ z ∈ D, κ' z = κ' x := ⟨x, hx, rfl⟩
    obtain ⟨a, b, c⟩ := hm _ h.choose_spec.1
    exact ⟨_, a, dite_eq_left h, b.trans h.choose_spec.2, c x hx h.choose_spec.2.symm⟩
  refine ⟨D.filter fun y => r (κ' y) = some y, Finset.filter_subset _ _, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hy).2
    rw [hxy, h2] at h1; exact (Option.some_injective _ h1).symm
  · obtain ⟨y, h1, h2, h3, h4⟩ := hr x hx
    exact ⟨y, Finset.mem_filter.2 ⟨h1, by rw [h3]; exact h2⟩, h3, h4⟩

end UniverseBirth.LowB
