/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.InitialSegments
public import UniverseBirth.Threshold.Outline

/-!
# Mixtures of orders of finite down-sets

A finite family `𝒜` with weights `w` is refined by a random subset of each member. The words, the
total weight, and the mean number of elements in an up-set are followed through one refinement.
-/

@[expose] public section

open Finset

namespace UniverseBirth.Near

open Classical

variable {P : Type*} [PartialOrder P]

/-- The words of the mixture are at most those of `D`. The members with less than `k` elements are
omitted. -/
def WordsLe (𝒜 : Finset (Finset P)) (w : Finset P → ℝ) (D : Finset P) : Prop :=
  ∀ (k : ℕ) (p : Fin k → P), ∑ A ∈ 𝒜 with k ≤ #A, w A * wordProb A p ≤ wordProb D p

/-- **One refinement of a mixture.** `q A` is the law of a random subset of `A`, and only the subsets
with `good A A'` are kept. -/
theorem refine_mix {𝒜 : Finset (Finset P)} {w : Finset P → ℝ} (hw : ∀ A, 0 ≤ w A)
    (hw1 : ∑ A ∈ 𝒜, w A ≤ 1) {D : Finset P} (hD : WordsLe 𝒜 w D)
    (q : Finset P → Finset P → ℝ) (hq : ∀ A A', 0 ≤ q A A')
    (hq1 : ∀ A ∈ 𝒜, ∑ A' ∈ A.powerset, q A A' = 1)
    (hqw : ∀ A ∈ 𝒜, ∀ (k : ℕ) (p : Fin k → P),
      ∑ A' ∈ A.powerset with k ≤ #A', q A A' * wordProb A' p ≤ wordProb A p)
    (good : Finset P → Finset P → Prop) {δ L : ℝ} (hδ : δ ≤ 1) (hδ0 : 0 ≤ δ) (hL : 0 ≤ L)
    (hbad : ∀ A ∈ 𝒜, ∑ A' ∈ A.powerset with ¬ good A A', q A A' ≤ δ)
    (hwL : 1 - L ≤ ∑ A ∈ 𝒜, w A) :
    ∃ (ℬ : Finset (Finset P)) (w' : Finset P → ℝ), (∀ A, 0 ≤ w' A) ∧ ∑ A ∈ ℬ, w' A ≤ 1 ∧
      1 - (L + δ) ≤ ∑ A ∈ ℬ, w' A ∧ WordsLe ℬ w' D ∧
      (∀ B ∈ ℬ, ∃ A ∈ 𝒜, B ⊆ A ∧ good A B ∧ q A B ≠ 0) ∧
      ∀ F : Finset P → ℝ, (∀ A, 0 ≤ F A) → ∑ B ∈ ℬ, w' B * F B ≤
        ∑ A ∈ 𝒜, w A * ∑ A' ∈ A.powerset, q A A' * F A' := by
  let R : Finset P → Finset P → Prop := fun A B => B ⊆ A ∧ good A B ∧ q A B ≠ 0
  let ℬ := (𝒜.biUnion powerset).filter fun B => ∃ A ∈ 𝒜, R A B
  let w' : Finset P → ℝ := fun B => ∑ A ∈ 𝒜, if R A B then w A * q A B else 0
  have key : ∀ F : Finset P → ℝ, ∑ B ∈ ℬ, w' B * F B =
      ∑ A ∈ 𝒜, w A * ∑ A' ∈ A.powerset with good A A', q A A' * F A' := by
    intro F
    simp only [w', sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun A hA => ?_
    rw [mul_sum]
    have h1 : ∑ B ∈ ℬ, (if R A B then w A * q A B else 0) * F B =
        ∑ B ∈ ℬ with R A B, w A * (q A B * F B) := by
      refine (sum_congr rfl fun B _ => ?_).trans (sum_filter _ _).symm
      split_ifs <;> ring
    rw [h1]
    refine sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
    · intro B hB
      have h2 := (mem_filter.1 hB).2
      exact mem_filter.2 ⟨mem_powerset.2 h2.1, h2.2.1⟩
    · intro B hB
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hB
      obtain ⟨h4, h5⟩ := mem_filter.1 h2
      by_contra hne
      have h6 : q A B ≠ 0 := fun h => hne (by rw [h]; ring)
      have h7 : R A B := ⟨mem_powerset.1 h4, h5, h6⟩
      exact h3 (mem_filter.2 ⟨mem_filter.2 ⟨mem_biUnion.2 ⟨A, hA, h4⟩, A, hA, h7⟩, h7⟩)
  have hle : ∀ F : Finset P → ℝ, (∀ A, 0 ≤ F A) → ∑ B ∈ ℬ, w' B * F B ≤
      ∑ A ∈ 𝒜, w A * ∑ A' ∈ A.powerset, q A A' * F A' := fun F hF => by
    rw [key]
    refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (hw A)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A' _ _ => mul_nonneg (hq _ _) (hF _)
  have key1 : ∑ B ∈ ℬ, w' B = ∑ A ∈ 𝒜, w A * ∑ A' ∈ A.powerset with good A A', q A A' := by
    have := key fun _ => 1
    simpa only [mul_one] using this
  refine ⟨ℬ, w', fun B => sum_nonneg fun A _ => ?_, ?_, ?_, ?_, fun B hB => (mem_filter.1 hB).2, hle⟩
  · split_ifs
    · exact mul_nonneg (hw _) (hq _ _)
    · exact le_rfl
  · have h1 := hle (fun _ => 1) fun _ => zero_le_one
    simp only [mul_one] at h1
    refine h1.trans (le_trans (le_of_eq ?_) hw1)
    exact sum_congr rfl fun A hA => by rw [hq1 A hA, mul_one]
  · rw [key1]
    have h1 : ∑ A ∈ 𝒜, w A * (1 - δ) ≤ ∑ A ∈ 𝒜, w A * ∑ A' ∈ A.powerset with good A A', q A A' := by
      refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (hw A)
      have h2 := hq1 A hA
      rw [← sum_filter_add_sum_filter_not _ (good A)] at h2
      linarith [hbad A hA]
    rw [← sum_mul] at h1
    refine le_trans ?_ h1
    have h3 := mul_le_mul_of_nonneg_right hwL (sub_nonneg.2 hδ)
    nlinarith [mul_nonneg hL hδ0]
  · intro k p
    have h1 := hle (fun A => if k ≤ #A then wordProb A p else 0) fun A => by
      split_ifs
      · exact wordProb_nonneg _ _
      · exact le_rfl
    simp only [mul_ite, mul_zero, ← sum_filter] at h1
    refine h1.trans (le_trans ?_ (hD k p))
    rw [sum_filter]
    refine sum_le_sum fun A hA => ?_
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left (hqw A hA k p) (hw A)
    · have : A.powerset.filter (fun A' => k ≤ #A') = ∅ :=
        filter_eq_empty_iff.2 fun A' hA' h => hk (h.trans (card_le_card (mem_powerset.1 hA')))
      rw [this]; simp

end UniverseBirth.Near
