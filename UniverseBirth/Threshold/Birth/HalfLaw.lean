/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.HalfWeight
public import UniverseBirth.Threshold.Outline

/-!
# Theorem B (1), existence: the law of the first half

Proof of `HalvingLaw`, with `w = wt D`.
-/

@[expose] public section

open Finset

namespace UniverseBirth.Half

open Classical UniverseBirth.LinearExtension

variable {P : Type*} [PartialOrder P]

/-- **Up-sets.** On average at most half of an up-set of `D` has a label at most `1/2`. -/
lemma sum_wt_upper (D : Finset P) {F : Set P} (hF : IsUpperSet F) :
    ∑ A ∈ D.powerset, wt D A * (#(A.filter (· ∈ F)) : ℝ) ≤ (#(D.filter (· ∈ F)) : ℝ) / 2 := by
  set E := D.filter (· ∈ F)
  calc _ = ∑ x ∈ E, pr D x := by
        rw [sum_pr]
        refine sum_congr rfl fun A hA => ?_
        have : A.filter (· ∈ F) = E.filter (· ∈ A) := by
          ext x
          simp only [E, mem_filter]
          exact ⟨fun h => ⟨⟨mem_powerset.1 hA h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
        rw [this]
    _ ≤ ∑ x ∈ E, pr E x := sum_le_sum fun x hx => pr_le (filter_subset _ _)
        (fun a ha b hb hab => mem_filter.2 ⟨hb, hF hab (mem_filter.1 ha).2⟩) (Subset.refl E)
        (fun _ _ b hb _ => hb) hx
    _ = _ := sum_pr_self E

/-- **Labels.** A union bound. -/
lemma sum_wt_bad (D : Finset P) (bad : P → Prop) {ε : ℝ} (h : ∀ x ∈ D, bad x → pr D x ≤ ε) :
    ∑ A ∈ D.powerset with ∃ x, x ∈ A ∧ bad x, wt D A ≤ #(D.filter bad) * ε := by
  calc _ ≤ ∑ x ∈ D with bad x, pr D x := by
        rw [sum_pr, sum_filter]
        refine sum_le_sum fun A hA => ?_
        split_ifs with hx
        · obtain ⟨x, hxA, hb⟩ := hx
          refine le_mul_of_one_le_right (wt_nonneg D A) (Nat.one_le_cast.2 (card_pos.2 ⟨x, ?_⟩))
          exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.1 hA hxA, hb⟩, hxA⟩
        · exact mul_nonneg (wt_nonneg D A) (Nat.cast_nonneg _)
    _ ≤ ∑ x ∈ D with bad x, ε := sum_le_sum fun x hx => h x (mem_filter.1 hx).1 (mem_filter.1 hx).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- In a finite set `Y`, a label at most `1/2` at a point where `W ≥ 1/2 + g` is bad. -/
lemma pr_le_badProb {Y : Set P} (hY : Y.Finite) {W : P → ℝ} {g : ℝ} {x : P} (hx : x ∈ Y)
    (hW : 1 / 2 + g ≤ W x) : pr hY.toFinset x ≤ badProb Y W g := by
  have := hY.fintype
  let f : Y ↪o P := OrderEmbedding.subtype (· ∈ Y)
  have hm : (univ : Finset Y).map f.toEmbedding = hY.toFinset := by
    ext y
    rw [mem_map, hY.mem_toFinset]
    exact ⟨fun ⟨a, _, h⟩ => h ▸ a.2, fun h => ⟨⟨y, h⟩, mem_univ _, rfl⟩⟩
  have h := pr_map f univ ⟨x, hx⟩
  rw [hm] at h
  refine (le_of_eq h).trans ?_
  rw [pr_eq_half]
  exact half_le_badProb (Set.Subset.refl Y) (fun a => ⟨fun _ => a.2, fun _ => mem_univ a⟩)
    (mem_univ _) hW

/-- **The law of the first half.** -/
theorem halvingLaw : HalvingLaw := by
  intro M _ X D hD
  refine ⟨wt D, wt_nonneg D, fun A hA => ?_, sum_wt D, fun k p => ?_, fun F hF => ?_,
    fun t ht => ?_, fun H R W g ε hH hRH hfin hDR hbp => ?_⟩
  · obtain ⟨h1, h2⟩ := relLower_of_wt_ne hA
    exact ⟨h1, fun x y hyx hx => h2 x hx y (hD hyx (h1 hx)) hyx⟩
  · convert sum_wt_word_le D k p
  · convert sum_wt_upper D hF
  · convert sum_wt_far D ht
  · have hε : 0 ≤ ε := (badProb_nonneg _ _ _).trans hbp
    let f : X ↪o M := OrderEmbedding.subtype (· ∈ X)
    let bad : X → Prop := fun x => (x : M) ∈ H ∧ 1 / 2 + g ≤ W x
    have hpr : ∀ x ∈ D, bad x → pr D x ≤ ε := by
      rintro x hx ⟨hxH, hW⟩
      refine le_trans ?_ ((pr_le_badProb hfin ⟨x.2, hDR x hx hxH⟩ hW).trans hbp)
      rw [← pr_map f D x]
      refine pr_le (E := (D.map f.toEmbedding).filter (· ∈ H)) (filter_subset _ _)
        (fun a ha b hb hab => mem_filter.2 ⟨hb, hH hab (mem_filter.1 ha).2⟩) (fun a ha => ?_)
        (fun a ha b hb hba => ?_) (mem_filter.2 ⟨mem_map_of_mem _ hx, hxH⟩)
      · obtain ⟨h1, h2⟩ := mem_filter.1 ha
        obtain ⟨z, hz, rfl⟩ := mem_map.1 h1
        exact hfin.mem_toFinset.2 ⟨z.2, hDR z hz h2⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 ha
        obtain ⟨z, hz, rfl⟩ := mem_map.1 h1
        obtain ⟨hbX, hbR⟩ := hfin.mem_toFinset.1 hb
        have hbD : (⟨b, hbX⟩ : X) ∈ D := hD (show (⟨b, hbX⟩ : X) ≤ z from hba) hz
        exact mem_filter.2 ⟨mem_map.2 ⟨⟨b, hbX⟩, hbD, rfl⟩, hRH hbR⟩
    have hcard : #(D.filter bad) ≤ (X ∩ R).ncard := by
      rw [← card_map f.toEmbedding, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun y hy => ?_) hfin
      obtain ⟨z, hz, rfl⟩ := mem_map.1 (mem_coe.1 hy)
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      exact ⟨z.2, hDR z h1 h2.1⟩
    refine le_trans ?_ ((sum_wt_bad D bad hpr).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by convert hcard)) hε))
    apply le_of_eq
    congr!

end UniverseBirth.Half
