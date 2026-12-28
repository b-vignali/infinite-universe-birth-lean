/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.InitialSegments

/-!
# Counting births by place

The probability `massIn D B` that the first element of `D` lies in `B`: reduction to down-sets with
exactly `K` elements, and the counting inequality for disjoint places.
-/

@[expose] public section

open Finset

namespace UniverseBirth

open Classical

variable {P : Type*} [PartialOrder P]

/-- The probability that the first element of a uniform linear extension of `D` lies in `B`. -/
noncomputable def massIn (D : Finset P) (B : Set P) : ℝ := ∑ x ∈ D with x ∈ B, firstProb D x

lemma massIn_eq {D : Finset P} (hD : 0 < #D) (B : Set P) :
    massIn D B = ((LinExt #D D ∩ {w | w ⟨0, hD⟩ ∈ B}).ncard : ℝ) / (LinExt #D D).ncard := by
  unfold massIn firstProb
  rw [← sum_div]
  congr 1
  have hf : (LinExt #D D ∩ {w | w ⟨0, hD⟩ ∈ B}).Finite :=
    (LinExt_finite _ _).subset Set.inter_subset_left
  have hc := card_eq_sum_card_fiberwise (s := hf.toFinset) (f := fun w => w ⟨0, hD⟩)
    (t := D.filter (· ∈ B)) ?_
  · rw [Set.ncard_eq_toFinset_card _ hf, hc]
    push_cast
    refine sum_congr rfl fun x hx => ?_
    refine congrArg Nat.cast ((congrArg Set.ncard ?_).trans (Set.ncard_coe_finset _))
    ext w
    have := (mem_filter.1 hx).2
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨a, _, rfl⟩; exact ⟨⟨a, this⟩, rfl⟩
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, hD, b⟩
  · intro w hw
    have hw := hf.mem_toFinset.1 (mem_coe.1 hw)
    refine mem_coe.2 (mem_filter.2 ⟨?_, hw.2⟩)
    have : w ⟨0, hD⟩ ∈ (D : Set P) := hw.1.2.1 ▸ Set.mem_range_self _
    exact this

/-- If the first birth of `D` is in `B` with probability more than `ε`, the same is true of some
down-set of `D` with exactly `K` elements. -/
lemma exists_card_eq {D : Finset P} (hl : IsLowerSet (D : Set P)) {K : ℕ} (hK : 0 < K)
    (hKD : K ≤ #D) {B : Set P} {ε : ℝ} (h : ε < massIn D B) :
    ∃ A ⊆ D, IsLowerSet (A : Set P) ∧ #A = K ∧ ε < massIn A B := by
  by_contra hcon
  push Not at hcon
  refine absurd h (not_lt.2 ?_)
  have hD : 0 < #D := hK.trans_le hKD
  have hL := LinExt_finite #D D
  have hLpos : (0 : ℝ) < (LinExt #D D).ncard := by exact_mod_cast ncard_LinExt_pos D
  rw [massIn_eq hD, div_le_iff₀ hLpos]
  let im : (Fin #D → P) → Finset P := fun w => univ.image fun i : Fin K => w (Fin.castLE hKD i)
  have hf : (LinExt #D D ∩ {w | w ⟨0, hD⟩ ∈ B}).Finite := hL.subset Set.inter_subset_left
  rw [Set.ncard_eq_toFinset_card _ hf, Set.ncard_eq_toFinset_card _ hL,
    card_eq_sum_card_fiberwise (f := im) (t := hL.toFinset.image im) fun w hw =>
      mem_coe.2 (mem_image_of_mem _ (hL.mem_toFinset.2 (hf.mem_toFinset.1 (mem_coe.1 hw)).1)),
    card_eq_sum_card_fiberwise (s := hL.toFinset) (f := im) (t := hL.toFinset.image im) fun w hw =>
      mem_coe.2 (mem_image_of_mem _ (mem_coe.1 hw))]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun A hA => ?_
  obtain ⟨w₀, hw₀, rfl⟩ := mem_image.1 hA
  have hw₀ := hL.mem_toFinset.1 hw₀
  -- the words with values `w₀` first: their number is a constant
  set u₀ : Fin K → P := fun i => w₀ (Fin.castLE hKD i)
  have hu₀ : wordProb D u₀ ≠ 0 := by
    unfold wordProb
    refine (div_pos ?_ hLpos).ne'
    have : (LinExt #D D ∩ {w | ∀ i : Fin K, ∃ h : (i : ℕ) < #D, w ⟨i, h⟩ = u₀ i}).Nonempty :=
      ⟨w₀, hw₀, fun i => ⟨i.2.trans_le hKD, rfl⟩⟩
    exact_mod_cast (Set.ncard_pos (hL.subset Set.inter_subset_left)).2 this
  obtain ⟨h1, h2⟩ := mem_of_wordProb_ne hu₀
  set A := univ.image u₀
  have hAc : #A = K := card_of_mem_LinExt h1
  have hAl : IsLowerSet (A : Set P) := fun x y hyx hx => h2.2 x hx y (hl hyx (h2.1 hx)) hyx
  have hA0 : 0 < #A := hAc.symm ▸ hK
  obtain ⟨l, hl'⟩ := Nat.exists_eq_add_of_le hKD
  have key : ∀ u ∈ LinExt K A, (LinExt #D D ∩ {w | (fun i : Fin K => w (Fin.castLE hKD i)) = u}).ncard
      = (LinExt l (D \ A)).ncard := by
    intro u hu
    have h := wordProb_of_mem h2 hu
    have h' : #D - K = l := by omega
    rw [wordProb, div_left_inj' hLpos.ne', h'] at h
    have h := Nat.cast_injective h
    rw [← h]
    congr 2
    ext w
    exact ⟨fun e i => ⟨i.2.trans_le hKD, congrFun e i⟩, fun e => funext fun i => (e i).2⟩
  have hLA := LinExt_finite K A
  -- the linear extensions that begin with `A`, sorted by their beginning
  have hcount : ∀ S : Set (Fin K → P), (#{w ∈ hL.toFinset | im w = A ∧
      (fun i : Fin K => w (Fin.castLE hKD i)) ∈ S} : ℝ)
      = ((LinExt K A ∩ S).ncard : ℝ) * (LinExt l (D \ A)).ncard := by
    intro S
    have hfS := hLA.subset (Set.inter_subset_left (t := S))
    rw [card_eq_sum_card_fiberwise (f := fun w => fun i : Fin K => w (Fin.castLE hKD i))
      (t := hfS.toFinset)]
    · rw [Set.ncard_eq_toFinset_card _ hfS, ← nsmul_eq_mul, ← sum_const]
      push_cast
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨hu, huS⟩ := hfS.mem_toFinset.1 hu
      rw [← key u hu, ← Set.ncard_coe_finset]
      congr 2
      ext w
      simp only [coe_filter, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        refine ⟨⟨a, ?_, b ▸ huS⟩, b⟩
        have : im w = univ.image u := by rw [← b]
        rw [this]
        apply coe_injective
        rw [coe_image, coe_univ, Set.image_univ, hu.2.1]
    · intro w hw
      obtain ⟨hw, hi, hS⟩ := mem_filter.1 (mem_coe.1 hw)
      have hw := hL.mem_toFinset.1 hw
      refine mem_coe.2 (hfS.mem_toFinset.2 ⟨⟨?_, ?_, ?_⟩, hS⟩)
      · exact hw.1.comp (Fin.castLE_injective hKD)
      · rw [← hi, coe_image, coe_univ, Set.image_univ]
      · intro a b hab; exact hw.2.2 _ _ hab
  have hKpos : 0 < K := hK
  have e1 : {w ∈ hf.toFinset | im w = A} = {w ∈ hL.toFinset | im w = A ∧
      (fun i : Fin K => w (Fin.castLE hKD i)) ∈ {u | u ⟨0, hK⟩ ∈ B}} := by
    ext w
    simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c, b⟩
    · rintro ⟨a, c, b⟩; exact ⟨⟨a, b⟩, c⟩
  have e2 : (#{w ∈ hL.toFinset | im w = A} : ℝ)
      = ((LinExt K A).ncard : ℝ) * (LinExt l (D \ A)).ncard := by
    have := hcount Set.univ
    simpa using this
  have h3 := hcon A h2.1 hAl hAc
  change (#{w ∈ hf.toFinset | im w = A} : ℝ) ≤ ε * #{w ∈ hL.toFinset | im w = A}
  rw [e1, hcount, e2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  clear_value A
  subst hAc
  rw [massIn_eq hA0, div_le_iff₀ (by exact_mod_cast ncard_LinExt_pos A)] at h3
  exact h3

/-- **Counting**, for finitely many disjoint places. If for each `y` some down-set
`D y` with `K` elements puts its first birth in `B y` with probability at least `ε`, and the
places `B y` are disjoint, then there are at least `ε K` events per place. -/
lemma counting {ι : Type*} (Y : Finset ι) (D : ι → Finset P) (B : ι → Set P) {K : ℕ}
    (hK : 0 < K) (hc : ∀ y ∈ Y, #(D y) = K) (hl : ∀ y ∈ Y, IsLowerSet (D y : Set P))
    (hB : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → Disjoint (B y) (B z)) {ε : ℝ}
    (h : ∀ y ∈ Y, ε ≤ massIn (D y) (B y)) : ε * K * #Y ≤ #(Y.biUnion D) := by
  set U := Y.biUnion D
  have hU : IsLowerSet (U : Set P) := by
    intro x z hzx hx
    obtain ⟨y, hy, hx⟩ := mem_biUnion.1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_biUnion.2 ⟨y, hy, hl y hy hzx hx⟩)
  have h1 : ∀ y ∈ Y, ε * K ≤ ∑ x ∈ U with x ∈ B y, r U x := by
    intro y hy
    have hne : (D y).Nonempty := card_pos.1 ((hc y hy).symm ▸ hK)
    have hs : D y ⊆ U := subset_biUnion_of_mem D hy
    calc ε * K ≤ massIn (D y) (B y) * K := mul_le_mul_of_nonneg_right (h y hy) (Nat.cast_nonneg _)
      _ = ∑ x ∈ D y with x ∈ B y, r (D y) x := by
        rw [massIn, sum_mul]
        exact sum_congr rfl fun x _ => by rw [r, hc y hy, mul_comm]
      _ ≤ ∑ x ∈ D y with x ∈ B y, r U x := sum_le_sum fun x hx =>
        (contraction hs hne (hl y hy) hU).1 x (mem_filter.1 hx).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) fun x _ _ => r_nonneg U x
  calc ε * K * #Y = ∑ y ∈ Y, ε * K := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ Y, ∑ x ∈ U with x ∈ B y, r U x := sum_le_sum h1
    _ = ∑ x ∈ Y.biUnion (fun y => U.filter (· ∈ B y)), r U x := by
      rw [sum_biUnion]
      intro y hy z hz hyz
      refine disjoint_left.2 fun x hx hx' => ?_
      exact Set.disjoint_left.1 (hB y hy z hz hyz) (mem_filter.1 hx).2 (mem_filter.1 hx').2
    _ ≤ ∑ x ∈ U, r U x := sum_le_sum_of_subset_of_nonneg
      (biUnion_subset.2 fun y _ => filter_subset _ _) fun x _ _ => r_nonneg U x
    _ = #U := sum_r U

/-- The probability does not change under an isomorphism onto its image. -/
lemma massIn_map {Q : Type*} [PartialOrder Q] (f : P ↪o Q) (D : Finset P) (B : Set Q) :
    massIn (D.map f.toEmbedding) B = massIn D (f ⁻¹' B) := by
  have hc : #(D.map f.toEmbedding) = #D := card_map _
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp [massIn]
  have hD := card_pos.2 hne
  have key : ∀ S : Set (Fin #D → Q), (LinExt #D (D.map f.toEmbedding) ∩ S).ncard
      = (LinExt #D D ∩ {w | (fun i => f (w i)) ∈ S}).ncard := by
    intro S
    have : LinExt #D (D.map f.toEmbedding) ∩ S
        = (fun w : Fin #D → P => fun i => f (w i)) '' (LinExt #D D ∩ {w | (fun i => f (w i)) ∈ S}) := by
      ext w
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        have h5 : ∀ i, ∃ x ∈ D, f x = w i := fun i => by
          have : w i ∈ (D.map f.toEmbedding : Set Q) := h2 ▸ Set.mem_range_self i
          exact mem_map.1 (mem_coe.1 this)
        choose v hv1 hv2 using h5
        have hv : (fun i => f (v i)) = w := funext hv2
        refine ⟨v, ⟨⟨fun a b hab => h1 (by rw [← hv2, ← hv2, hab]), ?_, fun a b hab => ?_⟩, ?_⟩, hv⟩
        · ext x
          constructor
          · rintro ⟨i, rfl⟩; exact hv1 i
          · intro hx
            have : f x ∈ (D.map f.toEmbedding : Set Q) := mem_coe.2 (mem_map_of_mem _ hx)
            rw [← h2] at this
            obtain ⟨i, hi⟩ := this
            exact ⟨i, f.injective ((hv2 i).trans hi)⟩
        · exact h3 a b (by rw [← hv2, ← hv2]; exact f.lt_iff_lt.2 hab)
        · change (fun i => f (v i)) ∈ S; rwa [hv]
      · rintro ⟨v, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
        refine ⟨⟨fun a b hab => h1 (f.injective hab), ?_, fun a b hab => h3 a b (f.lt_iff_lt.1 hab)⟩, h4⟩
        rw [coe_map, ← h2, ← Set.range_comp]; rfl
    rw [this, Set.ncard_image_of_injective]
    exact fun a b hab => funext fun i => f.injective (congrFun hab i)
  have key2 := key Set.univ
  simp only [Set.mem_univ, Set.setOf_true, Set.inter_univ] at key2
  have h3 : ∀ (n : ℕ) (hn : n = #D) (h0 : 0 < n),
      ((LinExt n (D.map f.toEmbedding) ∩ {w | w ⟨0, h0⟩ ∈ B}).ncard : ℝ)
        / (LinExt n (D.map f.toEmbedding)).ncard
      = ((LinExt #D D ∩ {w | w ⟨0, hD⟩ ∈ f ⁻¹' B}).ncard : ℝ) / (LinExt #D D).ncard := by
    rintro n rfl h0
    rw [key, key2]; rfl
  rw [massIn_eq (hc.symm ▸ hD), massIn_eq hD]
  exact h3 _ hc _

end UniverseBirth
