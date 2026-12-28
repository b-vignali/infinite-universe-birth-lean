/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.DescentStep

/-!
# The law of the set of the elements with label at most `1/2`

`wt D A` is the probability that `A` is the set of the elements of the finite order `D` with label at
most `1/2`, for uniform increasing labels in `[0, 1]`. It is defined by a count of linear
extensions, `C(n, |A|) e(A) e(D ∖ A) / (2 ^ n e(D))` if `A` is a down-set of `D`, so that no volume and no
finite ambient order is needed. This file contains the law of the size, the law of the first
elements, and the comparison of the probabilities `pr D x` that the label of `x` is at most `1/2`.
-/

@[expose] public section

open Finset

namespace UniverseBirth.Half

open Classical UniverseBirth.LinearExtension

variable {P : Type*} [PartialOrder P]

/-- The probability that `A` is the set of the elements of `D` with label at most `1/2`. -/
noncomputable def wt (D A : Finset P) : ℝ :=
  if RelLower A D then ((#D).choose #A : ℝ) * (LinExt #A A).ncard * (LinExt #(D \ A) (D \ A)).ncard
    / (2 ^ #D * (LinExt #D D).ncard) else 0

lemma wt_nonneg (D A : Finset P) : 0 ≤ wt D A := by
  unfold wt; split_ifs <;> positivity

lemma relLower_of_wt_ne {D A : Finset P} (h : wt D A ≠ 0) : RelLower A D := by
  by_contra hc; exact h (ite_eq_right hc)

omit [PartialOrder P] in
lemma sum_fiber (D : Finset P) (φ : Finset P → ℝ) :
    ∑ A ∈ D.powerset, φ A = ∑ r ∈ range (#D + 1), ∑ A ∈ D.powerset with #A = r, φ A :=
  (sum_fiberwise_of_maps_to (fun _ hA => mem_range.2
    (Nat.lt_succ_of_le (card_le_card (mem_powerset.1 hA)))) φ).symm

lemma sum_choose_div (n : ℕ) : ∑ r ∈ range (n + 1), (n.choose r : ℝ) / 2 ^ n = 1 := by
  rw [← sum_div, div_eq_one_iff_eq (by positivity)]
  exact_mod_cast Nat.sum_range_choose n

/-- Given that `A` has `r` elements, its order is that of the `r` first elements of `D`. -/
lemma sum_wt_event {r l : ℕ} {D : Finset P} (hD : #D = r + l) (G : Set (Fin r → P)) :
    ∑ A ∈ D.powerset with #A = r, wt D A * (((LinExt r A ∩ G).ncard : ℝ) / (LinExt r A).ncard)
      = (#D).choose r / 2 ^ #D *
        (((LinExt (r + l) D ∩ {w | (fun i => w (Fin.castAdd l i)) ∈ G}).ncard : ℝ)
          / (LinExt (r + l) D).ncard) := by
  rw [count_split hD G]
  push_cast
  rw [sum_div, mul_sum]
  have hs : D.powerset.filter (fun A => RelLower A D ∧ #A = r)
      = (D.powerset.filter fun A => #A = r).filter fun A => RelLower A D := by
    rw [filter_filter]; exact filter_congr fun _ _ => and_comm
  rw [hs, sum_filter (fun A => RelLower A D)]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hA, hAr⟩ := mem_filter.1 hA
  have hc := card_sdiff_add_card_eq_card (mem_powerset.1 hA)
  have hl : #(D \ A) = l := by omega
  unfold wt
  split_ifs with h
  · have h1 : ((LinExt r A).ncard : ℝ) ≠ 0 := by
      have := ncard_LinExt_pos A; rw [hAr] at this; exact_mod_cast this.ne'
    have h2 : ((LinExt (r + l) D).ncard : ℝ) ≠ 0 := by
      have := ncard_LinExt_pos D; rw [hD] at this; exact_mod_cast this.ne'
    rw [hl, hAr, hD]
    field_simp
  · rw [zero_mul]

/-- The size is binomial. -/
lemma sum_wt_card {D : Finset P} {r : ℕ} (hr : r ≤ #D) :
    ∑ A ∈ D.powerset with #A = r, wt D A = (#D).choose r / 2 ^ #D := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hr
  have h := sum_wt_event hl Set.univ
  simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ] at h
  have h2 : ((LinExt (r + l) D).ncard : ℝ) ≠ 0 := by
    have := ncard_LinExt_pos D; rw [hl] at this; exact_mod_cast this.ne'
  rw [div_self h2, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun A hA => ?_
  have h1 : ((LinExt r A).ncard : ℝ) ≠ 0 := by
    have := ncard_LinExt_pos A; rw [(mem_filter.1 hA).2] at this; exact_mod_cast this.ne'
  rw [div_self h1, mul_one]

/-- A function of the size. -/
lemma sum_wt_size (D : Finset P) (φ : ℕ → ℝ) :
    ∑ A ∈ D.powerset, wt D A * φ #A = ∑ r ∈ range (#D + 1), ((#D).choose r : ℝ) / 2 ^ #D * φ r := by
  rw [sum_fiber]
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_wt_card (Nat.lt_succ_iff.1 (mem_range.1 hr)), sum_mul]
  exact sum_congr rfl fun A hA => by rw [(mem_filter.1 hA).2]

lemma sum_wt (D : Finset P) : ∑ A ∈ D.powerset, wt D A = 1 := by
  have := sum_wt_size D fun _ => 1
  simpa only [mul_one, sum_choose_div] using this

/-- The first letters, at a fixed size. -/
lemma sum_wt_word {D : Finset P} {k r : ℕ} (hk : k ≤ r) (hr : r ≤ #D) (p : Fin k → P) :
    ∑ A ∈ D.powerset with #A = r, wt D A * wordProb A p
      = (#D).choose r / 2 ^ #D * wordProb D p := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hr
  have h := sum_wt_event hl {u | ∀ i : Fin k, u (Fin.castLE hk i) = p i}
  have hD : wordProb D p = ((LinExt (r + l) D ∩ {w | (fun i => w (Fin.castAdd l i)) ∈
      {u : Fin r → P | ∀ i : Fin k, u (Fin.castLE hk i) = p i}}).ncard : ℝ)
        / (LinExt (r + l) D).ncard := by
    unfold wordProb
    rw [hl]
    congr 4
    ext w
    exact forall_congr' fun i => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(i.2.trans_le hk).trans_le
      (Nat.le_add_right r l), h⟩⟩
  rw [hD, ← h]
  refine sum_congr rfl fun A hA => ?_
  have hA := (mem_filter.1 hA).2
  congr 1
  unfold wordProb
  rw [hA]
  congr 4
  ext w
  exact forall_congr' fun i => ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2.trans_le hk, h⟩⟩

/-- **Words.** -/
lemma sum_wt_word_le (D : Finset P) (k : ℕ) (p : Fin k → P) :
    ∑ A ∈ D.powerset with k ≤ #A, wt D A * wordProb A p ≤ wordProb D p := by
  rw [sum_filter, sum_fiber]
  calc _ ≤ ∑ r ∈ range (#D + 1), ((#D).choose r : ℝ) / 2 ^ #D * wordProb D p := by
        refine sum_le_sum fun r hr => ?_
        have hr := Nat.lt_succ_iff.1 (mem_range.1 hr)
        by_cases hk : k ≤ r
        · rw [← sum_wt_word hk hr p]
          exact (sum_congr rfl fun A hA => by
            rw [(mem_filter.1 hA).2, ite_eq_left hk]).le
        · rw [sum_eq_zero fun A hA => by rw [(mem_filter.1 hA).2, ite_eq_right hk]]
          exact mul_nonneg (by positivity) (wordProb_nonneg _ _)
    _ = wordProb D p := by rw [← sum_mul, sum_choose_div, one_mul]

/-- **Size.** Chebyshev's inequality. -/
lemma sum_wt_far (D : Finset P) {t : ℝ} (ht : 0 < t) :
    ∑ A ∈ D.powerset with t < |(#A : ℝ) - #D / 2|, wt D A ≤ #D / (4 * t ^ 2) := by
  have h1 : ∑ A ∈ D.powerset, wt D A * ((#A : ℝ) - #D / 2) ^ 2 = (#D : ℝ) / 4 := by
    rw [sum_wt_size D fun r => ((r : ℝ) - #D / 2) ^ 2]
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, sum_choose_sq]
    field_simp
  rw [← div_div, le_div_iff₀ (by positivity), ← h1, sum_mul]
  refine (sum_le_sum fun A hA => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun A _ _ => mul_nonneg (wt_nonneg D A) (sq_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg D A)
  rw [← sq_abs ((#A : ℝ) - #D / 2)]
  exact pow_le_pow_left₀ ht.le (mem_filter.1 hA).2.le 2

/-- The mean size is half of the size. -/
lemma sum_wt_mean (D : Finset P) : ∑ A ∈ D.powerset, wt D A * (#A : ℝ) = (#D : ℝ) / 2 := by
  rw [sum_wt_size D fun r => (r : ℝ)]
  have h : ∑ r ∈ range (#D + 1), (r : ℝ) * (#D).choose r = #D * 2 ^ (#D - 1) := by
    exact_mod_cast Nat.sum_range_mul_choose #D
  have h2 : ∀ r ∈ range (#D + 1), ((#D).choose r : ℝ) / 2 ^ #D * r
      = (r : ℝ) * (#D).choose r / 2 ^ #D := fun r _ => by ring
  rw [sum_congr rfl h2, ← sum_div, h]
  rcases Nat.eq_zero_or_pos #D with h0 | h0
  · simp [h0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hm, Nat.succ_sub_one, pow_succ]
    field_simp

/-! ### The label of one element -/

/-- The probability that the label of `x` is at most `1/2`. -/
noncomputable def pr (D : Finset P) (x : P) : ℝ := ∑ A ∈ D.powerset with x ∈ A, wt D A

lemma sum_pr (D F : Finset P) :
    ∑ x ∈ F, pr D x = ∑ A ∈ D.powerset, wt D A * (#(F.filter (· ∈ A)) : ℝ) := by
  unfold pr
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma sum_pr_self (D : Finset P) : ∑ x ∈ D, pr D x = (#D : ℝ) / 2 := by
  rw [sum_pr, ← sum_wt_mean]
  refine sum_congr rfl fun A hA => ?_
  rw [filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hA)]

section map
variable {Q : Type*} [PartialOrder Q] (f : P ↪o Q)

lemma ncard_LinExt_map (m : ℕ) (D : Finset P) :
    (LinExt m (D.map f.toEmbedding)).ncard = (LinExt m D).ncard := by
  have : LinExt m (D.map f.toEmbedding) = (fun w : Fin m → P => fun i => f (w i)) '' LinExt m D := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h5 : ∀ i, ∃ x ∈ D, f x = w i := fun i => by
        have : w i ∈ (D.map f.toEmbedding : Set Q) := h2 ▸ Set.mem_range_self i
        exact mem_map.1 (mem_coe.1 this)
      choose v hv1 hv2 using h5
      refine ⟨v, ⟨fun a b hab => h1 (by rw [← hv2, ← hv2, hab]), ?_, fun a b hab => ?_⟩, funext hv2⟩
      · ext x
        constructor
        · rintro ⟨i, rfl⟩; exact hv1 i
        · intro hx
          have : f x ∈ (D.map f.toEmbedding : Set Q) := mem_coe.2 (mem_map_of_mem _ hx)
          rw [← h2] at this
          obtain ⟨i, hi⟩ := this
          exact ⟨i, f.injective ((hv2 i).trans hi)⟩
      · exact h3 a b (by rw [← hv2, ← hv2]; exact f.lt_iff_lt.2 hab)
    · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨fun a b hab => h1 (f.injective hab), ?_, fun a b hab => h3 a b (f.lt_iff_lt.1 hab)⟩
      rw [coe_map, ← h2, ← Set.range_comp]; rfl
  rw [this, Set.ncard_image_of_injective _ fun a b h => funext fun i => f.injective (congrFun h i)]

lemma relLower_map {A D : Finset P} :
    RelLower (A.map f.toEmbedding) (D.map f.toEmbedding) ↔ RelLower A D := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨map_subset_map.1 h1, fun x hx y hy hyx => ?_⟩
    exact (mem_map' f.toEmbedding).1 (h2 (f x) (mem_map_of_mem _ hx) (f y) (mem_map_of_mem _ hy)
      (f.le_iff_le.2 hyx))
  · rintro ⟨h1, h2⟩
    refine ⟨map_subset_map.2 h1, fun x hx y hy hyx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact mem_map_of_mem _ (h2 a ha b hb (f.le_iff_le.1 hyx))

lemma wt_map (D A : Finset P) : wt (D.map f.toEmbedding) (A.map f.toEmbedding) = wt D A := by
  unfold wt
  have h : D.map f.toEmbedding \ A.map f.toEmbedding = (D \ A).map f.toEmbedding :=
    (Finset.map_sdiff _ _).symm
  have e : ∀ T : Finset P, (LinExt #(T.map f.toEmbedding) (T.map f.toEmbedding)).ncard
      = (LinExt #T T).ncard := fun T => by rw [ncard_LinExt_map, card_map]
  rw [h, e, e, e, card_map, card_map]
  simp only [relLower_map]

lemma pr_map (D : Finset P) (x : P) : pr (D.map f.toEmbedding) (f x) = pr D x := by
  unfold pr
  symm
  refine sum_bij (fun A _ => A.map f.toEmbedding) (fun A hA => ?_) (fun A _ B _ h => map_injective _ h)
    (fun B hB => ?_) fun A _ => (wt_map f D A).symm
  · obtain ⟨h1, h2⟩ := mem_filter.1 hA
    exact mem_filter.2 ⟨mem_powerset.2 (map_subset_map.2 (mem_powerset.1 h1)), mem_map_of_mem _ h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hB
    obtain ⟨A, hA, rfl⟩ := subset_map_iff.1 (mem_powerset.1 h1)
    exact ⟨A, mem_filter.2 ⟨mem_powerset.2 hA, (mem_map' f.toEmbedding).1 h2⟩, rfl⟩

end map

/-- In a finite ambient order, `pr` is the ratio of volumes of `NoFirstEvent/CompareLabels.lean`. -/
lemma pr_eq_half {α : Type*} [Fintype α] [PartialOrder α] (D : Finset α) (x : α) :
    pr D x = half D x / (2 ^ #D * vo D) := by
  unfold pr half
  rw [sum_div]
  have hs : (lows D).filter (x ∈ ·) = (D.powerset.filter (x ∈ ·)).filter fun A => RelLower A D := by
    ext A
    rw [mem_filter, mem_filter, mem_filter, mem_lows, mem_powerset]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [hs, sum_filter (fun A => RelLower A D)]
  refine sum_congr rfl fun A hA => ?_
  have hc := card_sdiff_add_card_eq_card (mem_powerset.1 (mem_filter.1 hA).1)
  unfold wt
  split_ifs with h
  · have e := choose_real (k := #A) (l := #(D \ A))
    rw [show #A + #(D \ A) = #D by omega] at e
    rw [ncard_LinExt_vo A rfl, ncard_LinExt_vo (D \ A) rfl, ncard_LinExt_vo D rfl, e]
    have h1 := vo_pos D
    have h2 : (0 : ℝ) < (#D).choose #A := by exact_mod_cast Nat.choose_pos (by omega)
    field_simp
  · rfl

/-- **Comparison.** If `E` is an up-set of `D` and a down-set of `S`, the label of `x ∈ E` is at
most `1/2` with a smaller probability in `D` than in `S`. -/
lemma pr_le {D E S : Finset P} (hED : E ⊆ D) (hup : ∀ x ∈ E, ∀ y ∈ D, x ≤ y → y ∈ E)
    (hES : E ⊆ S) (hlow : ∀ x ∈ E, ∀ y ∈ S, y ≤ x → y ∈ E) {x : P} (hx : x ∈ E) :
    pr D x ≤ pr S x := by
  let T : Finset P := D ∪ S
  let f : T ↪o P := OrderEmbedding.subtype (· ∈ T)
  have hm : ∀ A : Finset P, A ⊆ T → (A.subtype (· ∈ T)).map f.toEmbedding = A := fun A hA =>
    subtype_map_of_mem fun y hy => hA hy
  have hxT : x ∈ T := mem_union_left _ (hED hx)
  have h := half_compare (D := D.subtype (· ∈ T)) (E := E.subtype (· ∈ T)) (S := S.subtype (· ∈ T))
    (fun a ha => mem_subtype.2 (hED (mem_subtype.1 ha)))
    (fun a ha b hb hab => mem_subtype.2 (hup a (mem_subtype.1 ha) b (mem_subtype.1 hb) hab))
    (fun a ha => mem_subtype.2 (hES (mem_subtype.1 ha)))
    (fun a ha b hb hab => mem_subtype.2 (hlow a (mem_subtype.1 ha) b (mem_subtype.1 hb) hab))
    (x := ⟨x, hxT⟩) (mem_subtype.2 hx)
  rw [← pr_eq_half, ← pr_eq_half, ← pr_map f, ← pr_map f, hm D subset_union_left,
    hm S subset_union_right] at h
  exact h

end UniverseBirth.Half
