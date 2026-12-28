/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.OrderInvariant

/-!
# Initial segments of uniform linear extensions

Counting the linear extensions of `D` that begin with a given word `u`, and the law of the element
that follows `u`.
-/

@[expose] public section

open Finset

namespace UniverseBirth

open Classical

variable {P : Type*} [PartialOrder P]

/-- `A` contains the predecessors in `D` of its elements. -/
def RelLower (A D : Finset P) : Prop := A ⊆ D ∧ ∀ x ∈ A, ∀ y ∈ D, y ≤ x → y ∈ A

lemma relLower_of_isLowerSet {A D : Finset P} (h : A ⊆ D) (hA : IsLowerSet (A : Set P)) :
    RelLower A D := ⟨h, fun _ hx _ _ hyx => hA hyx hx⟩

/-- Contraction for words, with `A` lower in `B` only. -/
theorem word_contraction_rel {A B : Finset P} (hA : RelLower A B) {k : ℕ} (hk : k ≤ #A)
    (u : Fin k → P) (hu : ∀ i, u i ∈ A) :
    (∏ i ∈ range k, ((#A : ℝ) - i) / ((#B : ℝ) - i)) * wordProb A u ≤ wordProb B u := by
  have hAB := hA.1
  obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (hk.trans (card_le_card hAB))
  have h := LinearExtension.contr_pt (α := B) (k := k) (l := l) (l' := l') (D := sub B B) (I := sub B A)
    ((card_sub (Subset.refl B)).trans hl) ((card_sub hAB).trans hl')
    (fun x hx => mem_sub.2 x.2)
    (fun x hx y _ hyx => mem_sub.2 (hA.2 x (mem_sub.1 hx) y y.2 hyx))
    (fun i => ⟨u i, hAB (hu i)⟩)
  rw [← ncard_pre (Subset.refl B), ← ncard_pre hAB, ← ncard_LinExt (Subset.refl B),
    ← ncard_LinExt hAB, rho_eq] at h
  rw [wordProb_eq hl', wordProb_eq hl, hl', hl]
  exact h

/-- `p_B(A) ≥ |A| / |B|`, with `A` lower in `B` only. -/
theorem contraction_rel {A B : Finset P} (hA : RelLower A B) :
    (#A : ℝ) / #B ≤ ∑ x ∈ A, firstProb B x := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast card_pos.2 (hne.mono hA.1)
  rw [div_le_iff₀ hB0, ← sum_r A, sum_mul]
  refine sum_le_sum fun x hx => ?_
  have h := word_contraction_rel hA (card_pos.2 hne) (fun _ : Fin 1 => x) fun _ => hx
  rw [← firstProb_eq_wordProb, ← firstProb_eq_wordProb] at h
  simp only [prod_range_one, Nat.cast_zero, sub_zero] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hB0] at h
  unfold r; exact h

/-- The linear extensions of `D` that begin with `u` are `u` followed by one of `D \ A`. -/
lemma ncard_prefix {k l : ℕ} {A D : Finset P} (hA : RelLower A D) {u : Fin k → P}
    (hu : u ∈ LinExt k A) (S : Set (Fin l → P)) :
    (LinExt (k + l) D ∩ {w | (∀ i, w (Fin.castAdd l i) = u i) ∧
      (fun j => w (Fin.natAdd k j)) ∈ S}).ncard = (LinExt l (D \ A) ∩ S).ncard := by
  have huA : ∀ i, u i ∈ A := fun i => by
    have : u i ∈ (A : Set P) := hu.2.1 ▸ Set.mem_range_self i
    exact this
  have hinj : Function.Injective fun w : Fin l → P => (Fin.append u w : Fin (k + l) → P) := by
    intro w w' h
    funext j
    have := congrFun h (Fin.natAdd k j)
    simpa using this
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext w
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine ⟨fun j => w (Fin.natAdd k j), ⟨⟨?_, ?_, ?_⟩, h5⟩, ?_⟩
    · exact fun a b hab => by simpa using h1 hab
    · ext x
      simp only [Set.mem_range, coe_sdiff, Set.mem_sdiff, mem_coe]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨by have : w (Fin.natAdd k j) ∈ (D : Set P) := h2 ▸ Set.mem_range_self _
                   exact this, fun hx => ?_⟩
        have : w (Fin.natAdd k j) ∈ Set.range u := by rw [hu.2.1]; exact hx
        obtain ⟨i, hi⟩ := this
        have := h1 ((h4 i).trans hi)
        have := congrArg Fin.val this
        simp at this; omega
      · rintro ⟨hx, hxA⟩
        have : x ∈ Set.range w := by rw [h2]; exact hx
        obtain ⟨i, rfl⟩ := this
        induction i using Fin.addCases with
        | left i => exact absurd (by rw [h4 i]; exact huA i) hxA
        | right j => exact ⟨j, rfl⟩
    · intro a b hab
      have := h3 _ _ hab
      simpa using this
    · funext i
      induction i using Fin.addCases with
      | left i => simp [h4 i]
      | right j => simp
  · rintro ⟨w', ⟨⟨h1, h2, h3⟩, h5⟩, rfl⟩
    have hw' : ∀ j, w' j ∈ D ∧ w' j ∉ A := fun j => by
      have : w' j ∈ ((D \ A : Finset P) : Set P) := h2 ▸ Set.mem_range_self j
      simpa using this
    refine ⟨⟨?_, ?_, ?_⟩, by simp, by simpa using h5⟩
    · intro a b
      induction a using Fin.addCases with
      | left a =>
        induction b using Fin.addCases with
        | left b => intro h; simp at h; rw [hu.1 h]
        | right b => intro h; simp at h; exact absurd (h ▸ huA a) (hw' b).2
      | right a =>
        induction b using Fin.addCases with
        | left b => intro h; simp at h; exact absurd (h ▸ huA b) (hw' a).2
        | right b => intro h; simp at h; rw [h1 h]
    · ext x
      simp only [Set.mem_range, mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.addCases with
        | left i => simpa using hA.1 (huA i)
        | right j => simpa using (hw' j).1
      · intro hx
        by_cases hxA : x ∈ A
        · have : x ∈ Set.range u := by rw [hu.2.1]; exact hxA
          obtain ⟨i, rfl⟩ := this
          exact ⟨Fin.castAdd l i, by simp⟩
        · have : x ∈ Set.range w' := by rw [h2]; simpa using ⟨hx, hxA⟩
          obtain ⟨i, rfl⟩ := this
          exact ⟨Fin.natAdd k i, by simp⟩
    · intro a b
      induction a using Fin.addCases with
      | left a =>
        induction b using Fin.addCases with
        | left b => intro h; simp at h; exact Fin.lt_def.2 (hu.2.2 _ _ h)
        | right b => intro _; exact Fin.lt_def.2 (by simp; omega)
      | right a =>
        induction b using Fin.addCases with
        | left b =>
          intro h; simp at h
          exact absurd (hA.2 _ (huA b) _ (hw' a).1 h.le) (hw' a).2
        | right b => intro h; simp at h; simpa using h3 _ _ h

lemma card_of_mem_LinExt {k : ℕ} {A : Finset P} {u : Fin k → P} (hu : u ∈ LinExt k A) :
    #A = k := by
  rw [← Set.ncard_coe_finset, ← hu.2.1, ← Set.image_univ, Set.ncard_image_of_injective _ hu.1]
  simp

/-- All the orders of `A` have the same probability to come first in `D`. -/
lemma wordProb_of_mem {k : ℕ} {A D : Finset P} (hA : RelLower A D) {u : Fin k → P}
    (hu : u ∈ LinExt k A) :
    wordProb D u = ((LinExt (#D - k) (D \ A)).ncard : ℝ) / (LinExt #D D).ncard := by
  have hk := card_of_mem_LinExt hu
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (hk ▸ card_le_card hA.1)
  have h := ncard_prefix (l := l) hA hu Set.univ
  simp only [Set.mem_univ, and_true, Set.inter_univ] at h
  rw [wordProb_eq hl, h, hl, Nat.add_sub_cancel_left]

/-- The law of the element that follows `u`. -/
lemma wordProb_snoc {k : ℕ} {A D : Finset P} (hA : RelLower A D) {u : Fin k → P}
    (hu : u ∈ LinExt k A) (z : P) :
    wordProb D (Fin.snoc u z : Fin (k + 1) → P) = wordProb D u * firstProb (D \ A) z := by
  have hk := card_of_mem_LinExt hu
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (hk ▸ card_le_card hA.1)
  have hc : #(D \ A) = l := by rw [card_sdiff_of_subset hA.1]; omega
  have h := ncard_prefix (l := l) hA hu {w | ∃ h : 0 < l, w ⟨0, h⟩ = z}
  have e : LinExt #D D ∩ {w | ∀ i : Fin (k + 1), ∃ h : (i : ℕ) < #D,
      w ⟨i, h⟩ = (Fin.snoc u z : Fin (k + 1) → P) i} = LinExt #D D ∩ {w |
        (∀ i : Fin k, ∃ h : (i : ℕ) < #D, w ⟨i, h⟩ = u i) ∧ ∃ h : k < #D, w ⟨k, h⟩ = z} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.snoc_castSucc,
      Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rw [wordProb_of_mem hA hu, firstProb, hc, ← h, wordProb, e]
  generalize #D = n at hl
  subst hl
  have hpos : ((LinExt l (D \ A)).ncard : ℝ) ≠ 0 := by
    have := ncard_LinExt_pos (D \ A)
    rw [hc] at this
    exact_mod_cast this.ne'
  rw [Nat.add_sub_cancel_left, div_mul_div_comm, mul_comm, mul_div_mul_right _ _ hpos]
  congr 4
  ext w
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => (h1 i).2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => ⟨by omega, h1 i⟩, by omega, h3⟩

/-- A word that begins a linear extension of `D` with positive probability. -/
lemma mem_of_wordProb_ne {k : ℕ} {D : Finset P} {u : Fin k → P} (h : wordProb D u ≠ 0) :
    u ∈ LinExt k (univ.image u) ∧ RelLower (univ.image u) D := by
  have hne : (LinExt #D D ∩ {w | ∀ i : Fin k, ∃ h : (i : ℕ) < #D, w ⟨i, h⟩ = u i}).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    exact h (by rw [wordProb, hcon]; simp)
  obtain ⟨w, ⟨h1, h2, h3⟩, h4⟩ := hne
  have hin : ∀ i, u i ∈ D := fun i => by
    obtain ⟨hi, e⟩ := h4 i
    have : w ⟨i, hi⟩ ∈ (D : Set P) := h2 ▸ Set.mem_range_self _
    exact e ▸ this
  refine ⟨⟨fun a b hab => ?_, by simp, fun a b hab => ?_⟩, ?_, ?_⟩
  · obtain ⟨ha, e⟩ := h4 a
    obtain ⟨hb, e'⟩ := h4 b
    have := h1 (e.trans (hab.trans e'.symm))
    exact Fin.ext (by simpa using this)
  · obtain ⟨ha, e⟩ := h4 a
    obtain ⟨hb, e'⟩ := h4 b
    have := h3 _ _ (e.symm ▸ e'.symm ▸ hab)
    simpa using this
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact hin i
  · intro x hx y hy hyx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rcases hyx.eq_or_lt with rfl | hlt
    · exact hx
    obtain ⟨hi, e⟩ := h4 i
    have : y ∈ Set.range w := by rw [h2]; exact hy
    obtain ⟨j, rfl⟩ := this
    have hj := h3 _ _ (e.symm ▸ hlt)
    have hji : (j : ℕ) < i := hj
    obtain ⟨hj', e'⟩ := h4 ⟨j, hji.trans i.2⟩
    exact mem_image.2 ⟨⟨j, hji.trans i.2⟩, mem_univ _, e'.symm⟩

lemma wordProb_nonneg {k : ℕ} (D : Finset P) (u : Fin k → P) : 0 ≤ wordProb D u := by
  unfold wordProb; positivity

/-- The words of length `k ≤ |D|` have total probability one. -/
lemma sum_wordProb {k : ℕ} {D : Finset P} (hk : k ≤ #D) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin k => D), wordProb D u = 1 := by
  have hf := LinExt_finite #D D
  unfold wordProb
  rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast (ncard_LinExt_pos D).ne')]
  have hc := card_eq_sum_card_fiberwise (s := hf.toFinset)
    (f := fun w => fun i : Fin k => w (Fin.castLE hk i))
    (t := Fintype.piFinset fun _ : Fin k => D) ?_
  · rw [Set.ncard_eq_toFinset_card _ hf, hc]
    push_cast
    refine sum_congr rfl fun u _ => ?_
    refine congrArg Nat.cast ((congrArg Set.ncard ?_).trans (Set.ncard_coe_finset _))
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, coe_filter, Set.Finite.mem_toFinset,
      funext_iff]
    exact and_congr_right fun _ => forall_congr' fun i =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2.trans_le hk, h⟩⟩
  · intro w hw
    have hw' := (hf.mem_toFinset.1 hw).2.1
    refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    have : w (Fin.castLE hk i) ∈ (D : Set P) := hw' ▸ Set.mem_range_self _
    exact this

lemma sum_wordProb_le {k : ℕ} (D : Finset P) (W : Finset (Fin k → P)) :
    ∑ u ∈ W, wordProb D u ≤ 1 := by
  by_cases hk : k ≤ #D
  · rw [← sum_wordProb hk]
    have h0 : ∀ u ∈ W, u ∉ W ∩ Fintype.piFinset (fun _ : Fin k => D) → wordProb D u = 0 := by
      intro u hu hn
      by_contra hne
      refine hn (mem_inter.2 ⟨hu, Fintype.mem_piFinset.2 fun i => ?_⟩)
      exact (mem_of_wordProb_ne hne).2.1 (mem_image_of_mem _ (mem_univ i))
    rw [← sum_subset inter_subset_left h0]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun u _ _ => wordProb_nonneg D u
  · refine (sum_eq_zero fun u _ => ?_).trans_le zero_le_one
    by_contra hne
    obtain ⟨h1, h2⟩ := mem_of_wordProb_ne hne
    exact hk (card_of_mem_LinExt h1 ▸ card_le_card h2.1)

lemma wordProb_snoc_le {k : ℕ} (D : Finset P) (u : Fin k → P) (z : P) :
    wordProb D (Fin.snoc u z : Fin (k + 1) → P) ≤ wordProb D u := by
  unfold wordProb
  gcongr
  · exact (LinExt_finite _ _).subset Set.inter_subset_left
  · intro h i
    have := h i.castSucc
    simpa using this

/-- The element that follows `u` avoids a set `F` disjoint from `B` with conditional probability at
least about `|B| / |D|`, if `B` is lower in `D`. -/
lemma sum_snoc_le {k : ℕ} {B D : Finset P} (hB : RelLower B D) (u : Fin k → P) (hk : k < #D)
    (F : Finset P) (hF : Disjoint F B) :
    ∑ z ∈ F, wordProb D (Fin.snoc u z : Fin (k + 1) → P)
      ≤ (1 - ((#B : ℝ) - k) / #D) * wordProb D u := by
  by_cases h0 : wordProb D u = 0
  · rw [h0, mul_zero]
    exact sum_nonpos fun z _ => (wordProb_snoc_le D u z).trans h0.le
  obtain ⟨hu, hA⟩ := mem_of_wordProb_ne h0
  set A := univ.image u
  have hAk := card_of_mem_LinExt hu
  rw [sum_congr rfl fun z _ => wordProb_snoc hA hu z, ← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (wordProb_nonneg _ _)
  have hD0 : (0 : ℝ) < #D := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hcD : #(D \ A) = #D - k := by rw [card_sdiff_of_subset hA.1, hAk]
  have hDA : (D \ A).Nonempty := card_pos.1 (by omega)
  have hrel : RelLower (B \ A) (D \ A) := by
    refine ⟨sdiff_subset_sdiff hB.1 (Subset.refl _), fun x hx y hy hyx => ?_⟩
    exact mem_sdiff.2 ⟨hB.2 x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1 hyx, (mem_sdiff.1 hy).2⟩
  have h1 := contraction_rel hrel
  have h2 : ∑ x ∈ B \ A, firstProb (D \ A) x + ∑ x ∈ F ∩ (D \ A), firstProb (D \ A) x ≤ 1 := by
    rw [← sum_union, ← sum_firstProb hDA]
    · exact sum_le_sum_of_subset_of_nonneg (union_subset hrel.1 inter_subset_right)
        fun x _ _ => firstProb_nonneg _ x
    · exact (hF.symm.mono sdiff_subset inter_subset_left)
  have h3 : ∑ x ∈ F, firstProb (D \ A) x = ∑ x ∈ F ∩ (D \ A), firstProb (D \ A) x := by
    refine (sum_subset inter_subset_left fun x hx hn => ?_).symm
    by_contra hne
    rw [firstProb_eq_wordProb] at hne
    exact hn (mem_inter.2 ⟨hx, (mem_of_wordProb_ne hne).2.1 (mem_image_of_mem _ (mem_univ 0))⟩)
  have h4 : ((#B : ℝ) - k) / #D ≤ (#(B \ A) : ℝ) / #(D \ A) := by
    have h5 : (#B : ℝ) - k ≤ #(B \ A) := by
      have := le_card_sdiff A B
      rw [hAk] at this
      have h6 : #B ≤ #(B \ A) + k := by omega
      have : (#B : ℝ) ≤ #(B \ A) + k := by exact_mod_cast h6
      linarith
    have h7 : (0 : ℝ) < #(D \ A) := by exact_mod_cast card_pos.2 hDA
    calc ((#B : ℝ) - k) / #D ≤ (#(B \ A) : ℝ) / #D := by gcongr
      _ ≤ _ := by gcongr; exact sdiff_subset
  rw [h3]; linarith

end UniverseBirth
