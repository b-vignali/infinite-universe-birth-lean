/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Labeling.BadProbability

/-!
# The volume of the increasing labelings with a label at most `1/2`

If `A` runs over down-sets of `S` that contain `x`, the labelings of `S` that are at most `1/2` on
`A` and at least `1/2` outside `A` have disjoint interiors and satisfy `f x ≤ 1/2`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace UniverseBirth

open Classical

variable {M : Type*} [PartialOrder M]

/-- Labelings of `S` with values in `[0, 1/2]` on `A` and in `[1/2, 1]` outside. -/
def cutAt (S A : Set M) : Set (S → ℝ) :=
  {f | (fun i : {i : S // (i : M) ∈ A} => f i) ∈ labelings {i : S | (i : M) ∈ A} 0 (0 + 1 / 2) ∧
    (fun i : {i : S // ¬ (i : M) ∈ A} => f i) ∈ labelings {i : S | ¬ (i : M) ∈ A} (1 / 2) (1 / 2 + 1 / 2)}

lemma measurableSet_labelings (S : Set M) [Finite S] (a b : ℝ) : MeasurableSet (labelings S a b) := by
  have : labelings S a b = (⋂ i : S, {f : S → ℝ | a ≤ f i ∧ f i ≤ b}) ∩
      ⋂ i : S, ⋂ j : S, {f : S → ℝ | i ≤ j → f i ≤ f j} := by
    ext f; simp [labelings]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)
  · by_cases h : i ≤ j
    · simpa [h] using measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [h]

/-- A subset of `S`, seen in `S`. -/
def subIso (S : Set M) (p : M → Prop) (T : Set M) (h : ∀ y, y ∈ T ↔ y ∈ S ∧ p y) :
    {i : S | p i} ≃o T where
  toFun i := ⟨i.1.1, (h _).2 ⟨i.1.2, i.2⟩⟩
  invFun i := ⟨⟨i.1, ((h _).1 i.2).1⟩, ((h _).1 i.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable {S : Set M} [Fintype S]

lemma measurableSet_cutAt (A : Set M) : MeasurableSet (cutAt S A) := by
  have : cutAt S A = {f | (fun i : {i : S // (i : M) ∈ A} => f i) ∈
        labelings {i : S | (i : M) ∈ A} 0 (0 + 1 / 2)} ∩
      {f | (fun i : {i : S // ¬ (i : M) ∈ A} => f i) ∈
        labelings {i : S | ¬ (i : M) ∈ A} (1 / 2) (1 / 2 + 1 / 2)} := rfl
  rw [this]
  refine MeasurableSet.inter ?_ ?_
  · exact (measurableSet_labelings {i : S | (i : M) ∈ A} 0 (0 + 1 / 2)).preimage
      (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)
  · exact (measurableSet_labelings {i : S | ¬ (i : M) ∈ A} (1 / 2) (1 / 2 + 1 / 2)).preimage
      (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)

lemma volume_cutAt {A : Set M} (hA : A ⊆ S) :
    volume (cutAt S A) = ENNReal.ofReal ((1 / 2) ^ S.ncard * (Z A * Z (S \ A))) := by
  have hS : S.Finite := toFinite S
  have h1 := (volume_preserving_piEquivPiSubtypeProd (fun _ : S => ℝ)
    fun i : S => (i : M) ∈ A).measure_preimage_equiv
      (labelings {i : S | (i : M) ∈ A} 0 (0 + 1 / 2) ×ˢ
        labelings {i : S | ¬ (i : M) ∈ A} (1 / 2) (1 / 2 + 1 / 2))
  have e1 := subIso S (· ∈ A) A fun y => ⟨fun h => ⟨hA h, h⟩, fun h => h.2⟩
  have e2 := subIso S (¬ · ∈ A) (S \ A) fun y => Iff.rfl
  have c1 : ({i : S | (i : M) ∈ A}).ncard = A.ncard := Nat.card_congr e1.toEquiv
  have c2 : ({i : S | ¬ (i : M) ∈ A}).ncard = (S \ A).ncard := Nat.card_congr e2.toEquiv
  have c3 : (S \ A).ncard + A.ncard = S.ncard := ncard_sdiff_add_ncard_of_subset hA hS
  refine h1.trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  have v1 := volume_labelings {i : S | (i : M) ∈ A} 0 (w := 1 / 2) (by norm_num)
  have v2 := volume_labelings {i : S | ¬ (i : M) ∈ A} (1 / 2) (w := 1 / 2) (by norm_num)
  rw [c1, Z_congr e1] at v1
  rw [c2, Z_congr e2] at v2
  refine (congrArg₂ (· * ·) v1 v2).trans ?_
  have p1 := Z_pos (hS.subset hA)
  rw [← ENNReal.ofReal_mul (by positivity), ← c3, pow_add]
  congr 1; ring

omit [Fintype S] in
lemma cutAt_subset {A : Set M} (hlow : ∀ a ∈ A, ∀ b ∈ S, b ≤ a → b ∈ A) {x : S}
    (hx : (x : M) ∈ A) : cutAt S A ⊆ {f ∈ labelings S 0 1 | f x ≤ 1 / 2} := by
  rintro f ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have b1 : ∀ i : S, (i : M) ∈ A → 0 ≤ f i ∧ f i ≤ 1 / 2 := fun i hi => by
    have := h1 ⟨i, hi⟩; simpa only [zero_add] using this
  have b2 : ∀ i : S, ¬ (i : M) ∈ A → 1 / 2 ≤ f i ∧ f i ≤ 1 := fun i hi => by
    have := h3 ⟨i, hi⟩; norm_num at this ⊢; exact this
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, (b1 x hx).2⟩
  · by_cases hi : (i : M) ∈ A
    · have := b1 i hi; constructor <;> linarith
    · have := b2 i hi; constructor <;> linarith
  · by_cases hi : (i : M) ∈ A <;> by_cases hj : (j : M) ∈ A
    · exact h2 ⟨i, hi⟩ ⟨j, hj⟩ hij
    · exact (b1 i hi).2.trans (b2 j hj).1
    · exact absurd (hlow j hj i i.2 hij) hi
    · exact h4 ⟨i, hi⟩ ⟨j, hj⟩ hij

lemma cutAt_inter {A A' : Set M} (hA : A ⊆ S) (hA' : A' ⊆ S) (h : A ≠ A') :
    volume (cutAt S A ∩ cutAt S A') = 0 := by
  have key : ∀ A A' : Set M, ∀ y : S, (y : M) ∈ A → (y : M) ∉ A' →
      volume (cutAt S A ∩ cutAt S A') = 0 := by
    intro A A' y hy hy'
    refine measure_mono_null (t := {f : S → ℝ | f y = 1 / 2}) ?_ (Measure.pi_hyperplane _ _ _)
    rintro f ⟨h1, h2⟩
    have a := (h1.1.1 ⟨y, hy⟩).2
    have b := (h2.2.1 ⟨y, hy'⟩).1
    simp only [zero_add] at a
    exact le_antisymm a b
  by_cases h1 : A ⊆ A'
  · obtain ⟨y, hy, hy'⟩ := not_subset.1 fun h2 => h (h1.antisymm h2)
    rw [inter_comm]; exact key A' A ⟨y, hA' hy⟩ hy hy'
  · obtain ⟨y, hy, hy'⟩ := not_subset.1 h1
    exact key A A' ⟨y, hA hy⟩ hy hy'

/-- The labelings cut at different down-sets add up. -/
lemma sum_le_volume {ι : Type*} (I : Finset ι) (A : ι → Set M) (hinj : InjOn A I)
    (hA : ∀ i ∈ I, A i ⊆ S) (hlow : ∀ i ∈ I, ∀ a ∈ A i, ∀ b ∈ S, b ≤ a → b ∈ A i) (x : S)
    (hx : ∀ i ∈ I, (x : M) ∈ A i) :
    (∑ i ∈ I, Z (A i) * Z (S \ A i)) / 2 ^ S.ncard
      ≤ (volume {f ∈ labelings S 0 1 | f x ≤ 1 / 2}).toReal := by
  have hS : S.Finite := toFinite S
  have hfin : volume {f ∈ labelings S 0 1 | f x ≤ 1 / 2} ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_labelings_one]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun f hf => hf.1)
  have h0 : ∀ i ∈ I, 0 ≤ (1 / 2 : ℝ) ^ S.ncard * (Z (A i) * Z (S \ A i)) := fun i hi =>
    mul_nonneg (by positivity) (mul_pos (Z_pos (hS.subset (hA i hi))) (Z_pos hS.sdiff)).le
  have h1 : volume (⋃ i ∈ I, cutAt S (A i))
      = ENNReal.ofReal (∑ i ∈ I, (1 / 2) ^ S.ncard * (Z (A i) * Z (S \ A i))) := by
    rw [measure_biUnion_finset₀ (fun i hi j hj hij =>
      cutAt_inter (hA i hi) (hA j hj) fun h => hij (hinj hi hj h))
      fun i _ => (measurableSet_cutAt _).nullMeasurableSet, ENNReal.ofReal_sum_of_nonneg h0]
    exact Finset.sum_congr rfl fun i hi => volume_cutAt (hA i hi)
  have h2 := measure_mono (μ := volume)
    (iUnion₂_subset fun i hi => cutAt_subset (hlow i hi) (hx i hi))
  rw [h1] at h2
  have h3 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  rw [← Finset.mul_sum] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [one_div, inv_pow]; field_simp

/-- If the ceiling is at least `1/2 + g` at `x`, a label at most `1/2` at `x` is bad. -/
lemma volume_le_badProb (x : S) {W : M → ℝ} {g : ℝ} (hW : 1 / 2 + g ≤ W x) :
    (volume {f ∈ labelings S 0 1 | f x ≤ 1 / 2}).toReal / Z S ≤ badProb S W g := by
  rw [badProb_eq]
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_ (measure_mono fun f hf =>
    ⟨hf.1, x, by linarith [hf.2]⟩)) (Z_pos (toFinite S)).le
  exact ne_top_of_le_ne_top (by rw [volume_labelings_one]; exact ENNReal.ofReal_ne_top)
    (measure_mono fun f hf => hf.1)

lemma badProb_nonneg (S : Set M) (W : M → ℝ) (g : ℝ) : 0 ≤ badProb S W g := by
  unfold badProb
  split_ifs with h
  · exact div_nonneg ENNReal.toReal_nonneg (Z_pos h).le
  · exact le_rfl

end UniverseBirth
