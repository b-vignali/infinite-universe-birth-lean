/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.FirstElements
public import UniverseBirth.NoFirstEvent.HalfVolume
public import UniverseBirth.NoFirstEvent.Outline

/-!
# One step of the descent

Proof of `DescentStep`: for a uniform increasing labeling `f` of `D`, the set `A = {f ≤ 1/2}` has a
binomial size, it is under the ceiling in `H` by comparison with `X ∩ R`, and the first birth of
`D` is that of `A`.
-/

@[expose] public section

open Finset

namespace UniverseBirth

open Classical UniverseBirth.LinearExtension

/-- The step in a finite order. -/
theorem descent_finite {α : Type*} [Fintype α] [PartialOrder α] {D E S : Finset α} (hED : E ⊆ D)
    (hup : ∀ x ∈ E, ∀ y ∈ D, x ≤ y → y ∈ E) (hES : E ⊆ S)
    (hlow : ∀ x ∈ E, ∀ y ∈ S, y ≤ x → y ∈ E) (bad : α → Prop) {ε t N : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∈ E, bad x → half S x / (2 ^ #S * vo S) ≤ ε) (hN : (#E : ℝ) ≤ N) (ht : 0 < t)
    (htn : t < #D / 2) (hδ : N * ε + #D / (4 * t ^ 2) < 1) (B : Set α) :
    ∃ A ∈ lows D, |(#A : ℝ) - #D / 2| ≤ t ∧ (∀ x ∈ A, x ∈ E → ¬ bad x) ∧
      massIn D B ≤ massIn A B + (N * ε + #D / (4 * t ^ 2)) := by
  set n := #D
  set δ := N * ε + n / (4 * t ^ 2)
  set c : ℝ := 2 ^ n * vo D
  have hc : 0 < c := mul_pos (by positivity) (vo_pos D)
  let w : Finset α → ℝ := fun A => vo A * vo (D \ A) / c
  have hw : ∀ A, 0 ≤ w A := fun A => div_nonneg (mul_pos (vo_pos _) (vo_pos _)).le hc.le
  have hbin : ∀ k ∈ range (n + 1), ∑ A ∈ lows D with #A = k, w A = (n.choose k : ℝ) / 2 ^ n := by
    intro k hk
    rw [← sum_div, sum_lows_card (Nat.lt_succ_iff.1 (mem_range.1 hk))]
    have := vo_pos D
    simp only [c]; field_simp; rfl
  have hchoose : ∑ k ∈ range (n + 1), (n.choose k : ℝ) / 2 ^ n = 1 := by
    rw [← sum_div, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast Nat.sum_range_choose n
  have hw1 : ∑ A ∈ lows D, w A = 1 := by
    rw [sum_lows_fiber, sum_congr rfl hbin, hchoose]
  -- size
  have hvar : ∑ A ∈ lows D with ¬ |(#A : ℝ) - n / 2| ≤ t, w A ≤ (n : ℝ) / (4 * t ^ 2) := by
    have h1 : ∑ A ∈ lows D, w A * ((#A : ℝ) - n / 2) ^ 2 = (n : ℝ) / 4 := by
      rw [sum_lows_fiber]
      have : ∀ k ∈ range (n + 1), ∑ A ∈ lows D with #A = k, w A * ((#A : ℝ) - n / 2) ^ 2
          = (n.choose k : ℝ) * ((k : ℝ) - n / 2) ^ 2 / 2 ^ n := by
        intro k hk
        rw [sum_congr rfl (g := fun A => w A * ((k : ℝ) - n / 2) ^ 2) fun A hA => by
          rw [(mem_filter.1 hA).2], ← sum_mul, hbin k hk]
        ring
      rw [sum_congr rfl this, ← sum_div, sum_choose_sq]
      field_simp
    have h2 : (∑ A ∈ lows D with ¬ |(#A : ℝ) - n / 2| ≤ t, w A) * t ^ 2 ≤ (n : ℝ) / 4 := by
      rw [← h1, sum_mul]
      refine (sum_le_sum fun A hA => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun A _ _ => mul_nonneg (hw A) (sq_nonneg _))
      refine mul_le_mul_of_nonneg_left ?_ (hw A)
      rw [← sq_abs ((#A : ℝ) - n / 2)]
      exact pow_le_pow_left₀ ht.le (not_le.1 (mem_filter.1 hA).2).le 2
    rw [← div_div, le_div_iff₀ (by positivity)]
    exact h2
  -- ceiling
  have hceil : ∑ A ∈ lows D with ∃ x ∈ A, x ∈ E ∧ bad x, w A ≤ N * ε := by
    have h1 : ∑ A ∈ lows D with ∃ x ∈ A, x ∈ E ∧ bad x, w A
        ≤ ∑ x ∈ E with bad x, ∑ A ∈ lows D with x ∈ A, w A := by
      rw [sum_congr rfl fun x _ => sum_filter (x ∈ ·) w, sum_comm]
      simp_rw [← sum_filter]
      rw [sum_filter]
      apply sum_le_sum
      intro A _
      split_ifs with h
      · obtain ⟨x, hxA, hxE, hb⟩ := h
        exact single_le_sum (f := fun _ => w A) (fun _ _ => hw A)
          (mem_filter.2 ⟨mem_filter.2 ⟨hxE, hb⟩, hxA⟩)
      · exact sum_nonneg fun _ _ => hw A
    have h2 : ∀ x ∈ E.filter bad, ∑ A ∈ lows D with x ∈ A, w A ≤ ε := by
      intro x hx
      obtain ⟨hxE, hb⟩ := mem_filter.1 hx
      rw [← sum_div]
      exact (half_compare hED hup hES hlow hxE).trans (hε x hxE hb)
    calc _ ≤ _ := h1
      _ ≤ ∑ x ∈ E with bad x, ε := sum_le_sum h2
      _ = #(E.filter bad) * ε := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N * ε := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans hN) hε0
  -- first birth
  let φ : Finset α → ℝ := fun A => if #A = 0 then massIn D B else massIn A B
  have hφ0 : ∀ A, 0 ≤ φ A := fun A => by
    simp only [φ]; split_ifs <;> exact massIn_nonneg' _ _
  have hφ1 : ∀ A, φ A ≤ 1 := fun A => by
    simp only [φ]; split_ifs <;> exact massIn_le_one' _ _
  have hφ : ∑ A ∈ lows D, w A * φ A = massIn D B := by
    rw [sum_lows_fiber]
    have : ∀ k ∈ range (n + 1), ∑ A ∈ lows D with #A = k, w A * φ A
        = (n.choose k : ℝ) / 2 ^ n * massIn D B := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [← hbin k hk, sum_mul]
        refine sum_congr rfl fun A hA => ?_
        simp only [φ]; rw [ite_eq_left ((mem_filter.1 hA).2.trans h0)]
      · have h := sum_lows_massIn h0 (Nat.lt_succ_iff.1 (mem_range.1 hk)) B
        have e : ∑ A ∈ lows D with #A = k, w A * φ A
            = (∑ A ∈ lows D with #A = k, vo A * vo (D \ A) * massIn A B) / c := by
          rw [sum_div]
          refine sum_congr rfl fun A hA => ?_
          have : ¬ #A = 0 := by rw [(mem_filter.1 hA).2]; omega
          simp only [φ, w]; rw [ite_eq_right this]; ring
        rw [e, h]
        have := vo_pos D
        simp only [c]; field_simp; exact mul_comm _ _
    rw [sum_congr rfl this, ← sum_mul, hchoose, one_mul]
  -- the good down-sets
  let good : Finset α → Prop := fun A => |(#A : ℝ) - n / 2| ≤ t ∧ ∀ x ∈ A, x ∈ E → ¬ bad x
  have hbad : ∑ A ∈ lows D with ¬ good A, w A ≤ δ := by
    have hsub : (lows D).filter (fun A => ¬ good A)
        ⊆ (lows D).filter (fun A => ∃ x ∈ A, x ∈ E ∧ bad x)
          ∪ (lows D).filter (fun A => ¬ |(#A : ℝ) - n / 2| ≤ t) := by
      intro A hA
      obtain ⟨h1, h2⟩ := mem_filter.1 hA
      by_cases h3 : |(#A : ℝ) - n / 2| ≤ t
      · refine mem_union_left _ (mem_filter.2 ⟨h1, ?_⟩)
        by_contra h4
        exact h2 ⟨h3, fun x hx hxE hb => h4 ⟨x, hx, hxE, hb⟩⟩
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h3⟩)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun A _ _ => hw A).trans ?_
    have := sum_union_inter (s₁ := (lows D).filter (fun A => ∃ x ∈ A, x ∈ E ∧ bad x))
      (s₂ := (lows D).filter (fun A => ¬ |(#A : ℝ) - n / 2| ≤ t)) (f := w)
    have h0 := sum_nonneg (s := (lows D).filter (fun A => ∃ x ∈ A, x ∈ E ∧ bad x)
      ∩ (lows D).filter (fun A => ¬ |(#A : ℝ) - n / 2| ≤ t)) fun A _ => hw A
    linarith
  have hsplit := sum_filter_add_sum_filter_not (lows D) good w
  have hsplit' := sum_filter_add_sum_filter_not (lows D) good fun A => w A * φ A
  have hgood : 0 < ∑ A ∈ lows D with good A, w A := by linarith
  have hbad' : ∑ A ∈ lows D with ¬ good A, w A * φ A ≤ δ :=
    (sum_le_sum fun A _ => mul_le_of_le_one_right (hw A) (hφ1 A)).trans hbad
  by_contra hcon
  push Not at hcon
  have hlt : ∀ A ∈ (lows D).filter good, φ A < massIn D B - δ := by
    intro A hA
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hA
    have := hcon A h1 h2 h3
    have hne : ¬ #A = 0 := fun h => by
      rw [h, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h2
      linarith
    simp only [φ]; rw [ite_eq_right hne]; linarith
  obtain ⟨A₀, hA₀, hw₀⟩ : ∃ A ∈ (lows D).filter good, 0 < w A := by
    by_contra h
    push Not at h
    exact absurd hgood (not_lt.2 (sum_nonpos h))
  have hm : 0 < massIn D B - δ := (hφ0 A₀).trans_lt (hlt A₀ hA₀)
  have h1 : ∑ A ∈ lows D with good A, w A * φ A
      < ∑ A ∈ lows D with good A, w A * (massIn D B - δ) :=
    sum_lt_sum (fun A hA => mul_le_mul_of_nonneg_left (hlt A hA).le (hw A))
      ⟨A₀, hA₀, mul_lt_mul_of_pos_left (hlt A₀ hA₀) hw₀⟩
  rw [← sum_mul] at h1
  have h2 : ∑ A ∈ lows D with good A, w A ≤ 1 := by
    have := sum_nonneg (s := (lows D).filter fun A => ¬ good A) fun A _ => hw A
    linarith
  have h3 := mul_le_of_le_one_left hm.le h2
  linarith

/-- `Z` and `vo` agree. -/
lemma vo_eq_Z {M : Type*} [PartialOrder M] {T : Set M} [Fintype T] (A : Finset T) :
    vo A = Z (Subtype.val '' (A : Set T)) := by
  let e : ((A : Set T) : Set T) ≃o (Subtype.val '' (A : Set T) : Set M) :=
    { toFun := fun i => ⟨i.1.1, i.1, i.2, rfl⟩
      invFun := fun i => ⟨⟨i.1, by obtain ⟨a, _, h⟩ := i.2; exact h ▸ a.2⟩, by
        obtain ⟨a, ha, h⟩ := i.2
        have : (⟨i.1, h ▸ a.2⟩ : T) = a := Subtype.ext h.symm
        rw [this]; exact ha⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [← Z_congr e]
  have h := volume_labelings_one (A : Set T)
  have h1 : MeasureTheory.volume (labelings (A : Set T) 0 1) = MeasureTheory.volume (OrderPolytope.OPs A) := rfl
  rw [h1, vol_eq] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (vo_pos A).le (Z_pos (Set.toFinite _)).le).1 h

/-- The comparison order: small labels are bad. -/
lemma half_le_badProb {M : Type*} [PartialOrder M] {T Y : Set M} [Fintype T] (hYT : Y ⊆ T)
    {S : Finset T} (hS : ∀ a : T, a ∈ S ↔ (a : M) ∈ Y) {x : T} (hx : x ∈ S) {W : M → ℝ} {g : ℝ}
    (hW : 1 / 2 + g ≤ W x) : half S x / (2 ^ #S * vo S) ≤ badProb Y W g := by
  have hY : Y.Finite := (Set.toFinite T).subset hYT
  have := hY.fintype
  have hSY : Subtype.val '' (S : Set T) = Y := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (hS a).1 ha
    · intro hy; exact ⟨⟨y, hYT hy⟩, (hS _).2 hy, rfl⟩
  have hcard : #S = Y.ncard := by
    rw [← hSY, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have h1 := sum_le_volume (S := Y) ((lows S).filter (x ∈ ·))
    (fun A : Finset T => Subtype.val '' (A : Set T))
    (fun A _ A' _ h => coe_injective (Subtype.val_injective.image_injective h))
    (fun A hA => by
      rw [← hSY]
      exact Set.image_mono (coe_subset.2 (mem_lows.1 (mem_filter.1 hA).1).1))
    (fun A hA a ha b hb hba => by
      obtain ⟨a, ha, rfl⟩ := ha
      exact ⟨⟨b, hYT hb⟩, (mem_lows.1 (mem_filter.1 hA).1).2 a ha ⟨b, hYT hb⟩ ((hS _).2 hb) hba, rfl⟩)
    ⟨x, (hS x).1 hx⟩ (fun A hA => ⟨x, (mem_filter.1 hA).2, rfl⟩)
  have h2 := volume_le_badProb (S := Y) ⟨x, (hS x).1 hx⟩ hW
  refine le_trans ?_ h2
  rw [vo_eq_Z S, hSY, ← div_div]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h1) (Z_pos hY).le
  rw [hcard, half]
  congr 1
  refine sum_congr (by ext A; simp only [mem_filter]) fun A hA => ?_
  have h5 := vo_eq_Z (S \ A)
  rw [coe_sdiff, Set.image_sdiff Subtype.val_injective, hSY] at h5
  rw [vo_eq_Z A, ← h5]
  congr!

/-- **One step of the descent.** -/
theorem descentStep : DescentStep := by
  intro M _ X H R D W g ε t hD hH hRH hfin hDR hbp ht htn hδ B
  set Y : Set M := X ∩ R
  let DM : Finset M := D.map (Function.Embedding.subtype _)
  have hDM : ∀ y, y ∈ DM ↔ ∃ h : y ∈ X, (⟨y, h⟩ : X) ∈ D := by
    intro y; simp [DM]
  let T : Set M := DM ∪ Y
  have hT : T.Finite := DM.finite_toSet.union hfin
  have : Fintype T := hT.fintype
  let D' : Finset T := univ.filter fun a => (a : M) ∈ DM
  let S' : Finset T := univ.filter fun a => (a : M) ∈ Y
  let E' : Finset T := univ.filter fun a => (a : M) ∈ DM ∧ (a : M) ∈ H
  have mD : ∀ a : T, a ∈ D' ↔ (a : M) ∈ DM := fun a => by simp [D']
  have mS : ∀ a : T, a ∈ S' ↔ (a : M) ∈ Y := fun a => by simp [S']
  have mE : ∀ a : T, a ∈ E' ↔ (a : M) ∈ DM ∧ (a : M) ∈ H := fun a => by simp [E']
  have hES : E' ⊆ S' := fun a ha => by
    obtain ⟨h1, h2⟩ := (mE a).1 ha
    obtain ⟨h3, h4⟩ := (hDM _).1 h1
    exact (mS a).2 ⟨h3, hDR _ h4 h2⟩
  have hSY : Subtype.val '' (S' : Set T) = Y := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (mS a).1 ha
    · intro hy; exact ⟨⟨y, Or.inr hy⟩, (mS _).2 hy, rfl⟩
  have hcS : #S' = Y.ncard := by
    rw [← hSY, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hmap : D'.map (Function.Embedding.subtype _) = DM := by
    ext y
    simp only [mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (mD a).1 ha
    · intro hy; exact ⟨⟨y, Or.inl hy⟩, (mD _).2 hy, rfl⟩
  have hcD : #D' = #D := by
    have h1 := card_map (s := D') (Function.Embedding.subtype (· ∈ T))
    have h2 := card_map (s := D) (Function.Embedding.subtype (· ∈ X))
    rw [hmap] at h1
    exact h1.symm.trans h2
  let B' : Set M := Subtype.val '' B
  have hB' : (OrderEmbedding.subtype (· ∈ X)) ⁻¹' B' = B :=
    Set.preimage_image_eq B Subtype.val_injective
  -- masses do not depend on the ambient order
  have hmass : ∀ (A : Finset X) (A' : Finset T),
      A'.map (Function.Embedding.subtype _) = A.map (Function.Embedding.subtype _) →
      massIn A' ((OrderEmbedding.subtype (· ∈ T)) ⁻¹' B') = massIn A B := by
    intro A A' h
    have h1 := massIn_map (OrderEmbedding.subtype (· ∈ T)) A' B'
    have h2 := massIn_map (OrderEmbedding.subtype (· ∈ X)) A B'
    rw [hB'] at h2
    rw [← h1, ← h2]
    exact congrArg (massIn · B') h
  obtain ⟨A', hA', h1, h2, h3⟩ := descent_finite (D := D') (E := E') (S := S')
    (fun a ha => (mD a).2 ((mE a).1 ha).1)
    (fun a ha b hb hab => (mE b).2 ⟨(mD b).1 hb, hH hab ((mE a).1 ha).2⟩) hES
    (fun a ha b hb hba => by
      obtain ⟨h1, h2⟩ := (mE a).1 ha
      obtain ⟨h3, h4⟩ := (hDM _).1 h1
      obtain ⟨h5, h6⟩ := (mS b).1 hb
      exact (mE b).2 ⟨(hDM _).2 ⟨h5, hD (show (⟨b, h5⟩ : X) ≤ ⟨a, h3⟩ from hba) h4⟩, hRH h6⟩)
    (fun a => 1 / 2 + g ≤ W a) (ε := ε) (t := t) (N := Y.ncard) ((badProb_nonneg _ _ _).trans hbp)
    (fun a ha hW => (half_le_badProb Set.subset_union_right mS (hES ha) hW).trans hbp)
    (by rw [← hcS]; exact_mod_cast card_le_card hES) ht (by rw [hcD]; exact htn)
    (by rw [hcD]; exact hδ) ((OrderEmbedding.subtype (· ∈ T)) ⁻¹' B')
  obtain ⟨hA'D, hA'l⟩ := mem_lows.1 hA'
  let A : Finset X := D.filter fun x => ∃ a ∈ A', (a : M) = x
  have mA : ∀ x : X, x ∈ A ↔ x ∈ D ∧ ∃ a ∈ A', (a : M) = x := fun x => mem_filter
  have hAmap : A'.map (Function.Embedding.subtype _) = A.map (Function.Embedding.subtype _) := by
    ext y
    simp only [mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h4, h5⟩ := (hDM _).1 ((mD a).1 (hA'D ha))
      exact ⟨⟨a, h4⟩, (mA _).2 ⟨h5, a, ha, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨-, a, ha, h⟩ := (mA x).1 hx
      exact ⟨a, ha, h⟩
  have hcA : #A' = #A := by
    have h4 := card_map (s := A') (Function.Embedding.subtype (· ∈ T))
    have h5 := card_map (s := A) (Function.Embedding.subtype (· ∈ X))
    rw [hAmap] at h4
    exact h4.symm.trans h5
  refine ⟨A, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro x y hyx hx
    obtain ⟨hxD, a, ha, hax⟩ := (mA x).1 (mem_coe.1 hx)
    have hyD : y ∈ D := hD hyx hxD
    have hyT : (y : M) ∈ T := Or.inl ((hDM _).2 ⟨y.2, hyD⟩)
    refine mem_coe.2 ((mA y).2 ⟨hyD, ⟨y, hyT⟩, hA'l a ha ⟨y, hyT⟩
      ((mD _).2 ((hDM _).2 ⟨y.2, hyD⟩)) ?_, rfl⟩)
    change (y : M) ≤ a
    rw [hax]; exact hyx
  · rw [← hcA, ← hcD]; exact h1
  · intro x hx hxH
    obtain ⟨hxD, a, ha, hax⟩ := (mA x).1 hx
    have := h2 a ha ((mE a).2 ⟨(mD a).1 (hA'D ha), hax ▸ hxH⟩)
    rw [← hax]; exact not_le.1 this
  · rw [hmass D D' hmap, hmass A A' hAmap, hcD] at h3
    exact h3

end UniverseBirth
