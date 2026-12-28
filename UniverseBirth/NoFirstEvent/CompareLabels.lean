/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.LinearExtension.Fishburn

/-!
# Comparison of the labels of two finite orders

For a finite order `D` and `x ∈ D`, the number `half D x` is `2 ^ |D|` times the volume of the
increasing labelings of `D` with `f x ≤ 1/2`. If `E` is an up-set of `D` and a down-set of `S`, then
the probability that the label of `x ∈ E` is at most `1/2` is smaller in `D` than in `S`. The proof
is discrete (FKG inequality on maps to `Fin (2 m)`), then `m → ∞`.
-/

@[expose] public section

open Set Filter Topology

namespace UniverseBirth

open UniverseBirth.LinearExtension Classical

variable {α : Type*} [Fintype α] [PartialOrder α]

/-- The down-sets of `D`. -/
noncomputable def lows (D : Finset α) : Finset (Finset α) :=
  D.powerset.filter fun A => ∀ x ∈ A, ∀ y ∈ D, y ≤ x → y ∈ A

lemma mem_lows {A D : Finset α} :
    A ∈ lows D ↔ A ⊆ D ∧ ∀ x ∈ A, ∀ y ∈ D, y ≤ x → y ∈ A := by simp [lows]

/-- `2 ^ |D|` times the volume of the increasing labelings of `D` with `f x ≤ 1/2`. -/
noncomputable def half (D : Finset α) (x : α) : ℝ :=
  ∑ A ∈ lows D with x ∈ A, vo A * vo (D \ A)

variable {M : ℕ} [NeZero M]

/-- Maps with a small value at `x`. -/
noncomputable def small (M : ℕ) [NeZero M] (m : ℕ) (D : Finset α) (x : α) : Finset (α → Fin M) :=
  (Cm M D).filter fun f => (f x : ℕ) < m

lemma small_card_split (m : ℕ) (D : Finset α) (x : α) :
    (small M m D x).card + ((Cm M D).filter fun f => ¬ (f x : ℕ) < m).card = (Cm M D).card :=
  Finset.card_filter_add_card_filter_not _

/-- Adding points below raises the labels. -/
lemma small_up {D E : Finset α} (hE : E ⊆ D) (hup : ∀ x ∈ E, ∀ y ∈ D, x ≤ y → y ∈ E) {x : α}
    (hx : x ∈ E) (m : ℕ) :
    (Cm M E).card * (small M m D x).card ≤ (Cm M D).card * (small M m E x).card := by
  set U := D \ E
  have hUD : U ⊆ D := Finset.sdiff_subset
  have hDU : D \ U = E := Finset.sdiff_sdiff_eq_self hE
  have key := neg_corr (Cm M E)
    (fun a ha b hb => by
      rw [mem_Cm] at ha hb ⊢
      exact ⟨fun i hi j hj hij => inf_le_inf (ha.1 i hi j hj hij) (hb.1 i hi j hj hij),
        fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩)
    (fun a ha b hb => by
      rw [mem_Cm] at ha hb ⊢
      exact ⟨fun i hi j hj hij => sup_le_sup (ha.1 i hi j hj hij) (hb.1 i hi j hj hij),
        fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩)
    (fun h => ((lo M U E h).card : ℝ)) (fun h => if (h x : ℕ) < m then (1 : ℝ) else 0)
    (fun h => Nat.cast_nonneg _) (fun a b hab => Nat.cast_le.2 (lo_mono U E hab))
    (fun a b hab => by
      have h : (a x : ℕ) ≤ b x := hab x
      dsimp only
      split_ifs <;> first | omega | norm_num)
    1 (fun h => by split_ifs <;> norm_num)
  have c1 : ((small M m D x).card : ℝ)
      ≤ ∑ h ∈ Cm M E, ((lo M U E h).card : ℝ) * (if (h x : ℕ) < m then (1 : ℝ) else 0) := by
    have e : ∑ h ∈ Cm M E, ((lo M U E h).card : ℝ) * (if (h x : ℕ) < m then (1 : ℝ) else 0)
        = ((∑ h ∈ small M m E x, (lo M U E h).card : ℕ) : ℝ) := by
      rw [small, Finset.sum_filter]; push_cast
      exact Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
    rw [e, Nat.cast_le, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun f => ⟨rs E f, rs U f⟩) ?_ ?_
    · intro f hf
      obtain ⟨hf, hfx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hf)
      refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨rs_mem hE hf, ?_⟩,
        Finset.mem_filter.2 ⟨rs_mem hUD hf, fun i hi j hj hij => ?_⟩⟩)
      · simpa only [rs, hx, ite_true] using hfx
      · simpa only [rs, hi, hj, ite_true] using (mem_Cm.1 hf).1 i (hUD hi) j (hE hj) hij
    · intro f hf g hg hfg
      have hf := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).1).2
      have hg := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).1).2
      simp only [Sigma.mk.injEq, heq_eq_eq] at hfg
      funext y
      have e1 := congrFun hfg.1 y
      have e2 := congrFun hfg.2 y
      by_cases hD : y ∈ D
      · by_cases hy : y ∈ E
        · simpa [rs, hy] using e1
        · simpa [rs, U, hy, hD] using e2
      · rw [hf y hD, hg y hD]
  have c2 : ∑ h ∈ Cm M E, ((lo M U E h).card : ℝ) ≤ (Cm M D).card := by
    have := count_I (M := M) hUD (fun a ha b hb hba => Finset.mem_sdiff.2 ⟨hb, fun hbE =>
      (Finset.mem_sdiff.1 ha).2 (hup b hbE a (hUD ha) hba)⟩)
    rw [hDU] at this
    exact_mod_cast this
  have c3 : ∑ h ∈ Cm M E, (if (h x : ℕ) < m then (1 : ℝ) else 0) = (small M m E x).card := by
    rw [small, Finset.card_filter]; push_cast; rfl
  rw [c3] at key
  have := (mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (Cm M E).card)).trans
    (key.trans (mul_le_mul_of_nonneg_right c2 (Nat.cast_nonneg _)))
  exact_mod_cast this

/-- Adding points above lowers the labels. -/
lemma small_low {S E : Finset α} (hE : E ⊆ S) (hlow : ∀ x ∈ E, ∀ y ∈ S, y ≤ x → y ∈ E) {x : α}
    (hx : x ∈ E) (m : ℕ) :
    (Cm M S).card * (small M m E x).card ≤ (Cm M E).card * (small M m S x).card := by
  set F := S \ E
  have hFS : F ⊆ S := Finset.sdiff_subset
  have key := neg_corr (Cm M E)
    (fun a ha b hb => by
      rw [mem_Cm] at ha hb ⊢
      exact ⟨fun i hi j hj hij => inf_le_inf (ha.1 i hi j hj hij) (hb.1 i hi j hj hij),
        fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩)
    (fun a ha b hb => by
      rw [mem_Cm] at ha hb ⊢
      exact ⟨fun i hi j hj hij => sup_le_sup (ha.1 i hi j hj hij) (hb.1 i hi j hj hij),
        fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩)
    (fun h => if ¬ (h x : ℕ) < m then (1 : ℝ) else 0) (fun h => ((up M F E h).card : ℝ))
    (fun h => by split_ifs <;> norm_num)
    (fun a b hab => by
      have h : (a x : ℕ) ≤ b x := hab x
      dsimp only
      split_ifs <;> first | omega | norm_num)
    (fun a b hab => Nat.cast_le.2 (up_anti F E hab))
    ((Finset.univ : Finset (α → Fin M)).card : ℝ)
    (fun h => Nat.cast_le.2 (Finset.card_le_card (Finset.subset_univ _)))
  have c1 : (((Cm M S).filter fun f => ¬ (f x : ℕ) < m).card : ℝ)
      ≤ ∑ h ∈ Cm M E, (if ¬ (h x : ℕ) < m then (1 : ℝ) else 0) * ((up M F E h).card : ℝ) := by
    have e : ∑ h ∈ Cm M E, (if ¬ (h x : ℕ) < m then (1 : ℝ) else 0) * ((up M F E h).card : ℝ)
        = ((∑ h ∈ (Cm M E).filter fun f => ¬ (f x : ℕ) < m, (up M F E h).card : ℕ) : ℝ) := by
      rw [Finset.sum_filter]; push_cast
      exact Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
    rw [e, Nat.cast_le, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun f => ⟨rs E f, rs F f⟩) ?_ ?_
    · intro f hf
      obtain ⟨hf, hfx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hf)
      refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨rs_mem hE hf, ?_⟩,
        Finset.mem_filter.2 ⟨rs_mem hFS hf, fun i hi j hj hij => ?_⟩⟩)
      · simpa only [rs, hx, ite_true] using hfx
      · simpa only [rs, hi, hj, ite_true] using (mem_Cm.1 hf).1 i (hE hi) j (hFS hj) hij
    · intro f hf g hg hfg
      have hf := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).1).2
      have hg := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).1).2
      simp only [Sigma.mk.injEq, heq_eq_eq] at hfg
      funext y
      have e1 := congrFun hfg.1 y
      have e2 := congrFun hfg.2 y
      by_cases hD : y ∈ S
      · by_cases hy : y ∈ E
        · simpa [rs, hy] using e1
        · simpa [rs, F, hy, hD] using e2
      · rw [hf y hD, hg y hD]
  have c2 : ∑ h ∈ Cm M E, ((up M F E h).card : ℝ) ≤ (Cm M S).card := by
    have := count_E (M := M) hE (Finset.empty_subset E) hlow
    simp only [Finset.sdiff_empty] at this
    exact_mod_cast this
  have c3 : ∑ h ∈ Cm M E, (if ¬ (h x : ℕ) < m then (1 : ℝ) else 0)
      = ((Cm M E).filter fun f => ¬ (f x : ℕ) < m).card := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [c3] at key
  have h := (mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (Cm M E).card)).trans
    (key.trans (mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg _)))
  have s1 : ((small M m S x).card : ℝ) + ((Cm M S).filter fun f => ¬ (f x : ℕ) < m).card
      = (Cm M S).card := by exact_mod_cast small_card_split m S x
  have s2 : ((small M m E x).card : ℝ) + ((Cm M E).filter fun f => ¬ (f x : ℕ) < m).card
      = (Cm M E).card := by exact_mod_cast small_card_split m E x
  have : ((Cm M S).card : ℝ) * (small M m E x).card ≤ (Cm M E).card * (small M m S x).card := by
    rw [← eq_sub_iff_add_eq'] at s1 s2
    rw [s1, s2] at h
    nlinarith
  exact_mod_cast this

section split

variable {m : ℕ} [NeZero m] [NeZero (2 * m)]

/-- Lower half of a map to `Fin (2 m)`. -/
noncomputable def lowPart (m : ℕ) [NeZero m] (A : Finset α) (f : α → Fin (2 * m)) : α → Fin m := fun y =>
  if h : y ∈ A ∧ (f y : ℕ) < m then ⟨f y, h.2⟩ else 0

/-- Upper half of a map to `Fin (2 m)`. -/
noncomputable def highPart (m : ℕ) [NeZero m] (F : Finset α) (f : α → Fin (2 * m)) : α → Fin m := fun y =>
  if y ∈ F then ⟨(f y : ℕ) - m, by have := (f y).2; have := NeZero.pos m; omega⟩ else 0

/-- Gluing of two halves. -/
noncomputable def glue (A F : Finset α) (p : (α → Fin m) × (α → Fin m)) : α → Fin (2 * m) := fun y =>
  if y ∈ A then ⟨p.1 y, by have := (p.1 y).2; omega⟩
  else if y ∈ F then ⟨(p.2 y : ℕ) + m, by have := (p.2 y).2; omega⟩ else 0

lemma small_le {D : Finset α} {x : α} (hx : x ∈ D) : (small (2 * m) m D x).card
    ≤ ∑ A ∈ lows D with x ∈ A, (Cm m A).card * (Cm m (D \ A)).card := by
  simp_rw [← Finset.card_product]
  rw [← Finset.card_sigma]
  let L : (α → Fin (2 * m)) → Finset α := fun f => D.filter fun y => (f y : ℕ) < m
  have hL : ∀ f y, y ∈ L f ↔ y ∈ D ∧ (f y : ℕ) < m := fun f y => Finset.mem_filter
  refine Finset.card_le_card_of_injOn
    (fun f => ⟨L f, (lowPart m (L f) f, highPart m (D \ L f) f)⟩) ?_ ?_
  · intro f hf
    obtain ⟨hf, hfx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hf)
    have hm := (mem_Cm.1 hf).1
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_lows.2
      ⟨Finset.filter_subset _ _, fun a ha b hb hba => ?_⟩, (hL f x).2 ⟨hx, hfx⟩⟩,
      Finset.mem_product.2 ⟨mem_Cm.2 ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩,
        mem_Cm.2 ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩⟩⟩)
    · have ha := (hL f a).1 ha
      have h : (f b : ℕ) ≤ f a := hm b hb a ha.1 hba
      exact (hL f b).2 ⟨hb, h.trans_lt ha.2⟩
    · have hi' : i ∈ L f := hi
      have hj' : j ∈ L f := hj
      have h : (f i : ℕ) ≤ f j := hm i ((hL f i).1 hi').1 j ((hL f j).1 hj').1 hij
      simp only [lowPart]
      rw [dite_eq_left ⟨hi', ((hL f i).1 hi').2⟩, dite_eq_left ⟨hj', ((hL f j).1 hj').2⟩]
      exact h
    · have hi' : i ∉ L f := hi
      simp only [lowPart]
      rw [dite_eq_right fun h => hi' h.1]
    · have hi' : i ∈ D \ L f := hi
      have hj' : j ∈ D \ L f := hj
      have h : (f i : ℕ) ≤ f j := hm i (Finset.mem_sdiff.1 hi').1 j (Finset.mem_sdiff.1 hj').1 hij
      simp only [highPart]
      rw [ite_eq_left hi', ite_eq_left hj']
      exact Nat.sub_le_sub_right h m
    · have hi' : i ∉ D \ L f := hi
      simp only [highPart]
      rw [ite_eq_right hi']
  · intro f hf g hg hfg
    have hf := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).1).2
    have hg := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).1).2
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at hfg
    obtain ⟨h1, h2, h3⟩ := hfg
    funext y
    have e2 := congrFun h2 y
    have e3 := congrFun h3 y
    by_cases hD : y ∈ D
    · by_cases hy : y ∈ L f
      · have hy' := h1 ▸ hy
        simp only [lowPart] at e2
        rw [dite_eq_left ⟨hy, ((hL f y).1 hy).2⟩, dite_eq_left ⟨hy', ((hL g y).1 hy').2⟩] at e2
        exact Fin.ext (Fin.mk.inj e2)
      · have hy' := h1 ▸ hy
        have a1 : ¬ (f y : ℕ) < m := fun h => hy ((hL f y).2 ⟨hD, h⟩)
        have a2 : ¬ (g y : ℕ) < m := fun h => hy' ((hL g y).2 ⟨hD, h⟩)
        simp only [highPart] at e3
        rw [ite_eq_left (Finset.mem_sdiff.2 ⟨hD, hy⟩), ite_eq_left (Finset.mem_sdiff.2 ⟨hD, hy'⟩)] at e3
        have := Fin.mk.inj e3
        exact Fin.ext (by omega)
    · rw [hf y hD, hg y hD]

lemma le_small (D : Finset α) (x : α) :
    ∑ A ∈ lows D with x ∈ A, (Cm m A).card * (Cm m (D \ A)).card ≤ (small (2 * m) m D x).card := by
  simp_rw [← Finset.card_product]
  rw [← Finset.card_sigma]
  have hA : ∀ A F (p : (α → Fin m) × (α → Fin m)) y, y ∈ A → (glue A F p y : ℕ) = p.1 y := by
    intro A F p y hy; simp only [glue]; rw [ite_eq_left hy]
  have hF : ∀ A F (p : (α → Fin m) × (α → Fin m)) y, y ∉ A → y ∈ F →
      (glue A F p y : ℕ) = p.2 y + m := by
    intro A F p y hy hy'; simp only [glue]; rw [ite_eq_right hy, ite_eq_left hy']
  have h0 : ∀ A F (p : (α → Fin m) × (α → Fin m)) y, y ∉ A → y ∉ F → glue A F p y = 0 := by
    intro A F p y hy hy'; simp only [glue]; rw [ite_eq_right hy, ite_eq_right hy']
  refine Finset.card_le_card_of_injOn (fun q => glue q.1 (D \ q.1) q.2) ?_ ?_
  · rintro ⟨A, p⟩ hq
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
    obtain ⟨h1, hxA⟩ := Finset.mem_filter.1 h1
    obtain ⟨hAD, hl⟩ := mem_lows.1 h1
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 h2
    have p1 := (mem_Cm.1 p1).1
    have p2 := (mem_Cm.1 p2).1
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_Cm.2 ⟨fun i hi j hj hij => ?_,
      fun i hi => ?_⟩, ?_⟩)
    · change ((glue A (D \ A) p i : Fin (2 * m)) : ℕ) ≤ (glue A (D \ A) p j : Fin (2 * m))
      by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
      · rw [hA _ _ _ _ hiA, hA _ _ _ _ hjA]; exact p1 i hiA j hjA hij
      · rw [hA _ _ _ _ hiA, hF _ _ _ _ hjA (Finset.mem_sdiff.2 ⟨hj, hjA⟩)]
        have := (p.1 i).2; omega
      · exact absurd (hl j hjA i hi hij) hiA
      · rw [hF _ _ _ _ hiA (Finset.mem_sdiff.2 ⟨hi, hiA⟩), hF _ _ _ _ hjA (Finset.mem_sdiff.2 ⟨hj, hjA⟩)]
        exact Nat.add_le_add_right (p2 i (Finset.mem_sdiff.2 ⟨hi, hiA⟩) j
          (Finset.mem_sdiff.2 ⟨hj, hjA⟩) hij) m
    · exact h0 _ _ _ _ (fun h => hi (hAD h)) fun h => hi (Finset.mem_sdiff.1 h).1
    · change ((glue A (D \ A) p x : Fin (2 * m)) : ℕ) < m
      rw [hA _ _ _ _ hxA]; exact (p.1 x).2
  · rintro ⟨A, p⟩ hq ⟨A', p'⟩ hq' he
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
    obtain ⟨h1', h2'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq')
    have hAD := (mem_lows.1 (Finset.mem_filter.1 h1).1).1
    have hAD' := (mem_lows.1 (Finset.mem_filter.1 h1').1).1
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 h2
    obtain ⟨p1', p2'⟩ := Finset.mem_product.1 h2'
    have p1 := (mem_Cm.1 p1).2
    have p2 := (mem_Cm.1 p2).2
    have p1' := (mem_Cm.1 p1').2
    have p2' := (mem_Cm.1 p2').2
    have e : ∀ y, ((glue A (D \ A) p y : Fin (2 * m)) : ℕ) = (glue A' (D \ A') p' y : Fin (2 * m)) :=
      fun y => congrArg Fin.val (congrFun he y)
    have key : ∀ (A A' : Finset α) (p p' : (α → Fin m) × (α → Fin m)), A ⊆ D →
        (∀ y, ((glue A (D \ A) p y : Fin (2 * m)) : ℕ) = (glue A' (D \ A') p' y : Fin (2 * m))) →
        A ⊆ A' := by
      intro A A' p p' hAD e y hy
      by_contra hy'
      have := e y
      rw [hA _ _ _ _ hy, hF _ _ _ _ hy' (Finset.mem_sdiff.2 ⟨hAD hy, hy'⟩)] at this
      have := (p.1 y).2
      omega
    obtain rfl : A = A' := (key A A' p p' hAD e).antisymm (key A' A p' p hAD' fun y => (e y).symm)
    have q1 : p.1 = p'.1 := by
      funext y
      by_cases hy : y ∈ A
      · have := e y
        rw [hA _ _ _ _ hy, hA _ _ _ _ hy] at this
        exact Fin.ext this
      · rw [p1 y hy, p1' y hy]
    have q2 : p.2 = p'.2 := by
      funext y
      by_cases hy : y ∈ D \ A
      · have := e y
        have hn := (Finset.mem_sdiff.1 hy).2
        rw [hF _ _ _ _ hn hy, hF _ _ _ _ hn hy] at this
        exact Fin.ext (by omega)
      · rw [p2 y hy, p2' y hy]
    rw [Prod.ext q1 q2]

end split

/-- **Comparison.** If `E` is an up-set of `D` and a down-set of `S`, a label is at most `1/2` with
a smaller probability in `D` than in `S`. -/
theorem half_compare {D E S : Finset α} (hED : E ⊆ D) (hup : ∀ x ∈ E, ∀ y ∈ D, x ≤ y → y ∈ E)
    (hES : E ⊆ S) (hlow : ∀ x ∈ E, ∀ y ∈ S, y ≤ x → y ∈ E) {x : α} (hx : x ∈ E) :
    half D x / (2 ^ D.card * vo D) ≤ half S x / (2 ^ S.card * vo S) := by
  set n := D.card
  set s := S.card
  have hlim : Tendsto (fun m : ℕ => vo D * (2 + (n : ℝ) / m) ^ n * (half S x * (1 + (s : ℝ) / m) ^ s))
      atTop (𝓝 (vo D * (2 + 0) ^ n * (half S x * (1 + 0) ^ s))) :=
    (((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ))).pow n).const_mul _).mul
      (((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (s : ℝ))).pow s).const_mul _)
  simp only [add_zero, one_pow, mul_one] at hlim
  have hmain : half D x * (vo S * 2 ^ s) ≤ vo D * 2 ^ n * half S x := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 * m) := ⟨by omega⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hcard : ∀ {A T : Finset α}, A ∈ lows T → A.card + (T \ A).card = T.card := fun h => by
      have := Finset.card_sdiff_add_card_eq_card (mem_lows.1 h).1
      omega
    -- the comparison of the counts
    have h1 : (Cm (2 * m) S).card * (small (2 * m) m D x).card
        ≤ (Cm (2 * m) D).card * (small (2 * m) m S x).card := by
      have a := small_up (M := 2 * m) hED hup hx m
      have b := small_low (M := 2 * m) hES hlow hx m
      have hE : 0 < (Cm (2 * m) E).card := Finset.card_pos.2 ⟨fun _ => 0, mem_Cm.2 (by simp)⟩
      refine Nat.le_of_mul_le_mul_left ?_ hE
      calc _ = (Cm (2 * m) S).card * ((Cm (2 * m) E).card * (small (2 * m) m D x).card) := by ring
        _ ≤ (Cm (2 * m) S).card * ((Cm (2 * m) D).card * (small (2 * m) m E x).card) :=
          Nat.mul_le_mul_left _ a
        _ = (Cm (2 * m) D).card * ((Cm (2 * m) S).card * (small (2 * m) m E x).card) := by ring
        _ ≤ (Cm (2 * m) D).card * ((Cm (2 * m) E).card * (small (2 * m) m S x).card) :=
          Nat.mul_le_mul_left _ b
        _ = _ := by ring
    have h1' : ((Cm (2 * m) S).card : ℝ) * (small (2 * m) m D x).card
        ≤ (Cm (2 * m) D).card * (small (2 * m) m S x).card := by exact_mod_cast h1
    have h2 : half D x * (m : ℝ) ^ n ≤ (small (2 * m) m D x).card := by
      refine le_trans ?_ (Nat.cast_le.2 (le_small D x))
      rw [half, Finset.sum_mul]; push_cast
      refine Finset.sum_le_sum fun A hA => ?_
      have hc := hcard (Finset.mem_filter.1 hA).1
      calc vo A * vo (D \ A) * (m : ℝ) ^ n
          = vo A * (m : ℝ) ^ A.card * (vo (D \ A) * (m : ℝ) ^ (D \ A).card) := by
            rw [show n = A.card + (D \ A).card from hc.symm, pow_add]; ring
        _ ≤ _ := mul_le_mul (vo_le A) (vo_le _) (mul_nonneg (vo_pos _).le (by positivity))
            (Nat.cast_nonneg _)
    have h3 : ((small (2 * m) m S x).card : ℝ) ≤ half S x * ((m : ℝ) + s) ^ s := by
      refine (Nat.cast_le.2 (small_le (hES hx))).trans ?_
      rw [half, Finset.sum_mul]; push_cast
      refine Finset.sum_le_sum fun A hA => ?_
      have hc := hcard (Finset.mem_filter.1 hA).1
      have up1 : ∀ T : Finset α, T.card ≤ s → ((Cm m T).card : ℝ) ≤ vo T * ((m : ℝ) + s) ^ T.card :=
        fun T hT => (le_vo T).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by gcongr) _) (vo_pos T).le)
      calc ((Cm m A).card : ℝ) * (Cm m (S \ A)).card
          ≤ vo A * ((m : ℝ) + s) ^ A.card * (vo (S \ A) * ((m : ℝ) + s) ^ (S \ A).card) :=
            mul_le_mul (up1 A (by omega)) (up1 _ (by omega)) (Nat.cast_nonneg _)
              (mul_nonneg (vo_pos _).le (by positivity))
        _ = _ := by rw [show s = A.card + (S \ A).card from hc.symm, pow_add]; ring
    have h4 : vo S * (2 * (m : ℝ)) ^ s ≤ (Cm (2 * m) S).card := by
      have := vo_le (M := 2 * m) S; push_cast at this; exact this
    have h5 : ((Cm (2 * m) D).card : ℝ) ≤ vo D * (2 * (m : ℝ) + n) ^ n := by
      have := le_vo (M := 2 * m) D; push_cast at this; exact this
    have hh : 0 ≤ half D x := Finset.sum_nonneg fun A _ => mul_nonneg (vo_pos _).le (vo_pos _).le
    have h6 : vo S * (2 * (m : ℝ)) ^ s * (half D x * (m : ℝ) ^ n)
        ≤ vo D * (2 * (m : ℝ) + n) ^ n * (half S x * ((m : ℝ) + s) ^ s) :=
      (mul_le_mul h4 h2 (mul_nonneg hh (by positivity)) (Nat.cast_nonneg _)).trans
        (h1'.trans (mul_le_mul h5 h3 (Nat.cast_nonneg _)
          (mul_nonneg (vo_pos _).le (by positivity))))
    have e1 : 2 * (m : ℝ) + n = m * (2 + (n : ℝ) / m) := by field_simp
    have e2 : (m : ℝ) + s = m * (1 + (s : ℝ) / m) := by field_simp
    rw [e1, e2, mul_pow, mul_pow, mul_pow] at h6
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (m : ℝ) ^ n * (m : ℝ) ^ s by positivity)
    nlinarith [h6]
  rw [div_le_div_iff₀ (mul_pos (by positivity) (vo_pos _)) (mul_pos (by positivity) (vo_pos _))]
  linarith

end UniverseBirth
