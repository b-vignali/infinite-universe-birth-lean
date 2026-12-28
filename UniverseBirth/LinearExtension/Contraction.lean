/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.LinearExtension.Words

/-!
# Contraction (Lemma 2.1) and comparison of initial segments (inequality (2.2))

`P` is any partially ordered set and `A ⊆ B` are finite down-sets.
-/

@[expose] public section

open Finset

namespace UniverseBirth

open Classical

variable {P : Type*} [PartialOrder P]

/-- The orders `(w 0, …, w (k-1))` of the elements of `D` compatible with that of `P`.
For `k = #D` these are the linear extensions of `D`; for `k ≠ #D` there is none. -/
def LinExt (k : ℕ) (D : Finset P) : Set (Fin k → P) :=
  {w | Function.Injective w ∧ Set.range w = (D : Set P) ∧ ∀ a b, w a < w b → a < b}

/-- `p_D(x)`: the probability that `x` is the first element of a uniform random linear extension
of `D`. -/
noncomputable def firstProb (D : Finset P) (x : P) : ℝ :=
  ((LinExt #D D ∩ {w | ∃ h : 0 < #D, w ⟨0, h⟩ = x}).ncard : ℝ) / (LinExt #D D).ncard

/-- `r_D(x) = |D| p_D(x)`. -/
noncomputable def r (D : Finset P) (x : P) : ℝ := #D * firstProb D x

/-- The probability that `u` is the beginning of a uniform random linear extension of `D`. -/
noncomputable def wordProb (D : Finset P) {k : ℕ} (u : Fin k → P) : ℝ :=
  ((LinExt #D D ∩ {w | ∀ i : Fin k, ∃ h : (i : ℕ) < #D, w ⟨i, h⟩ = u i}).ncard : ℝ)
    / (LinExt #D D).ncard

/-! ### Transfer to a finite ambient order -/

section transfer
variable {B D : Finset P}

/-- `D` seen inside the finite order `B`. -/
noncomputable def sub (B D : Finset P) : Finset B := D.subtype (· ∈ B)

omit [PartialOrder P] in
lemma mem_sub {x : B} : x ∈ sub B D ↔ (x : P) ∈ D := by simp [sub]

omit [PartialOrder P] in
lemma card_sub (h : D ⊆ B) : #(sub B D) = #D := by
  rw [sub, card_subtype, filter_true_of_mem fun x hx => h hx]

lemma image_LX (h : D ⊆ B) (m : ℕ) :
    (fun w : Fin m → B => fun i => (w i : P)) '' (LinearExtension.LX m (sub B D) : Set (Fin m → B))
      = LinExt m D := by
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2, h3⟩ := LinearExtension.mem_LX.1 (mem_coe.1 hw)
    refine ⟨Subtype.val_injective.comp h1, ?_, fun a b hab => h3 a b hab⟩
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact mem_sub.1 (h2 ▸ mem_image_of_mem _ (mem_univ i))
    · intro hx
      have : (⟨x, h hx⟩ : B) ∈ univ.image w := by rw [h2]; exact mem_sub.2 hx
      obtain ⟨i, -, hi⟩ := mem_image.1 this
      exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨h1, h2, h3⟩
    have hm : ∀ i, w i ∈ D := fun i => by
      have : w i ∈ (D : Set P) := h2 ▸ Set.mem_range_self i
      exact this
    refine ⟨fun i => ⟨w i, h (hm i)⟩, mem_coe.2 (LinearExtension.mem_LX.2 ⟨fun a b hab =>
      h1 (congrArg Subtype.val hab), ?_, fun a b hab => h3 a b hab⟩), rfl⟩
    ext x
    rw [mem_image, mem_sub]
    constructor
    · rintro ⟨i, -, rfl⟩; exact hm i
    · intro hx
      have : (x : P) ∈ Set.range w := by rw [h2]; exact hx
      obtain ⟨i, hi⟩ := this
      exact ⟨i, mem_univ _, Subtype.ext hi⟩

omit [PartialOrder P] in
lemma val_comp_inj (m : ℕ) :
    Function.Injective (fun w : Fin m → B => fun i => (w i : P)) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

lemma ncard_LinExt (h : D ⊆ B) (m : ℕ) : (LinExt m D).ncard = #(LinearExtension.LX m (sub B D)) := by
  rw [← image_LX h, Set.ncard_image_of_injective _ (val_comp_inj m), Set.ncard_coe_finset]

lemma ncard_pre (h : D ⊆ B) (k l : ℕ) (u : Fin k → B) :
    (LinExt (k + l) D ∩ {w | ∀ i, w (Fin.castAdd l i) = u i}).ncard
      = #(LinearExtension.pre k l (sub B D) u) := by
  have : LinExt (k + l) D ∩ {w | ∀ i, w (Fin.castAdd l i) = u i}
      = (fun w : Fin (k + l) → B => fun i => (w i : P)) '' (LinearExtension.pre k l (sub B D) u : Set _) := by
    rw [← image_LX h]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_image, mem_coe, Set.mem_ofPred_eq, LinearExtension.pre, mem_filter]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h2⟩
      exact ⟨w, ⟨hw, funext fun i => Subtype.ext (h2 i)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h2⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun i => congrArg Subtype.val (congrFun h2 i)⟩
  rw [this, Set.ncard_image_of_injective _ (val_comp_inj _), Set.ncard_coe_finset]

end transfer

lemma LinExt_finite (m : ℕ) (D : Finset P) : (LinExt m D).Finite := by
  rw [← image_LX (Subset.refl D)]
  exact (finite_toSet _).image _

lemma ncard_LinExt_pos (D : Finset P) : 0 < (LinExt #D D).ncard := by
  rw [ncard_LinExt (Subset.refl D)]
  exact_mod_cast LinearExtension.card_LX_pos (card_sub (Subset.refl D))

lemma wordProb_eq {D : Finset P} {k l : ℕ} (hD : #D = k + l) (u : Fin k → P) :
    wordProb D u = ((LinExt (k + l) D ∩ {w | ∀ i, w (Fin.castAdd l i) = u i}).ncard : ℝ)
      / (LinExt (k + l) D).ncard := by
  unfold wordProb
  rw [hD]
  congr 4
  ext w
  exact forall_congr' fun i => ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩

lemma firstProb_eq_wordProb (D : Finset P) (x : P) :
    firstProb D x = wordProb D (fun _ : Fin 1 => x) := by
  unfold firstProb wordProb
  congr 4
  ext w
  constructor
  · rintro ⟨h, hw⟩ i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨h, hw⟩
  · intro h; exact h 0

lemma rho_eq (k l l' : ℕ) :
    LinearExtension.rho k l l' = ∏ i ∈ range k, (((k + l' : ℕ) : ℝ) - i) / (((k + l : ℕ) : ℝ) - i) := by
  have key : ∀ n : ℕ, ((k + n).factorial : ℝ) / n.factorial
      = ∏ i ∈ range k, (((k + n : ℕ) : ℝ) - i) := by
    intro n
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_right k n)
    rw [Nat.add_sub_cancel_left] at h
    rw [div_eq_iff (by positivity), ← h, Nat.descFactorial_eq_prod_range]
    push_cast
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [prod_div_distrib, ← key, ← key, LinearExtension.rho]
  field_simp

/-- **Inequality (2.2).** If `A ⊆ B` are finite down-sets and `k ≤ |A|`, a word `u` of length `k`
in `A` begins a uniform linear extension of `B` with probability at least
`∏_{i<k} (|A| - i)/(|B| - i)` times the same probability for `A`. -/
theorem word_contraction {A B : Finset P} (hAB : A ⊆ B) (hA : IsLowerSet (A : Set P))
    {k : ℕ} (hk : k ≤ #A) (u : Fin k → P) (hu : ∀ i, u i ∈ A) :
    (∏ i ∈ range k, ((#A : ℝ) - i) / ((#B : ℝ) - i)) * wordProb A u ≤ wordProb B u := by
  obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (hk.trans (card_le_card hAB))
  have h := LinearExtension.contr_pt (α := B) (k := k) (l := l) (l' := l') (D := sub B B) (I := sub B A)
    ((card_sub (Subset.refl B)).trans hl) ((card_sub hAB).trans hl')
    (fun x hx => mem_sub.2 x.2)
    (fun x hx y _ hyx => mem_sub.2 (hA (show (y : P) ≤ x from hyx) (mem_sub.1 hx)))
    (fun i => ⟨u i, hAB (hu i)⟩)
  rw [← ncard_pre (Subset.refl B), ← ncard_pre hAB, ← ncard_LinExt (Subset.refl B),
    ← ncard_LinExt hAB, rho_eq] at h
  rw [wordProb_eq hl', wordProb_eq hl, hl', hl]
  exact h

lemma firstProb_nonneg (D : Finset P) (x : P) : 0 ≤ firstProb D x := by
  unfold firstProb; positivity

lemma r_nonneg (D : Finset P) (x : P) : 0 ≤ r D x :=
  mul_nonneg (Nat.cast_nonneg _) (firstProb_nonneg D x)

/-- The laws `p_D` have total mass one. -/
lemma sum_firstProb {D : Finset P} (hD : D.Nonempty) : ∑ x ∈ D, firstProb D x = 1 := by
  have hpos := card_pos.2 hD
  unfold firstProb
  rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast (ncard_LinExt_pos D).ne')]
  have hf := LinExt_finite #D D
  have hc := card_eq_sum_card_fiberwise (s := hf.toFinset) (f := fun w => w ⟨0, hpos⟩) (t := D) ?_
  · rw [Set.ncard_eq_toFinset_card _ hf, hc]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    refine congrArg Nat.cast ((congrArg Set.ncard ?_).trans (Set.ncard_coe_finset _))
    ext w
    simp [hpos]
  · intro w hw
    have hw' := (hf.mem_toFinset.1 hw).2.1
    have : w ⟨0, hpos⟩ ∈ (D : Set P) := hw' ▸ Set.mem_range_self _
    exact this

lemma sum_r (D : Finset P) : ∑ x ∈ D, r D x = #D := by
  rcases D.eq_empty_or_nonempty with rfl | h
  · simp
  · simp only [r]; rw [← mul_sum, sum_firstProb h, mul_one]

/-- **Lemma 2.1 (Contraction).** If `A ⊆ B` are finite nonempty down-sets of `P`, then
`r_A(x) ≤ r_B(x)` for every `x ∈ A`, and consequently `p_B(A) ≥ |A|/|B|`. -/
theorem contraction {A B : Finset P} (hAB : A ⊆ B) (hne : A.Nonempty)
    (hA : IsLowerSet (A : Set P)) (_hB : IsLowerSet (B : Set P)) :
    (∀ x ∈ A, r A x ≤ r B x) ∧ (#A : ℝ) / #B ≤ ∑ x ∈ A, firstProb B x := by
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast card_pos.2 (hne.mono hAB)
  have h1 : ∀ x ∈ A, r A x ≤ r B x := by
    intro x hx
    have h := word_contraction hAB hA (card_pos.2 hne) (fun _ : Fin 1 => x) fun _ => hx
    rw [← firstProb_eq_wordProb, ← firstProb_eq_wordProb] at h
    simp only [prod_range_one, Nat.cast_zero, sub_zero] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hB0] at h
    unfold r; linarith
  refine ⟨h1, ?_⟩
  rw [div_le_iff₀ hB0, ← sum_r A, sum_mul]
  exact sum_le_sum fun x hx => (h1 x hx).trans_eq (mul_comm _ _)

end UniverseBirth
