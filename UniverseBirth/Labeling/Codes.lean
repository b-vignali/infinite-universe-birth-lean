/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.OneCodeProbability

/-!
# The codes of the increasing labelings
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m : ℕ}

/-- Values on a finite set of events. -/
def Code (m : ℕ) (Gd : Finset (Mink d)) (𝒯 : Set (Mink d)) : Type :=
  {c : Gd → Fin m // Monotone c ∧ ∀ p : Gd, (p : Mink d) ∈ 𝒯 → (c p : ℕ) + 1 = m}

open Classical in
noncomputable instance (Gd : Finset (Mink d)) (𝒯 : Set (Mink d)) : Fintype (Code m Gd 𝒯) :=
  Fintype.ofInjective (fun c : Code m Gd 𝒯 => c.1) Subtype.val_injective

lemma card_code_le (Gd : Finset (Mink d)) (𝒯 : Set (Mink d)) :
    Fintype.card (Code m Gd 𝒯) ≤ m ^ Gd.card := by
  classical
  refine (Fintype.card_le_of_injective (fun c : Code m Gd 𝒯 => c.1) Subtype.val_injective).trans ?_
  simp

lemma measurable_sup {ι M : Type*} [MeasurableSpace M] (I : Finset ι) {f : ι → M → ℕ}
    (hf : ∀ i, Measurable (f i)) : Measurable fun z => I.sup fun i => f i z := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I _ ih =>
    simp only [Finset.sup_insert]
    exact (hf i).sup ih

open Classical in
/-- The bounds given by a code. -/
noncomputable def Code.bounds [NeZero m] {Gd : Finset (Mink d)} {𝒯 : Set (Mink d)} (c : Code m Gd 𝒯) :
    Bounds (Mink d) m where
  lo z := Finset.univ.sup fun p : Gd => if (p : Mink d) ≤ z then (c.1 p : ℕ) else 0
  hi z := m - Finset.univ.sup fun p : Gd => if z ≤ (p : Mink d) then m - 1 - (c.1 p : ℕ) else 0
  lo_mono z z' h := by
    refine Finset.sup_mono_fun fun p _ => ?_
    by_cases h1 : (p : Mink d) ≤ z
    · rw [ite_eq_left h1, ite_eq_left (h1.trans h)]
    · rw [ite_eq_right h1]; exact Nat.zero_le _
  hi_mono z z' h := by
    refine Nat.sub_le_sub_left (Finset.sup_mono_fun fun p _ => ?_) _
    by_cases h1 : z' ≤ (p : Mink d)
    · rw [ite_eq_left h1, ite_eq_left (h.trans h1)]
    · rw [ite_eq_right h1]; exact Nat.zero_le _
  lt z := by
    have hm := NeZero.pos m
    have h1 : ∀ p : Gd, (if (p : Mink d) ≤ z then (c.1 p : ℕ) else 0) +
        (Finset.univ.sup fun p : Gd => if z ≤ (p : Mink d) then m - 1 - (c.1 p : ℕ) else 0) ≤ m - 1 := by
      intro p
      rw [← Nat.le_sub_iff_add_le' (by split_ifs <;> have := (c.1 p).2 <;> omega)]
      refine Finset.sup_le fun q _ => ?_
      by_cases h2 : z ≤ (q : Mink d)
      · rw [ite_eq_left h2]
        by_cases h3 : (p : Mink d) ≤ z
        · rw [ite_eq_left h3]
          have h4 : (c.1 p : ℕ) ≤ c.1 q := c.2.1 (show p ≤ q from h3.trans h2)
          omega
        · rw [ite_eq_right h3]; omega
      · rw [ite_eq_right h2]; exact Nat.zero_le _
    have h0 : (Finset.univ.sup fun p : Gd => if z ≤ (p : Mink d) then m - 1 - (c.1 p : ℕ) else 0) ≤
        m - 1 := Finset.sup_le fun q _ => by split_ifs <;> omega
    have h2 : (Finset.univ.sup fun p : Gd => if (p : Mink d) ≤ z then (c.1 p : ℕ) else 0) ≤ m - 1 -
        (Finset.univ.sup fun p : Gd => if z ≤ (p : Mink d) then m - 1 - (c.1 p : ℕ) else 0) :=
      Finset.sup_le fun p _ => by have := h1 p; omega
    omega
  le z := Nat.sub_le _ _

namespace Code

variable [NeZero m] {Gd : Finset (Mink d)} {𝒯 : Set (Mink d)} (c : Code m Gd 𝒯)

lemma le_lo {p : Gd} {z : Mink d} (h : (p : Mink d) ≤ z) : (c.1 p : ℕ) ≤ c.bounds.lo z := by
  classical
  refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ p))
  exact (ite_eq_left h).symm

lemma hi_le {p : Gd} {z : Mink d} (h : z ≤ (p : Mink d)) : c.bounds.hi z ≤ c.1 p + 1 := by
  classical
  have h1 : m - 1 - (c.1 p : ℕ) ≤
      Finset.univ.sup fun p : Gd => if z ≤ (p : Mink d) then m - 1 - (c.1 p : ℕ) else 0 := by
    refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ p))
    exact (ite_eq_left h).symm
  have := (c.1 p).2
  change m - _ ≤ _
  omega

lemma lo_le {z : Mink d} {n : ℕ} (h : ∀ p : Gd, (p : Mink d) ≤ z → (c.1 p : ℕ) ≤ n) :
    c.bounds.lo z ≤ n := by
  classical
  refine Finset.sup_le fun p _ => ?_
  split_ifs with h1
  · exact h p h1
  · exact Nat.zero_le _

lemma le_hi {z : Mink d} {n : ℕ} (hn : n ≤ m) (h : ∀ p : Gd, z ≤ (p : Mink d) → n ≤ c.1 p + 1) :
    n ≤ c.bounds.hi z := by
  classical
  have h1 : (Finset.univ.sup fun p : Gd => if z ≤ (p : Mink d) then m - 1 - (c.1 p : ℕ) else 0) ≤
      m - n := by
    refine Finset.sup_le fun p _ => ?_
    split_ifs with h1
    · have := h p h1; omega
    · exact Nat.zero_le _
  change n ≤ m - _
  omega

lemma measurable_lo : Measurable c.bounds.lo := by
  classical
  have h : ∀ p : Mink d, MeasurableSet {z : Mink d | p ≤ z} := fun p =>
    (show Measurable fun z : Mink d => (p, z) from measurable_const.prodMk measurable_id)
      measurableSet_le'
  exact measurable_sup _ fun p => Measurable.ite (h p) measurable_const measurable_const

lemma measurable_hi : Measurable c.bounds.hi := by
  classical
  have h : ∀ p : Mink d, MeasurableSet {z : Mink d | z ≤ p} := fun p =>
    (show Measurable fun z : Mink d => (z, p) from measurable_id.prodMk measurable_const)
      measurableSet_le'
  exact (measurable_of_countable (fun n : ℕ => m - n)).comp
    (measurable_sup Finset.univ fun p : Gd => Measurable.ite (h p) measurable_const measurable_const)

/-- A code is fine where the finite set is fine. -/
lemma fine {k : ℝ} {z : Mink d} (h : ∃ p ∈ Gd, z ≤ p ∧ p ≤ z + time k) (h𝒯 : IsUpperSet 𝒯) :
    c.bounds.hi z ≤ c.bounds.lo (z + time k) + 1 ∧
      (z ∈ 𝒯 → m ≤ c.bounds.lo (z + time k) + 1) := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have h3 := c.le_lo (p := ⟨p, hp⟩) h2
  have h4 := c.hi_le (p := ⟨p, hp⟩) h1
  refine ⟨by omega, fun hz => ?_⟩
  have := c.2.2 ⟨p, hp⟩ (h𝒯 h1 hz)
  omega

end Code

/-- **Every increasing labeling has a code.** -/
theorem exists_code [NeZero m] (Gd : Finset (Mink d)) {𝒯 : Set (Mink d)} (h𝒯 : IsUpperSet 𝒯)
    {S : Set (Mink d)} (hS : S.Finite) (hd : ∀ x ∈ S, x ∉ 𝒯) {f : S → ℝ} (hf : f ∈ labelings S 0 1) :
    ∃ c : Code m Gd 𝒯, f ∈ between S (fun x => (c.bounds.lo x : ℝ) / m) (fun x => (c.bounds.hi x : ℝ) / m) := by
  classical
  have := hS.fintype
  have hm := NeZero.pos m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let q : S → ℕ := fun x => min ⌊m * f x⌋₊ (m - 1)
  have hq : ∀ x y, f x ≤ f y → q x ≤ q y := fun x y h =>
    min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left h hm0.le))
  let c₀ : Mink d → ℕ := fun p => if p ∈ 𝒯 then m - 1 else
    Finset.univ.sup fun x : S => if (x : Mink d) ≤ p then q x else 0
  have hc₀ : ∀ p, c₀ p ≤ m - 1 := fun p => by
    change ite _ _ _ ≤ _
    split_ifs
    · exact le_rfl
    · refine Finset.sup_le fun x _ => ?_
      split_ifs
      · exact min_le_right _ _
      · exact Nat.zero_le _
  have hmono : Monotone c₀ := fun p p' h => by
    by_cases h1 : p' ∈ 𝒯
    · exact (hc₀ p).trans (le_of_eq (ite_eq_left h1).symm)
    · have h2 : p ∉ 𝒯 := fun h2 => h1 (h𝒯 h h2)
      change ite _ _ _ ≤ ite _ _ _
      rw [ite_eq_right h1, ite_eq_right h2]
      refine Finset.sup_mono_fun fun x _ => ?_
      by_cases h3 : (x : Mink d) ≤ p
      · rw [ite_eq_left h3, ite_eq_left (h3.trans h)]
      · rw [ite_eq_right h3]; exact Nat.zero_le _
  let c : Code m Gd 𝒯 := ⟨fun p => ⟨c₀ p, by have := hc₀ p; omega⟩, fun p p' h => hmono h, fun p hp => by
    have : c₀ p = m - 1 := ite_eq_left hp
    change c₀ p + 1 = m; omega⟩
  refine ⟨c, fun x => ⟨?_, ?_⟩, hf.2⟩
  · have h1 : c.bounds.lo x ≤ q x := c.lo_le fun p hp => by
      have h2 : (p : Mink d) ∉ 𝒯 := fun h => hd x x.2 (h𝒯 hp h)
      change c₀ p ≤ _
      rw [show c₀ p = _ from ite_eq_right h2]
      refine Finset.sup_le fun y _ => ?_
      split_ifs with h3
      · exact hq _ _ (hf.2 y x (h3.trans hp))
      · exact Nat.zero_le _
    have h2 : (q x : ℝ) ≤ m * f x := by
      refine le_trans ?_ (Nat.floor_le (mul_nonneg hm0.le (hf.1 x).1))
      exact_mod_cast min_le_left _ _
    rw [div_le_iff₀ hm0]
    have : (c.bounds.lo x : ℝ) ≤ q x := by exact_mod_cast h1
    linarith
  · have h1 : q x + 1 ≤ c.bounds.hi x := c.le_hi (by
      have : q x ≤ m - 1 := min_le_right _ _
      omega) fun p hp => by
      refine Nat.succ_le_succ ?_
      change _ ≤ c₀ p
      by_cases h2 : (p : Mink d) ∈ 𝒯
      · rw [show c₀ p = _ from ite_eq_left h2]; exact min_le_right _ _
      · rw [show c₀ p = _ from ite_eq_right h2]
        refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ x))
        exact (ite_eq_left hp).symm
    have h2 : m * f x ≤ (q x : ℝ) + 1 := by
      rcases le_total ⌊m * f x⌋₊ (m - 1) with h | h
      · rw [show q x = _ from min_eq_left h]; exact (Nat.lt_floor_add_one _).le
      · rw [show q x = _ from min_eq_right h]
        have h3 : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast (by omega : m - 1 + 1 = m)
        rw [h3]; nlinarith [(hf.1 x).2]
    rw [le_div_iff₀ hm0]
    have : (q x : ℝ) + 1 ≤ c.bounds.hi x := by exact_mod_cast h1
    linarith

end UniverseBirth
