/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.CompareLabels
public import UniverseBirth.NoFirstEvent.CountingByPlace

/-!
# The first elements of a uniform linear extension

The set `A` of the `k` first elements of a uniform linear extension of `D` is a down-set, and given
`A` the order of `A` is uniform. This gives the law of the size of `{f ≤ 1/2}` and the
decomposition of the first birth of `D`.
-/

@[expose] public section

open Finset

namespace UniverseBirth

open Classical UniverseBirth.LinearExtension

section count
variable {P : Type*} [PartialOrder P]

/-- Linear extensions of `D` by their first `k` elements. -/
lemma count_split {k l : ℕ} {D : Finset P} (hD : #D = k + l) (G : Set (Fin k → P)) :
    (LinExt (k + l) D ∩ {w | (fun i => w (Fin.castAdd l i)) ∈ G}).ncard
      = ∑ A ∈ D.powerset with RelLower A D ∧ #A = k,
          (LinExt k A ∩ G).ncard * (LinExt l (D \ A)).ncard := by
  set I := D.powerset.filter fun A => RelLower A D ∧ #A = k
  have hfA : ∀ A : Finset P, (LinExt k A ∩ G).Finite := fun A =>
    (LinExt_finite _ _).subset Set.inter_subset_left
  have hf : (LinExt (k + l) D ∩ {w | (fun i => w (Fin.castAdd l i)) ∈ G}).Finite :=
    (LinExt_finite _ _).subset Set.inter_subset_left
  have hu : ∀ A : Finset P, ∀ u ∈ (hfA A).toFinset, univ.image u = A := by
    intro A u hu
    have h := ((hfA A).mem_toFinset.1 hu).1.2.1
    apply coe_injective
    rw [coe_image, coe_univ, Set.image_univ, h]
  have hc := card_eq_sum_card_fiberwise (s := hf.toFinset)
    (f := fun w => fun i : Fin k => w (Fin.castAdd l i))
    (t := I.biUnion fun A => (hfA A).toFinset) ?_
  · rw [Set.ncard_eq_toFinset_card _ hf, hc, sum_biUnion]
    · refine sum_congr rfl fun A hA => ?_
      obtain ⟨hAD, hAk⟩ := (mem_filter.1 hA).2
      rw [Set.ncard_eq_toFinset_card _ (hfA A), ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun u hu' => ?_
      have hu' := (hfA A).mem_toFinset.1 hu'
      have h := ncard_prefix (l := l) hAD hu'.1 Set.univ
      simp only [Set.mem_univ, and_true, Set.inter_univ] at h
      rw [← h]
      refine (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard ?_)
      ext w
      simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq,
        funext_iff]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        refine ⟨⟨a, ?_⟩, b⟩
        rw [show (fun i => w (Fin.castAdd l i)) = u from funext b]; exact hu'.2
    · intro A _ A' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u h1 h2
      exact hne ((hu A u h1).symm.trans (hu A' u h2))
  · intro w hw
    have hw := hf.mem_toFinset.1 (mem_coe.1 hw)
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
    have hinj : Function.Injective fun i : Fin k => w (Fin.castAdd l i) := fun a b h =>
      Fin.castAdd_injective k l (h1 h)
    have hm : ∀ i, w i ∈ D := fun i => by
      have : w i ∈ (D : Set P) := h2 ▸ Set.mem_range_self i
      exact this
    refine mem_coe.2 (mem_biUnion.2 ⟨univ.image fun i : Fin k => w (Fin.castAdd l i),
      mem_filter.2 ⟨mem_powerset.2 ?_, ⟨?_, ?_⟩, ?_⟩, (hfA _).mem_toFinset.2 ⟨⟨hinj, ?_, ?_⟩, h4⟩⟩)
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact hm _
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact hm _
    · intro x hx y hy hyx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      have : y ∈ Set.range w := by rw [h2]; exact hy
      obtain ⟨j, rfl⟩ := this
      rcases hyx.lt_or_eq with h | h
      · have := Fin.lt_def.1 (h3 _ _ h)
        have hj : (j : ℕ) < k := this.trans i.2
        exact mem_image.2 ⟨⟨j, hj⟩, mem_univ _, rfl⟩
      · exact mem_image.2 ⟨i, mem_univ _, h.symm⟩
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    · rw [coe_image, coe_univ, Set.image_univ]
    · intro a b hab
      exact h3 _ _ hab

lemma massIn_nonneg' (D : Finset P) (B : Set P) : 0 ≤ massIn D B :=
  sum_nonneg fun x _ => firstProb_nonneg D x

lemma massIn_le_one' (D : Finset P) (B : Set P) : massIn D B ≤ 1 := by
  rcases D.eq_empty_or_nonempty with rfl | h
  · simp [massIn]
  · rw [← sum_firstProb h]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => firstProb_nonneg D x

end count

variable {α : Type*} [Fintype α] [PartialOrder α]

lemma ncard_LinExt_vo (D : Finset α) {m : ℕ} (hm : #D = m) :
    ((LinExt m D).ncard : ℝ) = m.factorial * vo D := by
  rw [← card_LX D hm]
  have : LinExt m D = (LX m D : Set (Fin m → α)) := by
    ext w
    rw [mem_coe, mem_LX, ← coe_inj (s₁ := univ.image w), coe_image, coe_univ, Set.image_univ]
    rfl
  rw [this, Set.ncard_coe_finset]

lemma lows_card (D : Finset α) (k : ℕ) :
    (D.powerset.filter fun A => RelLower A D ∧ #A = k) = (lows D).filter fun A => #A = k := by
  ext A
  rw [mem_filter, mem_filter, mem_powerset, mem_lows]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

lemma choose_real {k l : ℕ} : ((k + l).factorial : ℝ)
    = (k + l).choose k * (k.factorial * l.factorial) := by
  have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
  rw [Nat.add_sub_cancel_left] at this
  rw [← this]; push_cast; ring

/-- The law of the size of `{f ≤ 1/2}` is binomial. -/
lemma sum_lows_card {D : Finset α} {k : ℕ} (hk : k ≤ #D) :
    ∑ A ∈ lows D with #A = k, vo A * vo (D \ A) = (#D).choose k * vo D := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
  have h := count_split hl Set.univ
  simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ] at h
  rw [lows_card] at h
  have h' : ((LinExt (k + l) D).ncard : ℝ) = ∑ A ∈ lows D with #A = k,
      ((LinExt k A).ncard : ℝ) * (LinExt l (D \ A)).ncard := by exact_mod_cast h
  rw [ncard_LinExt_vo D hl, choose_real] at h'
  have h2 : ∑ A ∈ lows D with #A = k, ((LinExt k A).ncard : ℝ) * (LinExt l (D \ A)).ncard
      = ((k.factorial : ℝ) * l.factorial) * ∑ A ∈ lows D with #A = k, vo A * vo (D \ A) := by
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAk⟩ := mem_filter.1 hA
    have := card_sdiff_add_card_eq_card (mem_lows.1 hA).1
    rw [ncard_LinExt_vo A hAk, ncard_LinExt_vo (D \ A) (m := l) (by omega)]; ring
  rw [h2] at h'
  rw [hl]
  refine mul_left_cancel₀ (show ((k.factorial : ℝ) * l.factorial) ≠ 0 by positivity) ?_
  linarith

/-- The first birth of `D` is that of its `k` first elements. -/
lemma sum_lows_massIn {D : Finset α} {k : ℕ} (hk0 : 0 < k) (hk : k ≤ #D) (B : Set α) :
    ∑ A ∈ lows D with #A = k, vo A * vo (D \ A) * massIn A B
      = (#D).choose k * vo D * massIn D B := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
  have hmass : ∀ (T : Finset α) (m : ℕ) (hm : #T = m) (h0 : 0 < m),
      ((LinExt m T ∩ {w | w ⟨0, h0⟩ ∈ B}).ncard : ℝ) = m.factorial * vo T * massIn T B := by
    rintro T m rfl h0
    rw [massIn_eq h0, ncard_LinExt_vo T rfl]
    have := vo_pos T
    field_simp
  have h := count_split hl {u | u ⟨0, hk0⟩ ∈ B}
  rw [lows_card] at h
  have h' : ((LinExt (k + l) D ∩ {w | w ⟨0, by omega⟩ ∈ B}).ncard : ℝ)
      = ∑ A ∈ lows D with #A = k, ((LinExt k A ∩ {u | u ⟨0, hk0⟩ ∈ B}).ncard : ℝ)
        * (LinExt l (D \ A)).ncard := by exact_mod_cast h
  rw [hmass D _ hl, choose_real] at h'
  have h2 : ∑ A ∈ lows D with #A = k, ((LinExt k A ∩ {u | u ⟨0, hk0⟩ ∈ B}).ncard : ℝ)
        * (LinExt l (D \ A)).ncard
      = ((k.factorial : ℝ) * l.factorial) * ∑ A ∈ lows D with #A = k,
          vo A * vo (D \ A) * massIn A B := by
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAk⟩ := mem_filter.1 hA
    have := card_sdiff_add_card_eq_card (mem_lows.1 hA).1
    rw [hmass A k hAk, ncard_LinExt_vo (D \ A) (m := l) (by omega)]; ring
  rw [h2] at h'
  rw [hl]
  refine mul_left_cancel₀ (show ((k.factorial : ℝ) * l.factorial) ≠ 0 by positivity) ?_
  linarith

/-- Variance of the binomial law `(n, 1/2)`. -/
lemma sum_choose_sq (n : ℕ) :
    ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℝ) * ((k : ℝ) - n / 2) ^ 2 = (2 : ℝ) ^ n * ((n : ℝ) / 4) := by
  have h := congrArg (Polynomial.eval (1 / 2 : ℝ)) (bernsteinPolynomial.variance ℝ n)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_X,
    Polynomial.eval_one, nsmul_eq_mul] at h
  have e : ∀ k ∈ range (n + 1), ((n : ℝ) * (1 / 2) - k) ^ 2 *
      ((n.choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (n - k))
      = (1 / 2) ^ n * ((n.choose k : ℝ) * ((k : ℝ) - n / 2) ^ 2) := by
    intro k hk
    have : k + (n - k) = n := by have := mem_range.1 hk; omega
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    calc _ = ((1 / 2 : ℝ) ^ k * (1 / 2) ^ (n - k)) * ((n.choose k : ℝ) * ((k : ℝ) - n / 2) ^ 2) := by
          ring
      _ = _ := by rw [← pow_add, this]
  rw [sum_congr rfl e, ← mul_sum] at h
  have h2 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc _ = (2 : ℝ) ^ n * ((1 / 2) ^ n * ∑ k ∈ range (n + 1),
        ((n.choose k : ℕ) : ℝ) * ((k : ℝ) - n / 2) ^ 2) := by rw [← mul_assoc, h2, one_mul]
    _ = _ := by rw [h]; ring

/-- Sums over the down-sets, by size. -/
lemma sum_lows_fiber (D : Finset α) (φ : Finset α → ℝ) :
    ∑ A ∈ lows D, φ A = ∑ k ∈ range (#D + 1), ∑ A ∈ lows D with #A = k, φ A :=
  (sum_fiberwise_of_maps_to (fun A hA => mem_range.2
    (Nat.lt_succ_of_le (card_le_card (mem_lows.1 hA).1))) φ).symm

end UniverseBirth
