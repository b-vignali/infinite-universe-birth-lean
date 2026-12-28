/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.Gaussian

/-!
# Relative derivatives of the sums of Gaussian functions

The terms with `‖x‖² / T_m ≤ 64 Θ`, `Θ = 1 + log (1 + t / t₀)`, have the right derivatives. The other
terms are small: they are compared with one wider term if `4 ^ m t₀ ≤ t`, and with the term
`m + 2` if not.
-/

@[expose] public section

open Finset

namespace UniverseBirth.Mix

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The term `m` of `mix`. -/
noncomputable def term (t₀ t : ℝ) (x : 𝔼) (m : ℕ) : ℝ := (1 / 4) ^ m * gauss (t + 4 ^ m * t₀) x

lemma term_nonneg {t₀ t : ℝ} (h0 : 0 < t₀) (ht : 0 < t + t₀) (x : 𝔼) (m : ℕ) : 0 ≤ term t₀ t x m :=
  mul_nonneg (by positivity) (gauss_pos (width_pos h0 ht m) x).le

/-- Comparison of two terms. -/
lemma term_le {t₀ t : ℝ} (h0 : 0 < t₀) (ht : 0 ≤ t) (x : 𝔼) {m n : ℕ}
    (h4 : 4 * (t + 4 ^ m * t₀) ≤ t + 4 ^ n * t₀) (h36 : t + 4 ^ n * t₀ ≤ 36 * (t + 4 ^ m * t₀)) :
    (1 + ‖x‖ ^ 2 / (t + 4 ^ m * t₀)) ^ 2 * term t₀ t x m
      ≤ 1024 * 36 ^ ((d : ℝ) / 2) * (4 ^ n / 4 ^ m) *
        Real.exp (-(‖x‖ ^ 2 / (t + 4 ^ m * t₀) / 8)) * term t₀ t x n := by
  have h := mul_le_mul_of_nonneg_left (gauss_le (width_pos h0 (by linarith) m) h4 h36 x)
    (show (0 : ℝ) ≤ (1 / 4) ^ m by positivity)
  unfold term
  refine (le_of_eq (by ring)).trans (h.trans (le_of_eq ?_))
  have : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [div_eq_mul_inv ((4 : ℝ) ^ n), ← inv_pow, ← one_div (4 : ℝ)]
  linear_combination (-(1024 * 36 ^ ((d : ℝ) / 2) * (1 / 4) ^ m *
    Real.exp (-(‖x‖ ^ 2 / (t + 4 ^ m * t₀) / 8)) * gauss (t + 4 ^ n * t₀) x)) * this

/-- The far terms with `4 ^ m t₀ ≤ t`. -/
lemma sum_far_small {t₀ t : ℝ} (h0 : 0 < t₀) (ht : 0 ≤ t) (N : ℕ) (x : 𝔼)
    (hx : ‖x‖ ^ 2 ≤ 4 ^ N * t₀) :
    ∑ m ∈ (range N).filter (fun m => 64 * (1 + Real.log (1 + t / t₀)) < ‖x‖ ^ 2 / (t + 4 ^ m * t₀) ∧
        4 ^ m * t₀ ≤ t), (1 + ‖x‖ ^ 2 / (t + 4 ^ m * t₀)) ^ 2 * term t₀ t x m
      ≤ 1024 * 36 ^ ((d : ℝ) / 2) * 32 * mix t₀ N t x := by
  set F := (range N).filter (fun m => 64 * (1 + Real.log (1 + t / t₀)) < ‖x‖ ^ 2 / (t + 4 ^ m * t₀) ∧
    4 ^ m * t₀ ≤ t)
  set u := 1 + t / t₀
  have hu : 1 ≤ u := by simp only [u]; have : 0 ≤ t / t₀ := by positivity
                        linarith
  have hmix := mix_nonneg h0 (by linarith : 0 < t + t₀) N x
  rcases F.eq_empty_or_nonempty with he | ⟨m₀, hm₀⟩
  · rw [he, sum_empty]; positivity
  have facts : ∀ m ∈ F, m < N ∧ 64 * (1 + Real.log u) < ‖x‖ ^ 2 / (t + 4 ^ m * t₀) ∧ 4 ^ m * t₀ ≤ t :=
    fun m hm => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hm
      exact ⟨mem_range.1 h1, h2, h3⟩
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  -- one wider term
  obtain ⟨M, hMN, hM8, hM32⟩ : ∃ M < N, 8 * t ≤ 4 ^ M * t₀ ∧ 4 ^ M * t₀ ≤ 32 * t := by
    obtain ⟨h1, h2, h3⟩ := facts m₀ hm₀
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hT := width_pos h0 (by linarith : 0 < t + t₀) m₀
    have hp : (1 : ℝ) ≤ 4 ^ m₀ := one_le_pow₀ (by norm_num)
    have ht0 : t₀ ≤ t := by nlinarith
    have hk8 : 8 * t ≤ 4 ^ k * t₀ := by
      rw [lt_div_iff₀ hT] at h2
      have e : (4 : ℝ) ^ k.succ = 4 ^ k * 4 := pow_succ _ _
      rw [e] at hx
      have : 0 < 4 ^ m₀ * t₀ := by positivity
      nlinarith
    have hex : ∃ M, 8 * t ≤ 4 ^ M * t₀ := ⟨k, hk8⟩
    have hk : Nat.find hex ≤ k := Nat.find_min' hex hk8
    refine ⟨Nat.find hex, by omega, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
    · rw [hz, pow_zero]; linarith
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
      have := Nat.find_min hex (show j < Nat.find hex by omega)
      rw [hj, pow_succ]
      push Not at this
      linarith
  have hterm : ∀ m ∈ F, (1 + ‖x‖ ^ 2 / (t + 4 ^ m * t₀)) ^ 2 * term t₀ t x m
      ≤ 1024 * 36 ^ ((d : ℝ) / 2) * 32 * mix t₀ N t x / u := by
    intro m hm
    obtain ⟨h1, h2, h3⟩ := facts m hm
    have hp : (0 : ℝ) < 4 ^ m * t₀ := by positivity
    refine (term_le h0 ht x (m := m) (n := M) (by linarith) (by linarith)).trans ?_
    have e1 : (4 : ℝ) ^ M / 4 ^ m ≤ 32 * u := by
      have a : (4 : ℝ) ^ M / 4 ^ m ≤ 4 ^ M := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      have b : (4 : ℝ) ^ M ≤ 32 * (t / t₀) := by
        rw [← mul_div_assoc, le_div_iff₀ h0]; exact hM32
      simp only [u]; linarith
    have e2 : Real.exp (-(‖x‖ ^ 2 / (t + 4 ^ m * t₀) / 8)) ≤ 1 / u / u := by
      have : 1 / u / u = Real.exp (-(2 * Real.log u)) := by
        rw [two_mul, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith)]
        field_simp
      rw [this]
      exact Real.exp_le_exp.2 (by linarith)
    have e3 : term t₀ t x M ≤ mix t₀ N t x :=
      single_le_sum (f := fun m => term t₀ t x m) (fun m _ => term_nonneg h0 (by linarith) x m)
        (mem_range.2 hMN)
    have hu0 : 0 < u := by linarith
    calc _ ≤ 1024 * 36 ^ ((d : ℝ) / 2) * (32 * u) * (1 / u / u) * mix t₀ N t x := by
          gcongr
          exact term_nonneg h0 (by linarith) x M
      _ = _ := by field_simp
  have hcard : (#F : ℝ) ≤ u := by
    have hsub : F ⊆ range ⌊u⌋₊ := by
      intro m hm
      obtain ⟨h1, h2, h3⟩ := facts m hm
      have a : ((m + 1 : ℕ) : ℝ) ≤ 4 ^ m := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 4)
      have b : (4 : ℝ) ^ m ≤ t / t₀ := by rw [le_div_iff₀ h0]; exact h3
      exact mem_range.2 (Nat.lt_of_succ_le (Nat.le_floor (by simp only [u]; push_cast at a ⊢; linarith)))
    calc (#F : ℝ) ≤ ⌊u⌋₊ := by
          have := card_le_card hsub; rw [card_range] at this; exact_mod_cast this
      _ ≤ u := Nat.floor_le (by linarith)
  refine (sum_le_card_nsmul F _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hu0 : 0 < u := by linarith
  calc _ ≤ u * (1024 * 36 ^ ((d : ℝ) / 2) * 32 * mix t₀ N t x / u) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

/-- The far terms with `t < 4 ^ m t₀`. -/
lemma sum_far_large {t₀ t : ℝ} (h0 : 0 < t₀) (ht : 0 ≤ t) (N : ℕ) (x : 𝔼)
    (hx : ‖x‖ ^ 2 ≤ 4 ^ N * t₀) :
    ∑ m ∈ (range N).filter (fun m => 64 * (1 + Real.log (1 + t / t₀)) < ‖x‖ ^ 2 / (t + 4 ^ m * t₀) ∧
        ¬ 4 ^ m * t₀ ≤ t), (1 + ‖x‖ ^ 2 / (t + 4 ^ m * t₀)) ^ 2 * term t₀ t x m
      ≤ 1024 * 36 ^ ((d : ℝ) / 2) * 16 * mix t₀ N t x := by
  set F := (range N).filter (fun m => 64 * (1 + Real.log (1 + t / t₀)) < ‖x‖ ^ 2 / (t + 4 ^ m * t₀) ∧
    ¬ 4 ^ m * t₀ ≤ t)
  have hlog : 0 ≤ Real.log (1 + t / t₀) := Real.log_nonneg (by
    have : 0 ≤ t / t₀ := by positivity
    linarith)
  have hterm : ∀ m ∈ F, m + 2 < N ∧ (1 + ‖x‖ ^ 2 / (t + 4 ^ m * t₀)) ^ 2 * term t₀ t x m
      ≤ 1024 * 36 ^ ((d : ℝ) / 2) * 16 * term t₀ t x (m + 2) := by
    intro m hm
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hm
    push Not at h3
    have hT := width_pos h0 (by linarith : 0 < t + t₀) m
    have e : (4 : ℝ) ^ (m + 2) = 16 * 4 ^ m := by rw [pow_add]; ring
    constructor
    · by_contra hc
      have h4 : (4 : ℝ) ^ N ≤ 4 ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [e] at h4
      rw [lt_div_iff₀ hT] at h2
      nlinarith
    · refine (term_le h0 ht x (m := m) (n := m + 2) (by rw [e]; nlinarith) (by rw [e]; nlinarith)).trans ?_
      have e1 : (4 : ℝ) ^ (m + 2) / 4 ^ m = 16 := by rw [e]; field_simp
      have e2 : Real.exp (-(‖x‖ ^ 2 / (t + 4 ^ m * t₀) / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ (term_nonneg h0 (by linarith) x _)
      exact mul_le_of_le_one_right (by positivity) e2
  refine (sum_le_sum fun m hm => (hterm m hm).2).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_image (f := fun m => term t₀ t x m) (g := fun m => m + 2) fun a _ b _ h => by simpa using h]
  refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun m _ _ => term_nonneg h0 (by linarith) x m
  obtain ⟨m, hm, rfl⟩ := mem_image.1 hn
  exact mem_range.2 (hterm m hm).1

/-- **Relative derivatives of the sums of Gaussian functions.** -/
theorem mixDeriv (d : ℕ) : MixDeriv d := by
  refine ⟨24 * (4225 + 1024 * 36 ^ ((d : ℝ) / 2) * 48), fun t₀ t N h0 ht x hx i hi => ?_⟩
  set Θ := 1 + Real.log (1 + t / t₀)
  have hΘ : 1 ≤ Θ := by
    have : 0 ≤ Real.log (1 + t / t₀) := Real.log_nonneg (by
      have : 0 ≤ t / t₀ := by positivity
      linarith)
    simp only [Θ]; linarith
  have ht' : 0 < t + t₀ := by linarith
  rw [rpow_half (a := Θ / (t + t₀)) (by positivity)]
  set l := √(Θ / (t + t₀))
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  refine (norm_iteratedFDeriv_mix h0 ht' N x hi).trans ?_
  have hT : ∀ m, t + t₀ ≤ t + 4 ^ m * t₀ := fun m => by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  let r : ℕ → ℝ := fun m => ‖x‖ ^ 2 / (t + 4 ^ m * t₀)
  have hr : ∀ m, 0 ≤ r m := fun m => div_nonneg (sq_nonneg _) (ht'.le.trans (hT m))
  let q : ℕ → ℝ := fun m => √((1 + r m) / (t + 4 ^ m * t₀)) ^ i
  have hnn := term_nonneg h0 ht' x
  have near : ∀ m, r m ≤ 64 * Θ → q m ≤ 4225 * l ^ i := by
    intro m hm
    have h1 : √((1 + r m) / (t + 4 ^ m * t₀)) ≤ √65 * l := by
      rw [← Real.sqrt_mul (by norm_num), ← mul_div_assoc]
      refine Real.sqrt_le_sqrt (div_le_div₀ (by positivity) (by linarith) ht' (hT m))
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 i).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc √65 ^ i ≤ √65 ^ 4 := pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) hi
      _ = (√65 ^ 2) ^ 2 := by ring
      _ = 4225 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have far : ∀ m, q m ≤ (1 + r m) ^ 2 * l ^ i := fun m =>
    width_le (ht'.trans_le (hT m)) (hr m) (Real.sqrt_le_sqrt
      (div_le_div₀ (by positivity) hΘ ht' (hT m))) hi
  have hsum : ∑ m ∈ range N, q m * term t₀ t x m
      ≤ (4225 + 1024 * 36 ^ ((d : ℝ) / 2) * 48) * l ^ i * mix t₀ N t x := by
    rw [← sum_filter_add_sum_filter_not (range N) fun m => 64 * Θ < r m,
      ← sum_filter_add_sum_filter_not ((range N).filter fun m => 64 * Θ < r m) fun m => 4 ^ m * t₀ ≤ t,
      filter_filter, filter_filter]
    have hF : ∀ F : Finset ℕ, ∑ m ∈ F, q m * term t₀ t x m
        ≤ l ^ i * ∑ m ∈ F, (1 + r m) ^ 2 * term t₀ t x m := fun F => by
      rw [mul_sum]
      refine sum_le_sum fun m _ => (mul_le_mul_of_nonneg_right (far m) (hnn m)).trans
        (le_of_eq (by ring))
    have h1 := (hF _).trans (mul_le_mul_of_nonneg_left (sum_far_small h0 ht N x hx) (pow_nonneg hl i))
    have h2 := (hF _).trans (mul_le_mul_of_nonneg_left (sum_far_large h0 ht N x hx) (pow_nonneg hl i))
    have h3 : ∑ m ∈ (range N).filter (fun m => ¬ 64 * Θ < r m), q m * term t₀ t x m
        ≤ 4225 * l ^ i * mix t₀ N t x := by
      calc _ ≤ ∑ m ∈ (range N).filter (fun m => ¬ 64 * Θ < r m), 4225 * l ^ i * term t₀ t x m :=
            sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
              (near m (not_lt.1 (mem_filter.1 hm).2)) (hnn m)
        _ ≤ ∑ m ∈ range N, 4225 * l ^ i * term t₀ t x m :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
              mul_nonneg (by positivity) (hnn m)
        _ = _ := by rw [← mul_sum]; rfl
    refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq (by ring))
  calc _ = 24 * ∑ m ∈ range N, q m * term t₀ t x m := by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by simp only [q, r, term]; ring
    _ ≤ 24 * _ := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

end UniverseBirth.Mix
