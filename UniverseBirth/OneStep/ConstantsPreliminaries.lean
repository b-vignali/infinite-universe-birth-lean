/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.OneScale

/-!
# Preparations for the choice of the constants
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace UniverseBirth

open Mink

variable {d : ℕ}

lemma integral_sq_poisson (r : ℝ≥0) : ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure r = r ^ 2 + r := by
  have hi : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
    refine integrable_poissonMeasure_iff.2 ?_
    refine (summable_sq_poisson r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast Nat.le_self_pow two_ne_zero n
  have h0 := hasSum_integral_poissonMeasure hi
  rw [integral_id_poisson] at h0
  have h1 := (h0.add (hasSum_one_poissonMeasure r)).mul_left (r : ℝ)
  have h2 : HasSum (fun n : ℕ => (Real.exp (-r) * r ^ (n + 1) / (n + 1)!) • (((n + 1 : ℕ) : ℝ) ^ 2))
      (r * (r + 1)) := by
    refine h1.congr_fun fun n => ?_
    rw [Nat.factorial_succ, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h3 := (hasSum_nat_add_iff' (f := fun n : ℕ => (Real.exp (-r) * r ^ n / (n)!) • ((n : ℝ) ^ 2)) 1
    (g := (r : ℝ) ^ 2 + r)).1 (by
      convert h2 using 1
      simp; ring)
  rw [integral_poissonMeasure]
  exact h3.tsum_eq

lemma one_div_factorial_le_Z {M : Type*} [PartialOrder M] {S : Set M} (hS : S.Finite) :
    1 / ((S.ncard)! : ℝ) ≤ Z S := by
  have h := Z_pos hS
  rw [Z] at h ⊢
  have hf : (0 : ℝ) < (S.ncard)! := by positivity
  have h1 : (0 : ℝ) < numExt S := by
    by_contra h0
    have : (numExt S : ℝ) / (S.ncard)! ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hf.le
    linarith
  gcongr
  exact_mod_cast (by exact_mod_cast h1 : 0 < numExt S)

/-- **A lower bound for the entropy.** -/
lemma integral_logZ_ge {M : Type*} [MeasurableSpace M] [PartialOrder M] {Ω : Type*}
    [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : Measure M} {X : Ω → Set M}
    (hX : IsPoissonProcess μ Pr X) {A : Set M} (hA : MeasurableSet A) (h : μ A < ∞)
    (h0 : 0 < (μ A).toReal) :
    -((μ A).toReal * Real.log (μ A).toReal + 1) ≤ ∫ ω, Real.log (Z (X ω ∩ A)) ∂Pr := by
  set K := (μ A).toReal
  have i1 := integrable_ncard hX hA h
  have i2 := integrable_ncard_sq hX hA h
  have e2 : ∫ ω, ((X ω ∩ A).ncard : ℝ) ^ 2 ∂Pr = K ^ 2 + K := by
    have h1 : ∫ n : ℕ, (n : ℝ) ^ 2 ∂(Pr.map fun ω => (X ω ∩ A).ncard) =
        ∫ ω, ((X ω ∩ A).ncard : ℝ) ^ 2 ∂Pr :=
      integral_map (measurable_ncard hX hA).aemeasurable .of_discrete
    rw [← h1, map_ncard hX hA h, integral_sq_poisson]
    rfl
  have e1 := integral_ncard hX hA h
  by_cases hi : Integrable (fun ω => Real.log (Z (X ω ∩ A))) Pr
  swap
  · rw [integral_undef hi]
    have : -1 ≤ K * Real.log K := by
      have h1 := Real.one_sub_inv_le_log_of_pos h0
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      rw [mul_sub, mul_inv_cancel₀ h0.ne'] at h2
      linarith
    linarith
  have h3 : ∫ ω, -(((X ω ∩ A).ncard : ℝ) * (Real.log K - 1) + ((X ω ∩ A).ncard : ℝ) ^ 2 / K) ∂Pr ≤
      ∫ ω, Real.log (Z (X ω ∩ A)) ∂Pr := by
    refine integral_mono_ae ((i1.mul_const _).add (i2.div_const _)).neg hi ?_
    filter_upwards [hX.ae_finite hA h] with ω hω
    set n := (X ω ∩ A).ncard
    have h4 := Real.log_le_log (by positivity) (one_div_factorial_le_Z hω)
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h4
    have h5 : Real.log (n ! : ℝ) ≤ n * Real.log n := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn]; simp
      · rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
    have h6 : (n : ℝ) * Real.log n ≤ n * (Real.log K - 1) + (n : ℝ) ^ 2 / K := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn]; simp
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have h7 := Real.log_le_sub_one_of_pos (div_pos hn' h0)
        rw [Real.log_div hn'.ne' h0.ne'] at h7
        have h8 := mul_le_mul_of_nonneg_left h7 hn'.le
        have : (n : ℝ) * (n / K - 1) = (n : ℝ) ^ 2 / K - n := by ring
        rw [mul_sub] at h8
        linarith
    change -(_ : ℝ) ≤ _
    linarith
  refine le_trans (le_of_eq ?_) h3
  have i3 : Integrable (fun ω => ((X ω ∩ A).ncard : ℝ) * (Real.log K - 1)) Pr := i1.mul_const _
  rw [integral_neg, integral_add i3 (i2.div_const _), integral_mul_const, integral_div, e1, e2]
  have : μ.real A = K := rfl
  field_simp
  ring

/-- **A fine finite set of events.** -/
lemma exists_grid (d : ℕ) {r k : ℝ} (hr : 0 ≤ r) (hk : 0 < k) :
    ∃ Gd : Finset (Mink d), (∀ z : Mink d, ‖z‖ ≤ r → ∃ p ∈ Gd, z ≤ p ∧ p ≤ z + time k) ∧
      (Gd.card : ℝ) ≤ (4 * ((r + k) * (2 * (d + 1)) / k + 1) + 1) ^ (d + 1) := by
  classical
  set s := k / (2 * (d + 1)) with hs
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs0 : 0 < s := by positivity
  set n := ⌈(r + k) / s⌉₊ with hn
  let I := Finset.Icc (-(n : ℤ)) n
  let G : Finset (ℤ × (Fin d → ℤ)) := I ×ˢ Fintype.piFinset fun _ => I
  let f : ℤ × (Fin d → ℤ) → Mink d := fun q => (q.1 * s, WithLp.toLp 2 fun i => (q.2 i : ℝ) * s)
  have hI : I.card = 2 * n + 1 := by simp [I]; omega
  refine ⟨G.image f, fun z hz => ?_, ?_⟩
  · let q : ℤ × (Fin d → ℤ) := (⌊(z.t + k / 2) / s⌋, fun i => ⌊z.x i / s⌋)
    have key : ∀ y : ℝ, |y| ≤ r + k / 2 → ⌊y / s⌋ ∈ I := fun y hy => by
      have h1 : |y / s| ≤ (r + k / 2) / s := by
        rw [abs_div, abs_of_pos hs0]; gcongr
      have h2 : (r + k / 2) / s + 1 ≤ (r + k) / s := by
        rw [div_add_one hs0.ne']
        have : s ≤ k / 2 := by
          rw [hs]; gcongr; linarith
        exact div_le_div_of_nonneg_right (by linarith) hs0.le
      have h3 := Nat.le_ceil ((r + k) / s)
      rw [abs_le] at h1
      refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ?_⟩
      · push_cast; linarith [h1.1]
      · push_cast; linarith [h1.2, Int.floor_le (y / s)]
    have ht : |z.t| ≤ r := (norm_fst_le (z : ℝ × EuclideanSpace ℝ (Fin d))).trans hz
    have hx : ∀ i, |z.x i| ≤ r := fun i => (abs_apply_le z.x i).trans
      ((norm_snd_le (z : ℝ × EuclideanSpace ℝ (Fin d))).trans hz)
    refine ⟨f q, Finset.mem_image_of_mem f (Finset.mem_product.2 ⟨key _ ?_,
      Fintype.mem_piFinset.2 fun i => key _ ((hx i).trans (by linarith))⟩), ?_⟩
    · rw [abs_le] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
    have fl : ∀ y : ℝ, (⌊y / s⌋ : ℝ) * s ≤ y ∧ y - s ≤ (⌊y / s⌋ : ℝ) * s := fun y => by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y / s)) hs0.le
      have h2 := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (y / s)).le hs0.le
      rw [div_mul_cancel₀ _ hs0.ne'] at h1 h2
      constructor <;> linarith
    have e1 : (f q).t = (⌊(z.t + k / 2) / s⌋ : ℝ) * s := rfl
    have e2 : ∀ i, (f q).x i = (⌊z.x i / s⌋ : ℝ) * s := fun i => rfl
    have hsd : (d + 1) * s = k / 2 := by rw [hs]; field_simp
    have hx' : ‖(f q).x - z.x‖ ≤ d * s := by
      have h3 : ‖(f q).x - z.x‖ ≤ ∑ i, ‖((f q).x - z.x) i‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_left (by positivity) |>.2 ?_ |>.trans le_rfl
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
      refine h3.trans ((Finset.sum_le_card_nsmul _ _ s fun i _ => ?_).trans ?_)
      · change ‖(f q).x i - z.x i‖ ≤ s
        rw [e2, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(fl (z.x i)).1, (fl (z.x i)).2]
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e3 : (time k : Mink d).x = 0 := rfl
    have e4 : (time k : Mink d).t = k := rfl
    have := fl (z.t + k / 2)
    constructor
    · rw [le_def, e1]; nlinarith [this.1, this.2]
    · rw [le_def, x_add, t_add, e3, e4, add_zero, norm_sub_rev, e1]; nlinarith [this.1, this.2]
  · have h1 : (G.image f).card ≤ (2 * n + 1) ^ (d + 1) := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_product, Fintype.card_piFinset, hI]
      simp [pow_succ']
    have h2 : ((G.image f).card : ℝ) ≤ (2 * n + 1) ^ (d + 1) := by exact_mod_cast h1
    refine h2.trans ?_
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ (r + k) / s by positivity)
    have h4 : (r + k) / s = (r + k) * (2 * (d + 1)) / k := by rw [hs]; field_simp
    rw [← hn, h4] at h3
    have h5 : 0 ≤ (r + k) * (2 * (d + 1)) / k := by positivity
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith

/-- The norm of a boost. -/
lemma norm_boost_le (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) : ‖boost p z‖ ≤ 3 * lf p * ‖z‖ := by
  have hp := (norm_lt_lf p).le
  have h1 := one_le_lf p
  have ht : ‖z.t‖ ≤ ‖z‖ := norm_fst_le (z : ℝ × EuclideanSpace ℝ (Fin d))
  have hx : ‖z.x‖ ≤ ‖z‖ := norm_snd_le (z : ℝ × EuclideanSpace ℝ (Fin d))
  have hz := norm_nonneg z
  have hp0 := norm_nonneg p
  have hin : |inner ℝ p z.x| ≤ lf p * ‖z‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hp hx (norm_nonneg _) (by linarith))
  refine max_le ?_ ?_
  · change ‖lf p * z.t + inner ℝ p z.x‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ lf p), Real.norm_eq_abs (inner ℝ p z.x)]
    have := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ lf p)
    nlinarith
  · change ‖z.x + (z.t + inner ℝ p z.x / (lf p + 1)) • p‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h2 : ‖z.t + inner ℝ p z.x / (lf p + 1)‖ ≤ 2 * ‖z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, Real.norm_of_nonneg (by linarith : 0 ≤ lf p + 1), Real.norm_eq_abs (inner ℝ p z.x)]
      have : |inner ℝ p z.x| / (lf p + 1) ≤ ‖z‖ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h3 := mul_le_mul h2 hp hp0 (by positivity)
    nlinarith

lemma dil_le {q q' : ℝ} (hq : 0 < q) (h : q ≤ q') : dil d q' ≤ dil d q :=
  Real.rpow_le_rpow_of_nonpos hq h (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

lemma dil_mul {q c : ℝ} (hq : 0 < q) (hc : 1 ≤ c) :
    dil d q ≤ c * dil d (c * q) ∧ dil d (q / c) ≤ c * dil d q := by
  have hc0 : 0 < c := by linarith
  have h1 : ∀ q : ℝ, 0 < q → dil d q ≤ c * dil d (c * q) := fun q hq => by
    rw [dil, dil, Real.mul_rpow hc0.le hq.le, ← mul_assoc]
    have h2 : 1 ≤ c * c ^ (-(1 : ℝ) / (d + 1)) := by
      have h3 : c ^ (-1 : ℝ) ≤ c ^ (-(1 : ℝ) / (d + 1)) := by
        refine Real.rpow_le_rpow_of_exponent_le hc ?_
        rw [le_div_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
      rw [Real.rpow_neg_one] at h3
      calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc0.le
    exact le_mul_of_one_le_left (Real.rpow_nonneg hq.le _) h2
  refine ⟨h1 q hq, ?_⟩
  have := h1 (q / c) (by positivity)
  rwa [mul_div_cancel₀ _ hc0.ne'] at this

end UniverseBirth
