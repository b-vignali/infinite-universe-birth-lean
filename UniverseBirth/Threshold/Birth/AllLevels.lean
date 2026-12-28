/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.CeilingFamily
public import UniverseBirth.NoFirstEvent.HalfVolume
public import UniverseBirth.Threshold.Birth.ScaleChange

/-!
# All the ceilings at once, for real levels

`Slab μ p y R W`: in suitable coordinates `W`, lowered by `y⁻⁴ / 2`, is a ceiling on `R` at the level `y`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Stat

variable {d : ℕ}

/-- `badProb` is monotone. -/
lemma badProb_mono {M : Type*} [PartialOrder M] {S : Set M} {V W : M → ℝ} {g g' : ℝ}
    (h : ∀ x ∈ S, W x - g' ≤ V x - g) : badProb S W g' ≤ badProb S V g := by
  classical
  unfold badProb
  by_cases hS : S.Finite
  · rw [dite_eq_left hS, dite_eq_left hS]
    letI := hS.fintype
    have : Finite S := hS
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_ (measure_mono ?_)) (Z_pos hS).le
    · exact ne_top_of_le_ne_top (by rw [volume_labelings_one]; exact ENNReal.ofReal_ne_top)
        (measure_mono (t := labelings S 0 1) fun f hf => And.left hf)
    · rintro f ⟨hf, x, hx⟩
      exact ⟨hf, x, by have := h x x.2; linarith⟩
  · rw [dite_eq_right hS, dite_eq_right hS]

/-- In suitable coordinates `W` is a ceiling on `R`, at the level `y`. -/
def Slab (μ : Measure (Mink d)) (p : ℕ) (y : ℝ) (R : Set (Mink d)) (W : Mink d → ℝ) : Prop :=
  ∃ (φ : Mink d ≃o Mink d) (N : ℝ) (S : Ceil d (y ^ p) N), Measurable φ ∧ S.μ = μ.map φ ∧
    Real.exp (y / 2) ≤ N ∧ N ≤ Real.exp (y ^ 2) ∧ R = φ ⁻¹' S.D ∧ ∀ z ∈ R, W z - (y ^ 4)⁻¹ / 2 ≤ S.U (φ z)

/-- **One ceiling.** -/
lemma slab_prob (d p : ℕ) (hp : 5 ≤ p) : ∀ᶠ y : ℝ in atTop, ∀ (μ : Measure (Mink d)) (R : Set (Mink d))
    (W : Mink d → ℝ), Slab μ p y R W → ∀ {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (X : Ω → Set (Mink d)), IsPoissonProcess μ Pr X →
    Pr.real {ω | Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ R) W (1 / y ^ 4)} ≤
      Real.exp (-Real.exp (y / 8)) := by
  obtain ⟨Λ₀, a, hstep⟩ := ceil_step d
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Λ₀,
    eventually_exp_big (p * a) (show (0 : ℝ) < 1 / 2 by norm_num)] with y h1 h2 h3
  rintro μ R W ⟨φ, N, S, hφ, hμ, hN, hN', hR, hW⟩ Ω _ Pr _ X hX
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have : NullSingletonClass S.μ := ⟨fun x => S.hμ (measure_singleton x)⟩
  have hX' : IsPoissonProcess S.μ Pr fun ω => φ '' X ω :=
    hX.image hφ φ.injective fun A hA => by rw [hμ, Measure.map_apply hφ hA]
  have hΛ : y ≤ y ^ p := le_self_pow₀ hy1 (by omega)
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have h4 := hstep (y ^ p) N (h2.trans hΛ) (by
      rw [← pow_mul]; exact h3.trans (le_trans (Real.exp_le_exp.2 (by linarith)) hN)) (by
      refine (Real.log_le_log hN0 hN').trans ?_
      rw [Real.log_exp]; exact pow_le_pow_right₀ hy1 (by omega)) S Ω Pr _ hX'
  have hq : Real.exp (y / 4) ≤ √N := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hN)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq' : Real.exp (y / 8) ≤ √√N := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hq)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine (measureReal_mono fun ω hω => ?_).trans (h4.trans (Real.exp_le_exp.2 (neg_le_neg hq')))
  change Real.exp (-√N) < badProb (φ '' X ω ∩ S.D) S.U (1 / y ^ p)
  have hω' : Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ R) W (1 / y ^ 4) := hω
  rw [← image_inter_preimage, ← hR, badProb_image]
  refine (Real.exp_le_exp.2 (neg_le_neg hq)).trans_lt (hω'.trans_le (badProb_mono fun x hx => ?_))
  have h5 := hW x hx.2
  have h6 : 1 / y ^ p ≤ (y ^ 4)⁻¹ / 2 := by
    rw [← one_div, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc y ^ 4 * 2 ≤ y ^ 4 * y := by gcongr
      _ = y ^ 5 := by ring
      _ ≤ y ^ p := pow_le_pow_right₀ hy1 hp
  rw [← one_div] at h5
  rw [← one_div] at h6
  change W x - 1 / y ^ 4 ≤ S.U (φ x) - 1 / y ^ p
  linarith

/-- **All the ceilings of a countable family at once.** -/
theorem ae_slab {μ : Measure (Mink d)} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)} (hX : IsPoissonProcess μ Pr X) {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {p q : ℕ} (hp : 5 ≤ p)
    (hι : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ) ≤ Real.exp ((n : ℝ) ^ q))
    {y : ∀ n, ι n → ℝ} {R : ∀ n, ι n → Set (Mink d)} {W : ∀ n, ι n → Mink d → ℝ}
    (hy : ∀ (n : ℕ) i, (n : ℝ) ≤ y n i)
    (hS : ∀ᶠ n : ℕ in atTop, ∀ i : ι n, Slab μ p (y n i) (R n i) (W n i)) :
    ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop, ∀ i,
      badProb (X ω ∩ R n i) (W n i) (1 / y n i ^ 4) ≤ Real.exp (-Real.exp (y n i / 4)) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  have key := ae_eventually_family (Pr := Pr) (ι := ι) (b := fun J : ℕ => Real.exp (-(J : ℝ)))
    (E := fun n i => {ω | Real.exp (-Real.exp (y n i / 4)) < badProb (X ω ∩ R n i) (W n i) (1 / y n i ^ 4)})
    summable_exp_nat ?_ fun J => (Real.exp_pos _).le
  · filter_upwards [key] with ω h1
    filter_upwards [h1] with n h2 i using not_lt.1 (h2 i)
  · obtain ⟨y₀, h₀⟩ := eventually_atTop.1 (slab_prob d p hp)
    filter_upwards [hι, hS, hreal (eventually_ge_atTop y₀), hreal (eventually_ge_atTop 2),
      hreal (eventually_exp_big (q + 1) (show (0 : ℝ) < 1 / 8 by norm_num)),
      hreal (eventually_exp_big 2 (show (0 : ℝ) < 1 / 8 by norm_num))] with n h1 h2 h3 h4 h5 h6 i
    refine (h₀ _ (h3.trans (hy n i)) μ _ _ (h2 i) Pr X hX).trans ?_
    have : Nonempty (ι n) := ⟨i⟩
    have hc : 0 < (Fintype.card (ι n) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [le_div_iff₀ hc]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h10 : Real.exp (1 / 8 * n) ≤ Real.exp (y n i / 8) := Real.exp_le_exp.2 (by linarith [hy n i])
    have h11 : (n : ℝ) ^ q * 2 ≤ (n : ℝ) ^ (q + 1) := by rw [pow_succ]; gcongr
    have h12 : (n : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by rw [sq]; gcongr
    linarith

/-- **All the ceilings at once, for real levels**: the levels are those of a fine grid. -/
theorem ae_slab_real {μ : Measure (Mink d)} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)} (hX : IsPoissonProcess μ Pr X) {p : ℕ} (hp : 5 ≤ p)
    (m : ℕ) {R : ℝ → Set (Mink d)} {W : ℝ → Mink d → ℝ} (hS : ∀ᶠ y : ℝ in atTop, Slab μ p y (R y) (W y)) :
    ∀ᵐ ω ∂Pr, ∀ᶠ y : ℝ in atTop, ∃ y', y ≤ y' ∧ y' ≤ y + (y ^ m)⁻¹ ∧ y' ≤ ⌊y⌋₊ + 1 ∧
      badProb (X ω ∩ R y') (W y') (1 / y' ^ 4) ≤ Real.exp (-Real.exp (y' / 4)) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  have key := ae_slab hX (ι := fun n => Fin ((2 * n) ^ m + 1)) (q := 1) hp ?_
    (y := fun n i => (n : ℝ) + (i : ℕ) / ((2 * n) ^ m : ℕ)) (R := fun n i => R (n + (i : ℕ) / ((2 * n) ^ m : ℕ)))
    (W := fun n i => W (n + (i : ℕ) / ((2 * n) ^ m : ℕ)))
    (fun n i => le_add_of_nonneg_right (by positivity)) ?_
  · filter_upwards [key] with ω h1
    have h2 := (tendsto_nat_floor_atTop (α := ℝ)).eventually h1
    filter_upwards [h2, eventually_ge_atTop 1] with y h3 h4
    have hn := Nat.floor_le (by linarith : 0 ≤ y)
    have hn' := Nat.lt_floor_add_one y
    have hn1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff _).2 h4
    obtain ⟨n, hnd⟩ : ∃ n, n = ⌊y⌋₊ := ⟨_, rfl⟩
    rw [← hnd] at h3 hn hn' hn1 ⊢
    have hK : (0 : ℝ) < ((2 * n) ^ m : ℕ) := by exact_mod_cast pow_pos (by omega) m
    have h5 : 0 ≤ (y - n) * ((2 * n) ^ m : ℕ) := mul_nonneg (by linarith) hK.le
    have h6 : ⌈(y - n) * ((2 * n) ^ m : ℕ)⌉₊ ≤ (2 * n) ^ m := by
      refine Nat.ceil_le.2 (mul_le_of_le_one_left hK.le (by linarith))
    have h7 := Nat.le_ceil ((y - n) * ((2 * n) ^ m : ℕ))
    have h8 := Nat.ceil_lt_add_one h5
    obtain ⟨j, hj⟩ : ∃ j, j = ⌈(y - n) * ((2 * n) ^ m : ℕ)⌉₊ := ⟨_, rfl⟩
    rw [← hj] at h6 h7 h8
    refine ⟨n + (j : ℕ) / ((2 * n) ^ m : ℕ), ?_, ?_, ?_, h3 ⟨j, by omega⟩⟩
    · have := (le_div_iff₀ hK).2 h7; linarith
    · have h9 : (j : ℝ) / ((2 * n) ^ m : ℕ) ≤ (y - n) + (((2 * n) ^ m : ℕ) : ℝ)⁻¹ := by
        rw [div_le_iff₀ hK, add_mul, inv_mul_cancel₀ hK.ne']; exact h8.le
      have h10 : (((2 * n) ^ m : ℕ) : ℝ)⁻¹ ≤ (y ^ m)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        push_cast
        refine pow_le_pow_left₀ (by linarith) ?_ m
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      linarith
    · have : (j : ℝ) / ((2 * n) ^ m : ℕ) ≤ 1 := (div_le_one hK).2 (by exact_mod_cast h6)
      linarith
  · filter_upwards [hreal (eventually_exp_big (m + m + 1) (show (0 : ℝ) < 1 by norm_num)),
      hreal (eventually_ge_atTop 2)] with n h1 h2
    rw [Fintype.card_fin, pow_one]
    rw [one_mul] at h1
    refine le_trans ?_ h1
    push_cast
    have h3 : (2 * n : ℝ) ^ m ≤ (n : ℝ) ^ (m + m) := by
      rw [← two_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) m
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (m + m) := one_le_pow₀ (by linarith)
    rw [pow_succ]; nlinarith
  · obtain ⟨y₀, h₀⟩ := eventually_atTop.1 hS
    filter_upwards [hreal (eventually_ge_atTop y₀)] with n hn i
    exact h₀ _ (hn.trans (le_add_of_nonneg_right (by positivity)))

end Stat

end UniverseBirth
