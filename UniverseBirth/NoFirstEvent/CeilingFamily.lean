/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.CeilingRegion
public import UniverseBirth.OneStep.CeilingStep

/-!
# Borel–Cantelli: all the ceilings at once
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ}

lemma badProb_congr {M : Type*} [PartialOrder M] (S : Set M) {U V : M → ℝ} (h : ∀ x ∈ S, U x = V x) (g : ℝ) :
    badProb S U g = badProb S V g := by
  unfold badProb
  by_cases hS : S.Finite
  · rw [dite_eq_left hS, dite_eq_left hS]
    have e : ∀ f : S → ℝ, (∃ x : S, f x + g ≤ U x) ↔ ∃ x : S, f x + g ≤ V x := fun f =>
      exists_congr fun x => by rw [h x x.2]
    simp only [e]
  · rw [dite_eq_right hS, dite_eq_right hS]

lemma eventually_exp_big (q : ℕ) {c : ℝ} (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, x ^ q ≤ Real.exp (c * x) := by
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop (k := q) hc).bound zero_lt_one, eventually_ge_atTop 0] with x hx h0
  rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    one_mul] at hx

lemma summable_exp_nat : Summable fun J : ℕ => Real.exp (-(J : ℝ)) := by
  simpa using Real.summable_exp_neg_nat

/-- A union over a finite family, then Borel–Cantelli. -/
lemma ae_eventually_family {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ι : ℕ → Type*} [∀ J, Fintype (ι J)] {E : ∀ J, ι J → Set Ω} {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ᶠ J in atTop, ∀ i, Pr.real (E J i) ≤ b J / Fintype.card (ι J)) (hb0 : ∀ J, 0 ≤ b J) :
    ∀ᵐ ω ∂Pr, ∀ᶠ J in atTop, ∀ i, ω ∉ E J i := by
  classical
  obtain ⟨J₀, h₀⟩ := eventually_atTop.1 h
  let G : ℕ → Set Ω := fun J => if J₀ ≤ J then ⋃ i, E J i else ∅
  have hG : ∀ J, Pr (G J) ≤ ENNReal.ofReal (b J) := fun J => by
    by_cases hJ : J₀ ≤ J
    · simp only [G, ite_eq_left hJ]
      refine (measure_iUnion_fintype_le _ _).trans ?_
      have h1 : ∀ i ∈ Finset.univ, Pr (E J i) ≤ ENNReal.ofReal (b J / Fintype.card (ι J)) := fun i _ => by
        rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (h₀ J hJ i)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases h2 : (Fintype.card (ι J) : ℝ) = 0
      · rw [h2, zero_mul]; exact hb0 J
      · rw [mul_div_cancel₀ _ h2]
    · simp only [G, ite_eq_right hJ, measure_empty]; exact zero_le
  have hs : ∑' J, Pr (G J) ≠ ∞ :=
    ((tsum_le_tsum hG).trans_lt hb.tsum_ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω, eventually_ge_atTop J₀] with J h1 h2 i h3
  refine h1 ?_
  simp only [G, ite_eq_left h2]
  exact mem_iUnion.2 ⟨i, h3⟩

/-- **All the ceilings at once.** -/
lemma ae_family (U : Uni d) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) {ι : ℕ → Type*} [∀ J, Fintype (ι J)]
    {p q : ℕ} (hp : 1 ≤ p) (hι : ∀ᶠ J : ℕ in atTop, (Fintype.card (ι J) : ℝ) ≤ Real.exp ((J : ℝ) ^ q))
    {y : ∀ J, ι J → ℝ} {D : ∀ J, ι J → Set (Mink d)} {V : ∀ J, ι J → Mink d → ℝ}
    (hy : ∀ (J : ℕ) i, (J : ℝ) / 3 ≤ y J i ∧ y J i ≤ J)
    (hS : ∀ᶠ J : ℕ in atTop, ∀ i : ι J, ∃ S : Ceil d ((J : ℝ) ^ p) (Real.exp (y J i)), S.μ = U.μ ∧
      S.D = D J i ∧ ∀ z ∈ S.D, S.U z = V J i z) :
    ∀ᵐ ω ∂Pr, ∀ᶠ J : ℕ in atTop, ∀ i,
      badProb (X ω ∩ D J i) (V J i) (1 / (J : ℝ) ^ p) ≤ Real.exp (-Real.exp (J / 6)) := by
  obtain ⟨Λ₀, a, hstep⟩ := ceil_step d
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  have key := ae_eventually_family (Pr := Pr) (ι := ι) (b := fun J : ℕ => Real.exp (-(J : ℝ)))
    (E := fun J i => {ω | Real.exp (-√(Real.exp (y J i))) <
      badProb (X ω ∩ D J i) (V J i) (1 / (J : ℝ) ^ p)}) summable_exp_nat ?_ fun J => (Real.exp_pos _).le
  · filter_upwards [key] with ω h1
    filter_upwards [h1] with J h2 i
    have h3 := not_lt.1 (h2 i)
    refine h3.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [← Real.exp_half]
    exact Real.exp_le_exp.2 (by linarith [(hy J i).1])
  · filter_upwards [hι, hS, hreal (eventually_ge_atTop Λ₀), hreal (eventually_ge_atTop 1),
      hreal (eventually_exp_big (p * a) (show (0 : ℝ) < 1 / 3 by norm_num)),
      hreal (eventually_exp_big (q + 1) (show (0 : ℝ) < 1 / 12 by norm_num)),
      hreal (eventually_exp_big 2 (show (0 : ℝ) < 1 / 12 by norm_num)), hreal (eventually_ge_atTop 2)]
      with J h1 h2 h3 h4 h5 h6 h7 h8 i
    obtain ⟨S, hμ, hD, hV⟩ := h2 i
    have : NullSingletonClass S.μ := ⟨fun x => S.hμ (measure_singleton x)⟩
    have hΛ : (J : ℝ) ≤ (J : ℝ) ^ p := le_self_pow₀ h4 (by omega)
    have h9 := hstep ((J : ℝ) ^ p) (Real.exp (y J i)) (h3.trans hΛ) (by
      rw [← pow_mul]; exact h5.trans (Real.exp_le_exp.2 (by linarith [(hy J i).1])))
      (by rw [Real.log_exp]; exact (hy J i).2.trans hΛ) S Ω Pr X (by rw [hμ]; exact hX)
    have e : ∀ ω, badProb (X ω ∩ S.D) S.U (1 / (J : ℝ) ^ p) =
        badProb (X ω ∩ D J i) (V J i) (1 / (J : ℝ) ^ p) := fun ω => by
      rw [badProb_congr (X ω ∩ S.D) (V := V J i) (fun x hx => hV x hx.2), hD]
    simp only [e] at h9
    refine h9.trans ?_
    have : Nonempty (ι J) := ⟨i⟩
    have hc : 0 < (Fintype.card (ι J) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [le_div_iff₀ hc, ← Real.exp_half, ← Real.exp_half]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h10 : Real.exp (1 / 12 * J) ≤ Real.exp (y J i / 2 / 2) :=
      Real.exp_le_exp.2 (by linarith [(hy J i).1])
    have h11 : (J : ℝ) ^ q * 2 ≤ (J : ℝ) ^ (q + 1) := by rw [pow_succ]; gcongr
    have h12 : (J : ℝ) * 2 ≤ (J : ℝ) ^ 2 := by rw [sq]; gcongr
    linarith

/-- **The number of events in given regions.** -/
lemma ae_count {M : Type*} [MeasurableSpace M] {m : Measure M} {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set M} (hX : IsPoissonProcess m Pr X)
    {B : ℕ → Set M} {b : ℕ → ℝ} (hB : ∀ J, MeasurableSet (B J)) (hb : ∀ J, 0 < b J)
    (hm : ∀ᶠ J in atTop, m (B J) ≤ ENNReal.ofReal (b J)) :
    ∀ᵐ ω ∂Pr, ∀ᶠ J : ℕ in atTop, (X ω ∩ B J).Finite ∧ ((X ω ∩ B J).ncard : ℝ) ≤ (J : ℝ) ^ 2 * b J := by
  obtain ⟨J₀, h₀⟩ := eventually_atTop.1 (hm.and (eventually_ge_atTop 1))
  have h1 : ∀ᵐ ω ∂Pr, ∀ J, J₀ ≤ J → (X ω ∩ B J).Finite := by
    rw [ae_all_iff]; intro J
    by_cases hJ : J₀ ≤ J
    · filter_upwards [hX.ae_finite (hB J) ((h₀ J hJ).1.trans_lt ENNReal.ofReal_lt_top)] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hJ
  have hs : Summable fun J : ℕ => ((J : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.2 (by norm_num)
  have key := ae_eventually_family (Pr := Pr) (ι := fun _ => Unit) (b := fun J : ℕ => ((J : ℝ) ^ 2)⁻¹)
    (E := fun J _ => {ω | ENNReal.ofReal ((J : ℝ) ^ 2 * b J) ≤ ((X ω ∩ B J).encard : ℝ≥0∞)}) hs ?_
    fun J => by positivity
  · filter_upwards [h1, key] with ω h2 h3
    filter_upwards [h3, eventually_ge_atTop J₀] with J h4 h5
    have h6 := h2 J h5
    refine ⟨h6, ?_⟩
    have h7 : ((X ω ∩ B J).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((J : ℝ) ^ 2 * b J) := (not_le.1 (h4 ())).le
    have h8 : ((X ω ∩ B J).encard : ℝ≥0∞) = ENNReal.ofReal ((X ω ∩ B J).ncard : ℝ) := by
      rw [ENNReal.ofReal_natCast, ← h6.cast_ncard_eq]; simp
    rw [h8] at h7
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (hb J).le)).1 h7
  · filter_upwards [eventually_ge_atTop J₀] with J hJ i
    obtain ⟨h2, h3⟩ := h₀ J hJ
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast h3
    have hbJ := hb J
    rw [Fintype.card_unit, Nat.cast_one, div_one]
    have h4 := meas_ge_le_lintegral_div (μ := Pr) (measurable_encard hX (hB J)).aemeasurable
      (ε := ENNReal.ofReal ((J : ℝ) ^ 2 * b J)) (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
      ENNReal.ofReal_ne_top
    rw [lintegral_encard hX (hB J) (h2.trans_lt ENNReal.ofReal_lt_top)] at h4
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h4.trans ?_)
    refine (ENNReal.div_le_div_right h2 _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp

end UniverseBirth
