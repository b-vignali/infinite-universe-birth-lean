/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.CeilingWeights
public import UniverseBirth.NoFirstEvent.ConformalTransfer
public import UniverseBirth.NoFirstEvent.Departure
public import UniverseBirth.NoFirstEvent.DescentStep
public import UniverseBirth.NoFirstEvent.LowCeilingCount

/-!
# The levels of the descent, and the almost sure events
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {U : Uni d}

/-- The loss in one step. -/
noncomputable def gap (J : ℕ) : ℝ := ((J : ℝ)⁻¹) ^ 2

/-- The level at the step `i`. -/
noncomputable def lev (J i : ℕ) : ℝ := J + i * Real.log (1 / 2 + gap J)

lemma gap_pos {J : ℕ} (hJ : 2 ≤ J) : 0 < gap J := by
  have : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  rw [gap]; positivity

lemma gap_le {J : ℕ} (hJ : 2 ≤ J) : gap J ≤ 1 / 4 := by
  have h1 : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have h2 : (J : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos h1
  have h3 : 0 < (J : ℝ)⁻¹ := by positivity
  rw [gap]; nlinarith

lemma lev_zero (J : ℕ) : lev J 0 = J := by simp [lev]

lemma lev_succ (J i : ℕ) : lev J (i + 1) = lev J i + Real.log (1 / 2 + gap J) := by
  rw [lev, lev]; push_cast; ring

lemma exp_lev_succ {J : ℕ} (hJ : 2 ≤ J) (i : ℕ) :
    Real.exp (lev J (i + 1)) = Real.exp (lev J i) * (1 / 2 + gap J) := by
  rw [lev_succ, Real.exp_add, Real.exp_log (by linarith [gap_pos hJ])]

lemma log_gap {J : ℕ} (hJ : 2 ≤ J) : -(7 / 10) ≤ Real.log (1 / 2 + gap J) ∧ Real.log (1 / 2 + gap J) ≤ 0 := by
  have h1 := gap_pos hJ
  have h2 := gap_le hJ
  refine ⟨?_, Real.log_nonpos (by linarith) (by linarith)⟩
  have h3 : Real.log (1 / 2) ≤ Real.log (1 / 2 + gap J) := Real.log_le_log (by norm_num) (by linarith)
  rw [one_div, Real.log_inv, ← one_div] at h3
  linarith [Real.log_two_lt_d9]

lemma lev_mem {J i : ℕ} (hJ : 2 ≤ J) (hi : i ≤ J / 2) : (J : ℝ) / 3 ≤ lev J i ∧ lev J i ≤ J := by
  have h1 := log_gap hJ
  have h2 : (i : ℝ) ≤ J / 2 := (Nat.cast_le.2 hi).trans Nat.cast_div_le
  have h3 : (0 : ℝ) ≤ i := by positivity
  have h4 : (0 : ℝ) ≤ J := by positivity
  rw [lev]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1.1 h3]
  · have := mul_nonpos_of_nonneg_of_nonpos h3 h1.2; linarith

lemma lev_end {J : ℕ} (hJ : 4 ≤ J) : lev J (J / 2) ≤ 4 / 5 * J + 1 := by
  have h0 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have h1 : gap J ≤ 1 / 16 := by
    have h2 : (J : ℝ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h0
    have h3 : 0 < (J : ℝ)⁻¹ := by positivity
    rw [gap]; nlinarith
  have h2 : Real.log (1 / 2 + gap J) ≤ -(1 / 2) + 1 / 16 := by
    have := gap_pos (by omega : 2 ≤ J)
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / 2 + gap J by linarith)
    linarith
  have h3 : ((J : ℝ) - 1) / 2 ≤ ((J / 2 : ℕ) : ℝ) := by
    have : J ≤ 2 * (J / 2) + 1 := by omega
    have : (J : ℝ) ≤ 2 * ((J / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  rw [lev]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((J / 2 : ℕ) : ℝ))]

variable {P : Par U} (k : KPar P)

/-- The start of the region at the step `i`. -/
noncomputable def start (U : Uni d) (J i : ℕ) : ℝ := (U.exists_level (lev J i - 4 * Real.log J)).choose

lemma v_start (U : Uni d) (J i : ℕ) : U.v (start U J i) = lev J i - 4 * Real.log J :=
  (U.exists_level (lev J i - 4 * Real.log J)).choose_spec

/-- The supersolution. -/
noncomputable def Phi (J : ℕ) (q : Wts d J) (z : Mink d) : ℝ := (P.jet J (kpart k J q)).f (U.v z.t) z.x

/-- The up-set at the step `i`. -/
noncomputable def Hi (P : Par U) (J i : ℕ) : Set (Mink d) := P.reg J (lev J i) (start U J i)

/-- The region of the labels at the step `i`. -/
noncomputable def Di (J : ℕ) (q : Wts d J) (i : ℕ) : Set (Mink d) :=
  {z | z ∈ Hi P J i ∧ U.v z.t ≤ lev J i + P.c₂ ∧ Real.exp (U.v z.t - lev J i) / Phi k J q z ≤ 1}

/-- The ceiling at the step `i`. -/
noncomputable def Vi (J : ℕ) (q : Wts d J) (i : ℕ) (z : Mink d) : ℝ :=
  Real.exp (U.v z.t - lev J i) / Phi k J q z - gap J / 2

/-- The exponent. -/
def pp (d : ℕ) : ℕ := 12 * (6 * d + 2 + 4 * d + 20) + 40

lemma lvl {J : ℕ} (hJ : 2 ≤ J) (hB : Big P J) (q : Wts d J) {i : ℕ} (hi : i ≤ J / 2) :
    Lvl P J (lev J i) (start U J i) (kpart k J q) (6 * d + 2) :=
  ⟨hB, (lev_mem hJ hi).1, (lev_mem hJ hi).2, v_start U J i, good_kpart k q, fun _ hv x => kpart_le k q hJ hv x⟩

lemma ae_ceilings {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∀ᶠ J : ℕ in atTop, ∀ (q : Wts d J) (i : ℕ), i < J / 2 →
      badProb (X ω ∩ Di k J q i) (Vi k J q i) (1 / (J : ℝ) ^ pp d) ≤ Real.exp (-Real.exp (J / 6)) := by
  have h := ae_family U hX (ι := fun J => Wts d J × Fin (J / 2)) (p := pp d) (q := 6 * d + 3)
    (by unfold pp; omega) (by filter_upwards [eventually_ge_atTop 2] with J hJ using card_index hJ)
    (y := fun J i => lev J i.2) (D := fun J i => Di k J i.1 i.2) (V := fun J i => Vi k J i.1 i.2)
    (fun J i => by
      have h1 := i.2.2
      exact lev_mem (by omega) h1.le) (by
      filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually (eventually_big P)] with J hJ hB i
      obtain ⟨S, h1, h2, h3⟩ := (lvl k hJ hB i.1 i.2.2.le).exists_ceil
      exact ⟨S, h1, h2, h3⟩)
  filter_upwards [h] with ω hω
  filter_upwards [hω] with J hJ q i hi
  exact hJ (q, ⟨i, hi⟩)

/-- The box that contains all the regions. -/
def BoxJ (P : Par U) (J : ℕ) : Set (Mink d) := {z | U.v z.t ≤ J + P.c₂ ∧ ‖z.x‖ ≤ (J : ℝ) ^ 4}

lemma ae_box {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∀ᶠ J : ℕ in atTop, (X ω ∩ BoxJ P J).Finite ∧
      ((X ω ∩ BoxJ P J).ncard : ℝ) ≤ (J : ℝ) ^ 2 * (Real.exp (J + P.c₂) * ((J : ℝ) ^ (4 * d + 1) + 1)) := by
  refine ae_count hX (fun J => ?_) (fun J => by positivity) ?_
  · have h1 : Measurable fun z : Mink d => U.v z.t := U.v_continuous.measurable.comp measurable_mt
    exact (measurableSet_le h1 measurable_const).inter (measurableSet_le measurable_mx.norm measurable_const)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_big P)] with J hB
    have hJ : (0 : ℝ) < J := by linarith [hB.J2]
    obtain ⟨T, hT⟩ := U.exists_level (J + P.c₂)
    have h1 : U.η₁ ≤ T := by
      refine U.v_strictMono.le_iff_le.1 ?_
      have h2 := hB.logJ
      have h3 := Real.log_nonneg (by linarith [hB.J2] : (1 : ℝ) ≤ J)
      have := le_abs_self (U.v U.η₁); have := P.hc
      rw [hT]; linarith
    have e : BoxJ P J = {z : Mink d | z.t ≤ T ∧ z.x ∈ Metric.closedBall 0 ((J : ℝ) ^ 4)} := by
      ext z
      have h2 : U.v z.t ≤ J + P.c₂ ↔ z.t ≤ T := by rw [← hT]; exact U.v_strictMono.le_iff_le
      simp only [BoxJ, mem_ofPred_eq, h2, mem_closedBall_zero_iff]
    rw [e, U.vol T h1 _ measurableSet_closedBall, hT, ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    refine (mul_le_mul_right hB.volE _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← pow_mul, ← pow_succ]; linarith

end UniverseBirth
