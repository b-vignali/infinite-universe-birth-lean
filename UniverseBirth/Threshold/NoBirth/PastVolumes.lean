/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.LightConeCount

/-!
# Theorem B (1), departure: volumes of pasts

At the level `k` space is cut into cells of mesh `len k / q`, small enough for the past of an event
of level at least `k + 1` to contain the column over its cell up to the level `k`. Almost surely, for
large `k`, all these columns near the center have at least half of the expected number of events.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace RDep

variable {d : ℕ}

/-! ### Cells of a given mesh -/

/-- The cell of mesh `h` with the index `j`. -/
def cell (h : ℝ) (j : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, ⌊y i / h⌋ = j i}

/-- The column over a cell, up to the time `s`. -/
def column (s h : ℝ) (j : Fin d → ℤ) : Set (Mink d) := {z | z.t ≤ s ∧ z.x ∈ cell h j}

lemma cell_eq {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) : cell h j =
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (univ.pi fun i => Ico ((j i : ℝ) * h) ((j i + 1) * h)) := by
  ext y
  simp only [mem_preimage, mem_univ_pi, mem_Ico]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
  rfl

lemma measurableSet_cell {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) : MeasurableSet (cell h j) := by
  rw [cell_eq hh]
  exact (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi fun i => measurableSet_Ico)

lemma volume_cell {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) :
    volume (cell h j) = ENNReal.ofReal (h ^ d) := by
  rw [cell_eq hh, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).measure_preimage_equiv, Real.volume_pi_Ico, ENNReal.ofReal_pow hh.le]
  have : ∀ i, ((j i : ℝ) + 1) * h - j i * h = h := fun i => by ring
  simp [this]

lemma measurableSet_column (s : ℝ) {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) :
    MeasurableSet (column s h j) :=
  (Mink.continuous_t.measurable measurableSet_Iic).inter
    (Mink.continuous_x.measurable (measurableSet_cell hh j))

lemma abs_sub_lt_of_cell {h : ℝ} (hh : 0 < h) {j : Fin d → ℤ} {y z : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ cell h j) (hz : z ∈ cell h j) (i : Fin d) : |y i - z i| < h := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor ((hy i).trans (hz i).symm)
  rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at h1
  exact h1

lemma norm_sub_le_of_cell {h : ℝ} (hh : 0 < h) {j : Fin d → ℤ} {y z : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ cell h j) (hz : z ∈ cell h j) : ‖y - z‖ ≤ √d * h := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖(y - z) i‖ ^ 2 ≤ ∑ _i : Fin d, h ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := (abs_sub_lt_of_cell hh hy hz i).le
        change ‖y i - z i‖ ^ 2 ≤ h ^ 2
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (√d * h) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; simp

lemma column_subset_Iic {h : ℝ} (hh : 0 < h) {j : Fin d → ℤ} {s : ℝ} {z : Mink d}
    (hz : z.x ∈ cell h j) (hs : s + √d * h ≤ z.t) : column s h j ⊆ Iic z := by
  rintro w ⟨h1, h2⟩
  change ‖z.x - w.x‖ ≤ z.t - w.t
  have := norm_sub_le_of_cell hh hz h2
  linarith

/-- The cells with an index at most `R`. -/
def cells (d R : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

lemma card_cells (R : ℕ) : (cells d R).card = (2 * R + 1) ^ d := by
  rw [cells, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1; omega

lemma mem_cells {h : ℝ} (hh : 0 < h) {R : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ / h ≤ R) :
    (fun i => ⌊y i / h⌋) ∈ cells d R := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 : |y i / h| ≤ R := by
    rw [abs_div, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right (PiLp.norm_apply_le y i) hh.le).trans hy
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  refine ⟨Int.le_floor.2 (by push_cast; exact h2), ?_⟩
  exact_mod_cast (Int.floor_le (y i / h)).trans h3

/-! ### The function `ℓ` -/

variable (U : Reg d)

/-- The factor by which `ℓ` can change when the level doubles. -/
noncomputable def kap : ℝ := Real.exp (|U.C₀| * Real.log 2)

/-- The number of cells in a length `ℓ`. -/
noncomputable def q : ℝ := kap U * (√d + 1)

/-- The mesh at the level `k`. -/
noncomputable def mesh (k : ℝ) : ℝ := U.len k / q U

lemma one_le_kap : 1 ≤ kap U :=
  Real.one_le_exp (mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num)))

lemma one_le_q : 1 ≤ q U := by
  have h1 := one_le_kap U
  have h2 := Real.sqrt_nonneg (d : ℝ)
  rw [q]; nlinarith

lemma mesh_pos (k : ℝ) : 0 < mesh U k := div_pos (U.len_pos k) (one_pos.trans_le (one_le_q U))

lemma mesh_le (k : ℝ) : mesh U k ≤ U.len k := div_le_self (U.len_pos k).le (one_le_q U)

lemma one_le_start : 1 ≤ U.v U.η₁ := U.one_le_v

/-- Regularity with a nonnegative constant. -/
lemma regular_abs {s s' : ℝ} (hs : U.v U.η₁ ≤ s) (h : s ≤ s') :
    |Real.log (U.len s') - Real.log (U.len s)| ≤ |U.C₀| * (Real.log s' - Real.log s) := by
  refine (U.len_regular hs h).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ?_)
  exact sub_nonneg.2 (Real.log_le_log (by linarith [one_le_start U]) h)

/-- The time needed to go from the level `k` to the level `k + 1`. -/
lemma elapsed {k : ℝ} (hk : U.v U.η₁ ≤ k) : U.len k / kap U ≤ U.time (k + 1) - U.time k := by
  have hk1 := (one_le_start U).trans hk
  have hK := one_pos.trans_le (one_le_kap U)
  have hle : U.time k ≤ U.time (k + 1) := U.time_strictMono.monotone (by linarith)
  have hg := U.g_pos (U.time k)
  have h1 : ∀ η ∈ Icc (U.time k) (U.time (k + 1)), deriv U.v η ≤ kap U * U.g (U.time k) := by
    rintro η ⟨h2, h3⟩
    rw [(U.deriv_v η).deriv]
    have h4 := U.time_le_iff.1 h2
    have h5 := U.le_time_iff.1 h3
    have h6 := regular_abs U hk h4
    rw [Reg.len, Reg.len, U.time_v, one_div, one_div, Real.log_inv, Real.log_inv] at h6
    have h7 : Real.log (U.v η) - Real.log k ≤ Real.log 2 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]; linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (abs_nonneg U.C₀)
    rw [← Real.log_le_log_iff (U.g_pos η) (by positivity), Real.log_mul hK.ne' hg.ne', kap,
      Real.log_exp]
    linarith [(abs_le.1 h6).1]
  have h2 := (convex_Icc (U.time k) (U.time (k + 1))).image_sub_le_mul_sub_of_deriv_le
    U.v_continuous.continuousOn (fun x _ => (U.deriv_v x).differentiableAt.differentiableWithinAt)
    (fun x hx => h1 x (interior_subset hx)) _ (left_mem_Icc.2 hle) _ (right_mem_Icc.2 hle) hle
  rw [U.v_time, U.v_time] at h2
  rw [Reg.len, div_div, div_le_iff₀ (by positivity)]
  linarith

lemma sqrt_mul_mesh_le (k : ℝ) : √d * mesh U k ≤ U.len k / kap U := by
  have hK := one_pos.trans_le (one_le_kap U)
  have hl := U.len_pos k
  have h2 := Real.sqrt_nonneg (d : ℝ)
  rw [mesh, q, ← div_div, mul_div_assoc']
  rw [div_le_iff₀ (by positivity)]
  have : 0 < U.len k / kap U := by positivity
  nlinarith

/-- `ℓ` is at least a negative power of the level, so it is more than any exponential. -/
lemma eventually_mesh {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s : ℝ in atTop, Real.exp (-(ε * s)) ≤ mesh U s := by
  set c := |U.C₀|
  have hc : 0 ≤ c := abs_nonneg _
  have hq := one_pos.trans_le (one_le_q U)
  set s₁ := U.v U.η₁
  have h1 := Real.isLittleO_log_id_atTop.def (show 0 < ε / (2 * (c + 1)) by positivity)
  filter_upwards [h1, eventually_ge_atTop s₁, eventually_ge_atTop 1,
    eventually_ge_atTop (2 * (Real.log (q U) - Real.log (U.len s₁)) / ε)] with s h1 h2 h3 h4
  have h0 := Real.log_nonneg h3
  rw [Real.norm_of_nonneg h0, id, Real.norm_of_nonneg (by linarith),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ hε] at h4
  have h5 := (abs_le.1 (regular_abs U le_rfl h2)).1
  have h6 := Real.log_nonneg (one_le_start U)
  rw [← Real.le_log_iff_exp_le (mesh_pos U s), mesh, Real.log_div (U.len_pos s).ne' hq.ne']
  have h7 : c * (Real.log s - Real.log s₁) ≤ c * Real.log s :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  nlinarith

/-- The volume of a column up to the level `k`. -/
noncomputable def mass (k : ℝ) : ℝ := Real.exp k * mesh U k ^ d

lemma measure_column {k : ℝ} (hk : U.v U.η₁ ≤ k) (j : Fin d → ℤ) :
    U.μ (column (U.time k) (mesh U k) j) = ENNReal.ofReal (mass U k) := by
  have h := U.vol _ (U.le_time_iff.2 hk) _ (measurableSet_cell (mesh_pos U k) j)
  rw [volume_cell (mesh_pos U k), U.v_time, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  exact h

lemma eventually_mass : ∀ᶠ s : ℝ in atTop, Real.exp (9 / 10 * s) ≤ mass U s := by
  have hd : (0 : ℝ) < 10 * (d + 1) := by positivity
  filter_upwards [eventually_mesh U (show 0 < 1 / (10 * ((d : ℝ) + 1)) by positivity),
    eventually_ge_atTop 0] with s h1 h2
  have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 d
  rw [← Real.exp_nat_mul] at h3
  have h4 : -(s / 10) ≤ d * -(1 / (10 * ((d : ℝ) + 1)) * s) := by
    have : (d : ℝ) / (d + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h5 : d * -(1 / (10 * ((d : ℝ) + 1)) * s) = -(d / (d + 1) * (s / 10)) := by field_simp
    rw [h5]
    exact neg_le_neg (mul_le_of_le_one_left (by linarith) this)
  calc Real.exp (9 / 10 * s) = Real.exp s * Real.exp (-(s / 10)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 h4).trans h3) (Real.exp_pos _).le

/-! ### Enough events in the columns -/

/-- The largest index of the cells considered at the level `k`. -/
noncomputable def radius (k : ℝ) : ℕ := ⌈(2 * (k + 2)) ^ 4 / mesh U k⌉₊

lemma eventually_card : ∀ᶠ s : ℝ in atTop, ((cells d (radius U s)).card : ℝ) ≤ Real.exp s := by
  set ε : ℝ := 1 / (4 * (d + 1)) with hεd
  have hε : 0 < ε := by positivity
  have h1 := (isLittleO_pow_exp_pos_mul_atTop 4 hε).def (show (0 : ℝ) < 1 / 81 by norm_num)
  filter_upwards [h1, eventually_mesh U hε, eventually_ge_atTop 4,
    eventually_ge_atTop (2 / ε)] with s h1 h2 h3 h4
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  rw [div_le_iff₀ hε] at h4
  set y := Real.exp (ε * s)
  have hy : 3 ≤ y := by linarith [Real.add_one_le_exp (ε * s)]
  have hm := mesh_pos U s
  have h5 : (2 * (s + 2)) ^ 4 ≤ y := by
    have := pow_le_pow_left₀ (by linarith) (show 2 * (s + 2) ≤ 3 * s by linarith) 4
    rw [mul_pow] at this; linarith
  have h6 : (2 * (s + 2)) ^ 4 / mesh U s ≤ y * y := by
    rw [div_le_iff₀ hm]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at h2
    have : y * 1 ≤ y * (mesh U s * y) := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have h7 : (radius U s : ℝ) ≤ y * y + 1 := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have h8 : 2 * (radius U s : ℝ) + 1 ≤ y ^ 4 := by nlinarith [mul_self_nonneg (y * y - 3)]
  rw [card_cells]
  push_cast
  calc (2 * (radius U s : ℝ) + 1) ^ d ≤ (y ^ 4) ^ d := pow_le_pow_left₀ (by positivity) h8 d
    _ = Real.exp (d / (d + 1) * s) := by
      rw [← pow_mul, ← Real.exp_nat_mul, hεd]; congr 1; push_cast; field_simp
    _ ≤ Real.exp s := Real.exp_le_exp.2 (mul_le_of_le_one_left (by linarith)
        ((div_le_one (by positivity)).2 (by linarith)))

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (Mink d)}

/-- Some column at the level `k` has at most half of the expected number of events. -/
def poor (X : Ω → Set (Mink d)) (k : ℕ) : Set Ω :=
  {ω | ∃ j ∈ cells d (radius U k),
    (X ω ∩ column (U.time k) (mesh U k) j).encard ≤ ⌊mass U k / 2⌋₊}

/-- **Enough events in all the columns near the center**, almost surely, at large levels. -/
lemma ae_not_poor (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∀ᶠ k : ℕ in atTop, ω ∉ poor U X k := by
  have hs : Summable fun k : ℕ => Real.exp (-(k : ℝ)) := Real.summable_exp_neg_nat
  refine ae_eventually_not hs ?_
  have h1 := (isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 9 / 10 by norm_num)).def
    (show (0 : ℝ) < 1 / 16 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
    tendsto_natCast_atTop_atTop.eventually (eventually_mass U),
    tendsto_natCast_atTop_atTop.eventually (eventually_card U),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (U.v U.η₁))] with k h1 h2 h3 h4
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, pow_one] at h1
  have hm : 0 < mass U k := (Real.exp_pos _).trans_le h2
  have h5 : poor U X k ⊆ ⋃ j ∈ cells d (radius U k),
      {ω | (X ω ∩ column (U.time k) (mesh U k) j).encard ≤ ⌊mass U k / 2⌋₊} := by
    rintro ω ⟨j, hj, h⟩
    exact mem_iUnion₂.2 ⟨j, hj, h⟩
  have h6 : ∀ j ∈ cells d (radius U k),
      Pr {ω | (X ω ∩ column (U.time k) (mesh U k) j).encard ≤ ⌊mass U k / 2⌋₊}
        ≤ ENNReal.ofReal (Real.exp (-(2 * k))) := by
    intro j _
    have h7 := measure_column U h4 j
    have h8 : (U.μ (column (U.time k) (mesh U k) j)).toReal = mass U k := by
      rw [h7, ENNReal.toReal_ofReal hm.le]
    refine (prob_few hX (measurableSet_column _ (mesh_pos U k) j) (h7 ▸ ENNReal.ofReal_lt_top)
      ?_).trans ?_
    · rw [h8]
      have := Nat.floor_le (show 0 ≤ mass U k / 2 by positivity)
      linarith
    · rw [h8]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  refine (measure_mono h5).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum h6).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

end RDep

end UniverseBirth
