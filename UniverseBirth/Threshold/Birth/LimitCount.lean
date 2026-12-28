/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.LowCeilingAverage
public import UniverseBirth.NoFirstEvent.Sparse
public import UniverseBirth.Threshold.Outline
public import UniverseBirth.Threshold.RegularBasics
public import UniverseBirth.Volume.OneBox

/-!
# The limit for Theorem B (1), second part: numbers of events in fixed regions

The number of events in a region of mean at most `b J` is at most `4 b J + c e^J` for large `J`.
The two regions are the early events in the cone `‖x‖ + t < J⁴/2` (volume polynomial in `J`) and the
events under the ceiling at distance at least `ρ` (volume at most `δ e^J` for a suitable `ρ`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth.Born

section poisson

/-- A Poisson variable is rarely more than four times its mean. -/
lemma poisson_many (r : ℝ≥0) {K : ℝ} (hK : 4 * (r : ℝ) ≤ K) :
    poissonMeasure r {n : ℕ | K ≤ n} ≤ ENNReal.ofReal (Real.exp (-(K / 2))) := by
  have hs : HasSum (fun n : ℕ => Real.exp (-r - K) * ((Real.exp 1 * r) ^ n / (n.factorial : ℝ)))
      (Real.exp (-r - K) * Real.exp (Real.exp 1 * r)) := by
    refine HasSum.mul_left _ ?_
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h1 : poissonMeasure r {n : ℕ | K ≤ n} ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r - K) * ((Real.exp 1 * r) ^ n / (n.factorial : ℝ))) := by
    rw [poissonMeasure, Measure.sum_apply _ .of_discrete]
    refine tsum_le_tsum fun n => ?_
    rw [_root_.smul_apply, Measure.dirac_apply, smul_eq_mul]
    by_cases hn : K ≤ n
    · rw [indicator_of_mem (show n ∈ {n : ℕ | K ≤ n} from hn), Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Real.exp (-r - K) * ((Real.exp 1 * r) ^ n / (n.factorial : ℝ)) =
          Real.exp (n - K) * (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add,
          Real.exp_add]
        ring
      rw [h2]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by linarith))
    · rw [indicator_of_notMem (show n ∉ {n : ℕ | K ≤ n} from hn), mul_zero]; exact zero_le
  refine h1.trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 := Real.exp_one_lt_d9
  have h4 : (0 : ℝ) ≤ r := r.2
  nlinarith

variable {M : Type*} [MeasurableSpace M] {m : Measure M} {Ω : Type*} [MeasurableSpace Ω]
  {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set M}

lemma prob_many (hX : IsPoissonProcess m Pr X) {A : Set M} (hA : MeasurableSet A) {b K : ℝ}
    (hb : 0 ≤ b) (h : m A ≤ ENNReal.ofReal b) (hK : 4 * b ≤ K) :
    Pr {ω | K ≤ ((X ω ∩ A).ncard : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(K / 2))) := by
  have hf : m A < ∞ := h.trans_lt ENNReal.ofReal_lt_top
  have h1 : ((m A).toNNReal : ℝ) ≤ b := ENNReal.toReal_le_of_le_ofReal hb h
  refine le_trans (le_of_eq ?_) (poisson_many (m A).toNNReal (K := K) (by linarith))
  rw [← map_ncard hX hA hf, Measure.map_apply (measurable_ncard hX hA) .of_discrete]
  rfl

/-- **The number of events in given regions.** -/
lemma ae_count (hX : IsPoissonProcess m Pr X) {B : ℕ → Set M} {b : ℕ → ℝ}
    (hB : ∀ J, MeasurableSet (B J)) (hb : ∀ J, 0 ≤ b J) (hm : ∀ J, m (B J) ≤ ENNReal.ofReal (b J))
    {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂Pr, ∀ᶠ J : ℕ in atTop, (X ω ∩ B J).Finite ∧
      ((X ω ∩ B J).ncard : ℝ) ≤ 4 * b J + c * Real.exp J := by
  have h1 : ∀ᵐ ω ∂Pr, ∀ J, (X ω ∩ B J).Finite :=
    ae_all_iff.2 fun J => hX.ae_finite (hB J) ((hm J).trans_lt ENNReal.ofReal_lt_top)
  have hs : Summable fun J : ℕ => Real.exp ((J : ℝ) * (-(c / 2))) :=
    Real.summable_exp_nat_mul_iff.2 (by linarith)
  have h2 : ∑' J, Pr {ω | 4 * b J + c * Real.exp J ≤ ((X ω ∩ B J).ncard : ℝ)} ≠ ∞ := by
    refine ((tsum_le_tsum fun J => ?_).trans_lt hs.tsum_ofReal_lt_top).ne
    have h3 : 0 < c * Real.exp J := by positivity
    refine (prob_many hX (hB J) (hb J) (hm J) (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h4 := Real.add_one_le_exp (J : ℝ)
    have h5 := hb J
    nlinarith
  filter_upwards [h1, ae_eventually_notMem h2] with ω h3 h4
  filter_upwards [h4] with J h5
  exact ⟨h3 J, (not_le.1 h5).le⟩

omit [MeasurableSpace M] in
lemma card_le_ncard {S R : Set M} (F : Finset S) (hF : ∀ z ∈ F, (z : M) ∈ R) (h : (S ∩ R).Finite) :
    F.card ≤ (S ∩ R).ncard := by
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun z hz => ?_) h
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hz)
  exact ⟨y.2, hF y hy⟩

end poisson

variable {d : ℕ}

/-- The event at the time `s` and the position `y`. -/
def pt (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : Mink d := (s, y)

/-- The cone `‖x‖ + t < T` is in the past of `(T, 0)`. -/
lemma le_apex {T : ℝ} {z : Mink d} (h : ‖z.x‖ + z.t ≤ T) : z ≤ pt T 0 := by
  change ‖0 - z.x‖ ≤ T - z.t
  rw [zero_sub, norm_neg]; linarith

lemma sum_le_of_le {z z' : Mink d} (h : z ≤ z') : ‖z.x‖ + z.t ≤ ‖z'.x‖ + z'.t := by
  have h1 : ‖z'.x - z.x‖ ≤ z'.t - z.t := h
  have h2 := norm_sub_norm_le z.x z'.x
  rw [norm_sub_rev] at h2
  linarith

lemma measurableSet_Iic_mink (q : Mink d) : MeasurableSet (Iic q) :=
  (isClosed_le (f := fun z : Mink d => ‖q.x - z.x‖) (g := fun z => q.t - z.t)
    ((continuous_const.sub Mink.continuous_x).norm) (continuous_const.sub Mink.continuous_t)).measurableSet

variable (U : Reg d)

lemma measure_Iic_shift (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    U.μ (Iic (pt s y)) = U.μ (Iic (pt s 0)) := by
  rw [← U.trans y _ (measurableSet_Iic_mink _)]
  congr 1
  ext z
  change ‖y - (z.x + y)‖ ≤ s - z.t ↔ ‖0 - z.x‖ ≤ s - z.t
  rw [show y - (z.x + y) = 0 - z.x by abel]

/-- Almost surely the points in the past of every event are finitely many. -/
lemma ae_finite_past {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, (X ω).Countable ∧ ∀ T : ℝ, (X ω ∩ {z | ‖z.x‖ + z.t ≤ T}).Finite := by
  have h1 : ∀ᵐ ω ∂Pr, ∀ n : ℕ, (X ω ∩ Iic (pt (n : ℝ) (0 : EuclideanSpace ℝ (Fin d)))).Finite :=
    ae_all_iff.2 fun n => hX.ae_finite (measurableSet_Iic_mink _) (U.past _)
  filter_upwards [h1] with ω h2
  have h3 : ∀ T : ℝ, (X ω ∩ {z | ‖z.x‖ + z.t ≤ T}).Finite := fun T => by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    exact (h2 n).subset fun z hz => ⟨hz.1, le_apex (le_trans hz.2 hn)⟩
  refine ⟨(countable_iUnion fun n : ℕ => (h2 n).countable).mono fun z hz => ?_, h3⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (‖z.x‖ + z.t)
  exact mem_iUnion.2 ⟨n, hz, le_apex hn⟩

/-! ### Early events -/

/-- The early events in the cone. -/
def early (T : ℝ) : Set (Mink d) := {z | z.t ≤ U.η₁ ∧ ‖z.x‖ + z.t ≤ T}

lemma measurableSet_early (T : ℝ) : MeasurableSet (early U T) :=
  (measurable_mt measurableSet_Iic).inter ((measurable_mx.norm.add measurable_mt) measurableSet_Iic)

/-- The early events in the cone are in finitely many translated pasts. -/
lemma early_subset {T : ℝ} {m : ℕ} (hm : T - U.η₁ + 1 ≤ m) (hm1 : 1 ≤ m) :
    early U T ⊆ ⋃ j ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m : ℤ)) m,
      Iic (pt (U.η₁ + d) (WithLp.toLp 2 fun i => (j i : ℝ))) := by
  rintro z ⟨h1, h2⟩
  set L := max (T - U.η₁) 0 with hL
  have hLm : L + 1 ≤ m := by
    rcases max_choice (T - U.η₁) 0 with h | h
    · rw [hL, h]; exact hm
    · rw [hL, h, zero_add]; exact_mod_cast hm1
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLT : T - U.η₁ ≤ L := le_max_left _ _
  obtain ⟨y, hy1, hy2⟩ : ∃ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ L ∧ ‖y - z.x‖ ≤ U.η₁ - z.t := by
    rcases le_total ‖z.x‖ L with h | h
    · exact ⟨z.x, h, by rw [sub_self, norm_zero]; linarith⟩
    · rcases (norm_nonneg z.x).eq_or_lt with h0 | h0
      · exact ⟨z.x, by rw [← h0]; exact hL0, by rw [sub_self, norm_zero]; linarith⟩
      refine ⟨(L / ‖z.x‖) • z.x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
      · have h3 : (L / ‖z.x‖) • z.x - z.x = -((1 - L / ‖z.x‖) • z.x) := by
          rw [sub_smul, one_smul]; abel
        have h4 : L / ‖z.x‖ ≤ 1 := (div_le_one h0).2 h
        rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
          div_mul_cancel₀ _ h0.ne']
        linarith
  refine mem_iUnion₂.2 ⟨fun i => ⌊y i⌋, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · have h3 : |y i| ≤ L := (PiLp.norm_apply_le y i).trans hy1
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast; linarith), ?_⟩
    have h6 : (⌊y i⌋ : ℝ) ≤ m := (Int.floor_le _).trans (by linarith)
    exact_mod_cast h6
  · change ‖WithLp.toLp 2 (fun i => ((⌊y i⌋ : ℤ) : ℝ)) - z.x‖ ≤ U.η₁ + d - z.t
    have h3 : ‖WithLp.toLp 2 (fun i => ((⌊y i⌋ : ℤ) : ℝ)) - y‖ ≤ d * 1 := by
      refine norm_le_of_coord fun i => ?_
      change |((⌊y i⌋ : ℤ) : ℝ) - y i| ≤ 1
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]
    have h4 := norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 (fun i => ((⌊y i⌋ : ℤ) : ℝ))) y z.x
    linarith

/-- The mean number of early events in the cone of size `J⁴/2` is at most this polynomial. -/
noncomputable def earlyBound (J : ℕ) : ℝ :=
  ((2 * (J ^ 4 + (⌈|U.η₁|⌉₊ + 1)) + 1) ^ d : ℕ) * (U.μ (Iic (pt (U.η₁ + d) (0 : EuclideanSpace ℝ (Fin d))))).toReal

lemma earlyBound_nonneg (J : ℕ) : 0 ≤ earlyBound U J := by unfold earlyBound; positivity

lemma measure_early (J : ℕ) :
    U.μ (early U ((J : ℝ) ^ 4 / 2)) ≤ ENNReal.ofReal (earlyBound U J) := by
  set m := J ^ 4 + (⌈|U.η₁|⌉₊ + 1) with hm
  have h1 : (J : ℝ) ^ 4 / 2 - U.η₁ + 1 ≤ m := by
    have h2 := Nat.le_ceil |U.η₁|
    have h3 := neg_le_abs U.η₁
    have h4 : (0 : ℝ) ≤ (J : ℝ) ^ 4 := by positivity
    rw [hm]; push_cast; linarith
  refine (measure_mono (early_subset U h1 (by omega))).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [measure_Iic_shift]
  rw [Finset.sum_const, Fintype.card_piFinset_const, Int.card_Icc, nsmul_eq_mul, earlyBound,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (U.past _).ne]
  refine le_of_eq ?_
  congr 3
  omega

lemma eventually_earlyBound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, 4 * earlyBound U J ≤ δ * Real.exp J := by
  set a := ⌈|U.η₁|⌉₊ + 1 with ha
  set V := (U.μ (Iic (pt (U.η₁ + d) (0 : EuclideanSpace ℝ (Fin d))))).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have h1 := (isLittleO_pow_exp_pos_mul_atTop (k := 4 * d) one_pos).bound
    (show 0 < δ / (4 * (((2 * (1 + a) + 1) ^ d : ℕ) * V + 1)) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with J h2 h3
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at h2
  have h4 : (2 * (J ^ 4 + a) + 1) ^ d ≤ (2 * (1 + a) + 1) ^ d * J ^ (4 * d) := by
    rw [pow_mul, ← mul_pow]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ J ^ 4 := Nat.one_le_pow _ _ h3
    nlinarith
  have h5 : ((2 * (J ^ 4 + a) + 1) ^ d : ℕ) ≤ (((2 * (1 + a) + 1) ^ d : ℕ) : ℝ) * (J : ℝ) ^ (4 * d) := by
    exact_mod_cast h4
  set Q := (((2 * (1 + a) + 1) ^ d : ℕ) : ℝ)
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hJ : 0 ≤ (J : ℝ) ^ (4 * d) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
  have h6 : earlyBound U J ≤ Q * (J : ℝ) ^ (4 * d) * V := mul_le_mul_of_nonneg_right h5 hV0
  nlinarith

/-! ### Events under the ceiling -/

/-- The late events under a height which decreases with the distance, at distance at least `ρ`. -/
def under (S : ℝ) (ρ J : ℕ) : Set (Mink d) :=
  {z | U.η₁ ≤ z.t ∧ (ρ : ℝ) ≤ ‖z.x‖ ∧ U.v z.t ≤ J + 1 + S - (d + 1) * Real.log (1 + ‖z.x‖ ^ 2)}

lemma measurableSet_under (S : ℝ) (ρ J : ℕ) : MeasurableSet (under U S ρ J) := by
  have h1 : MeasurableSet {z : Mink d | U.η₁ ≤ z.t} := measurableSet_le measurable_const measurable_mt
  have h2 : MeasurableSet {z : Mink d | (ρ : ℝ) ≤ ‖z.x‖} :=
    measurableSet_le measurable_const measurable_mx.norm
  have h3 : MeasurableSet {z : Mink d |
      U.v z.t ≤ J + 1 + S - (d + 1) * Real.log (1 + ‖z.x‖ ^ 2)} :=
    measurableSet_le (U.v_continuous.measurable.comp measurable_mt)
      (measurable_const.sub (measurable_const.mul
        (Real.measurable_log.comp (measurable_const.add (measurable_mx.norm.pow_const 2)))))
  exact h1.inter (h2.inter h3)

lemma measure_flat (h : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    U.μ {z | U.η₁ ≤ z.t ∧ U.v z.t ≤ h ∧ ‖z.x‖ ≤ r} ≤ ENNReal.ofReal
      (Real.exp h * (r ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)) := by
  by_cases hh : U.v U.η₁ ≤ h
  · have h1 : {z : Mink d | U.η₁ ≤ z.t ∧ U.v z.t ≤ h ∧ ‖z.x‖ ≤ r} ⊆
        {z | z.t ≤ U.time h ∧ z.x ∈ Metric.closedBall 0 r} := fun z hz =>
      ⟨U.le_time_iff.2 hz.2.1, mem_closedBall_zero_iff.2 hz.2.2⟩
    refine (measure_mono h1).trans (le_of_eq ?_)
    rw [U.vol _ (U.le_time_iff.2 hh) _ measurableSet_closedBall, U.v_time,
      Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  · have h1 : {z : Mink d | U.η₁ ≤ z.t ∧ U.v z.t ≤ h ∧ ‖z.x‖ ≤ r} = ∅ :=
      eq_empty_of_forall_notMem fun z hz => hh ((U.v_strictMono.monotone hz.1).trans hz.2.1)
    rw [h1, measure_empty]; exact zero_le

lemma shell_real (S κ : ℝ) (hκ : 0 ≤ κ) (J j : ℕ) :
    Real.exp (J + 1 + S - (d + 1) * Real.log (1 + (j : ℝ) ^ 2)) * (((j : ℝ) + 1) ^ d * κ) ≤
      Real.exp J * (Real.exp (1 + S) * 2 ^ (d + 1) * κ) * (1 / ((j : ℝ) + 1) ^ 2) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : Real.exp (J + 1 + S - (d + 1) * Real.log (1 + (j : ℝ) ^ 2)) =
      Real.exp J * Real.exp (1 + S) * ((1 + (j : ℝ) ^ 2) ^ (d + 1))⁻¹ := by
    have h2 : (1 + (j : ℝ) ^ 2) ^ (d + 1) = Real.exp ((d + 1) * Real.log (1 + (j : ℝ) ^ 2)) := by
      rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; rfl, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    rw [h2, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have h3 : ((1 + (j : ℝ) ^ 2) ^ (d + 1))⁻¹ * ((j : ℝ) + 1) ^ d ≤ 2 ^ (d + 1) * (1 / ((j : ℝ) + 1) ^ 2) := by
    rw [inv_mul_eq_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((j : ℝ) + 1) ^ d * ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ d * (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ d) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      _ = (((j : ℝ) + 1) ^ 2) ^ (d + 1) := by rw [← pow_mul]; ring
      _ ≤ (2 * (1 + (j : ℝ) ^ 2)) ^ (d + 1) := by
          gcongr; nlinarith [sq_nonneg ((j : ℝ) - 1)]
      _ = _ := mul_pow _ _ _
  rw [h1]
  calc _ = Real.exp J * Real.exp (1 + S) * κ * (((1 + (j : ℝ) ^ 2) ^ (d + 1))⁻¹ * ((j : ℝ) + 1) ^ d) := by
        ring
    _ ≤ Real.exp J * Real.exp (1 + S) * κ * (2 ^ (d + 1) * (1 / ((j : ℝ) + 1) ^ 2)) := by gcongr
    _ = _ := by ring

/-- **Few events are far from the center under the ceiling.** -/
lemma measure_under (S : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℕ, ∀ J : ℕ, U.μ (under U S ρ J) ≤ ENNReal.ofReal (δ * Real.exp J) := by
  set κ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hκ : 0 ≤ κ := ENNReal.toReal_nonneg
  set a := Real.exp (1 + S) * 2 ^ (d + 1) * κ
  have ha : 0 ≤ a := by positivity
  let f : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) ^ 2
  have hf : Summable f := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
    simpa [f] using this
  have h1 : Tendsto (fun i => a * ∑' k, f (k + i)) atTop (𝓝 (a * 0)) :=
    (tendsto_sum_nat_add f).const_mul a
  rw [mul_zero] at h1
  obtain ⟨ρ, hρ⟩ := (h1.eventually (gt_mem_nhds hδ)).exists
  refine ⟨ρ, fun J => ?_⟩
  have h2 : under U S ρ J ⊆ ⋃ k : ℕ, {z | U.η₁ ≤ z.t ∧
      U.v z.t ≤ J + 1 + S - (d + 1) * Real.log (1 + ((k + ρ : ℕ) : ℝ) ^ 2) ∧
        ‖z.x‖ ≤ ((k + ρ : ℕ) : ℝ) + 1} := by
    rintro z ⟨h3, h4, h5⟩
    have h6 : ρ ≤ ⌊‖z.x‖⌋₊ := Nat.le_floor h4
    refine mem_iUnion.2 ⟨⌊‖z.x‖⌋₊ - ρ, h3, h5.trans ?_, ?_⟩
    · rw [Nat.sub_add_cancel h6]
      have h7 := Nat.floor_le (norm_nonneg z.x)
      gcongr
    · rw [Nat.sub_add_cancel h6]; exact (Nat.lt_floor_add_one _).le
  have hs : Summable fun k => Real.exp J * a * f (k + ρ) :=
    ((summable_nat_add_iff ρ).2 hf).mul_left _
  refine (measure_mono h2).trans ((measure_iUnion_le _).trans ?_)
  refine (tsum_le_tsum fun k => (measure_flat U _ (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (shell_real S κ hκ J (k + ρ)))).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.exp_pos (J : ℝ)
  nlinarith

end UniverseBirth.Born
