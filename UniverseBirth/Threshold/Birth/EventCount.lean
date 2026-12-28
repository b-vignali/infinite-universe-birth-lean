/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Sparse
public import UniverseBirth.OneStep.ConstantsPreliminaries
public import UniverseBirth.Threshold.RegularBasics

/-!
# Numbers of events in the regions of the descent for existence
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth.Near

/-! ### Borel–Cantelli -/

lemma ev_exp_big (q : ℕ) : ∀ᶠ x : ℝ in atTop, x ^ q ≤ Real.exp x := by
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop (k := q) one_pos).bound zero_lt_one, eventually_ge_atTop 0] with x hx h0
  rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    one_mul, one_mul] at hx

lemma ae_ev_not {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {E : ℕ → Set Ω} {b : ℕ → ℝ}
    (hb : Summable b) (h : ∀ᶠ J in atTop, Pr (E J) ≤ ENNReal.ofReal (b J)) :
    ∀ᵐ ω ∂Pr, ∀ᶠ J in atTop, ω ∉ E J := by
  classical
  obtain ⟨J₀, h₀⟩ := eventually_atTop.1 h
  let G : ℕ → Set Ω := fun J => if J₀ ≤ J then E J else ∅
  have hG : ∀ J, Pr (G J) ≤ ENNReal.ofReal (b J) := fun J => by
    by_cases hJ : J₀ ≤ J
    · simp only [G, ite_eq_left hJ]; exact h₀ J hJ
    · simp only [G, ite_eq_right hJ, measure_empty]; exact zero_le
  have hs : ∑' J, Pr (G J) ≠ ∞ := ((tsum_le_tsum hG).trans_lt hb.tsum_ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω, eventually_ge_atTop J₀] with J h1 h2 h3
  refine h1 ?_
  simp only [G, ite_eq_left h2]; exact h3

/-- The number of events in given regions. -/
lemma ae_count {M : Type*} [MeasurableSpace M] {m : Measure M} {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set M} (hX : IsPoissonProcess m Pr X)
    {B : ℕ → Set M} {b : ℕ → ℝ} (hB : ∀ J, MeasurableSet (B J)) (hb : ∀ᶠ J in atTop, 0 < b J)
    (hm : ∀ᶠ J in atTop, m (B J) ≤ ENNReal.ofReal (b J)) :
    ∀ᵐ ω ∂Pr, ∀ᶠ J : ℕ in atTop, (X ω ∩ B J).Finite ∧ ((X ω ∩ B J).ncard : ℝ) ≤ (J : ℝ) ^ 2 * b J := by
  obtain ⟨J₀, h₀⟩ := eventually_atTop.1 ((hm.and hb).and (eventually_ge_atTop 1))
  have h1 : ∀ᵐ ω ∂Pr, ∀ J, J₀ ≤ J → (X ω ∩ B J).Finite := by
    rw [ae_all_iff]; intro J
    by_cases hJ : J₀ ≤ J
    · filter_upwards [hX.ae_finite (hB J) ((h₀ J hJ).1.1.trans_lt ENNReal.ofReal_lt_top)] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hJ
  have hs : Summable fun J : ℕ => ((J : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.2 (by norm_num)
  have key := ae_ev_not (Pr := Pr)
    (E := fun J => {ω | ENNReal.ofReal ((J : ℝ) ^ 2 * b J) ≤ ((X ω ∩ B J).encard : ℝ≥0∞)}) hs ?_
  · filter_upwards [h1, key] with ω h2 h3
    filter_upwards [h3, eventually_ge_atTop J₀] with J h4 h5
    have h6 := h2 J h5
    have hbJ := (h₀ J h5).1.2
    refine ⟨h6, ?_⟩
    have h7 : ((X ω ∩ B J).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((J : ℝ) ^ 2 * b J) := (not_le.1 h4).le
    have h8 : ((X ω ∩ B J).encard : ℝ≥0∞) = ENNReal.ofReal ((X ω ∩ B J).ncard : ℝ) := by
      rw [ENNReal.ofReal_natCast, ← h6.cast_ncard_eq]; simp
    rw [h8] at h7
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hbJ.le)).1 h7
  · filter_upwards [eventually_ge_atTop J₀] with J hJ
    obtain ⟨⟨h2, hbJ⟩, h3⟩ := h₀ J hJ
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast h3
    have h4 := meas_ge_le_lintegral_div (μ := Pr) (measurable_encard hX (hB J)).aemeasurable
      (ε := ENNReal.ofReal ((J : ℝ) ^ 2 * b J)) (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
      ENNReal.ofReal_ne_top
    rw [lintegral_encard hX (hB J) (h2.trans_lt ENNReal.ofReal_lt_top)] at h4
    refine h4.trans ((ENNReal.div_le_div_right h2 _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp

variable {d : ℕ} (U : Reg d)

lemma meas_t : Measurable (Mink.t : Mink d → ℝ) := Mink.continuous_t.measurable
lemma meas_x : Measurable (Mink.x : Mink d → _) := Mink.continuous_x.measurable
lemma meas_v : Measurable fun z : Mink d => U.v z.t := U.v_continuous.measurable.comp meas_t

/-! ### The starting sets -/

/-- The starting region: the past of the ball of radius one at the time `n`. -/
def cone (d n : ℕ) : Set (Mink d) := {z | z.t ≤ n ∧ ‖z.x‖ + z.t ≤ n + 1}

lemma cone_lower (n : ℕ) : IsLowerSet (cone d n) := by
  intro z z' h hz
  have h : ‖z.x - z'.x‖ ≤ z.t - z'.t := h
  have h1 := norm_nonneg (z.x - z'.x)
  have h2 := norm_le_norm_add_norm_sub z.x z'.x
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

lemma cone_subset (n : ℕ) : cone d n ⊆ Iic (((n : ℝ) + 1, 0) : Mink d) := by
  intro z hz
  change ‖(0 : EuclideanSpace ℝ (Fin d)) - z.x‖ ≤ (n : ℝ) + 1 - z.t
  rw [zero_sub, norm_neg]; linarith [hz.2]

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)}

lemma measurableSet_past' (p : Mink d) : MeasurableSet (Iic p) := by
  have h1 : Continuous fun z : Mink d => ‖p.x - z.x‖ := (continuous_const.sub Mink.continuous_x).norm
  exact (isClosed_le h1 (continuous_const.sub Mink.continuous_t)).measurableSet

lemma ae_cone_finite (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ n : ℕ, (X ω ∩ cone d n).Finite := by
  rw [ae_all_iff]; intro n
  filter_upwards [hX.ae_finite (measurableSet_past' _) (U.past (((n : ℝ) + 1, 0) : Mink d))] with ω hω
  exact hω.subset (inter_subset_inter_right _ (cone_subset n))

/-- The volume of the unit ball. -/
noncomputable def ball1 (d : ℕ) : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

lemma ball1_pos : 0 < ball1 d :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne

lemma vol_ball {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) = ENNReal.ofReal (r ^ d * ball1 d) := by
  rw [Measure.addHaar_closedBall' _ _ hr, finrank_euclideanSpace, Fintype.card_fin,
    ENNReal.ofReal_mul (by positivity), ball1, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

lemma vol_box {t r : ℝ} (ht : U.η₁ ≤ t) (hr : 0 ≤ r) :
    U.μ {z | z.t ≤ t ∧ ‖z.x‖ ≤ r} = ENNReal.ofReal (Real.exp (U.v t) * (r ^ d * ball1 d)) := by
  have h := U.vol t ht (Metric.closedBall 0 r) measurableSet_closedBall
  simp only [mem_closedBall_zero_iff] at h
  rw [h, vol_ball hr, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma measurableSet_box (t r : ℝ) : MeasurableSet {z : Mink d | z.t ≤ t ∧ ‖z.x‖ ≤ r} :=
  (measurableSet_le meas_t measurable_const).inter (measurableSet_le meas_x.norm measurable_const)

/-- The starting sets are large. -/
lemma ae_cone_large (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop,
    ball1 d / 2 * Real.exp (U.v n) ≤ (X ω ∩ cone d n).ncard := by
  have hω := ball1_pos (d := d)
  let m : ℕ → ℝ := fun n => Real.exp (U.v n) * ball1 d
  have hm : ∀ n, 0 < m n := fun n => mul_pos (Real.exp_pos _) hω
  let B : ℕ → Set (Mink d) := fun n => {z | z.t ≤ (n : ℝ) ∧ ‖z.x‖ ≤ 1}
  have hB : ∀ n : ℕ, U.η₁ ≤ n → U.μ (B n) = ENNReal.ofReal (m n) := fun n hn => by
    rw [vol_box U hn zero_le_one, one_pow, one_mul]
  have key := ae_ev_not (Pr := Pr) (b := fun n : ℕ => Real.exp (-(n : ℝ)))
    (E := fun n => {ω | (X ω ∩ B n).encard ≤ (⌊m n / 2⌋₊ : ℕ)}) (by simpa using Real.summable_exp_neg_nat) ?_
  · filter_upwards [key, ae_cone_finite U hX] with ω h1 h2
    filter_upwards [h1] with n h3
    have hsub : X ω ∩ B n ⊆ X ω ∩ cone d n := inter_subset_inter_right _ fun z hz =>
      ⟨hz.1, by linarith [hz.1, hz.2]⟩
    have h4 := (h2 n).subset hsub
    have h5 : ⌊m n / 2⌋₊ < (X ω ∩ B n).ncard := by
      have h6 := not_le.1 h3
      rw [← h4.cast_ncard_eq] at h6; exact_mod_cast h6
    have h7 : ⌊m n / 2⌋₊ + 1 ≤ (X ω ∩ cone d n).ncard := h5.trans_le (ncard_le_ncard hsub (h2 n))
    have h8 : ((⌊m n / 2⌋₊ : ℝ) + 1) ≤ (X ω ∩ cone d n).ncard := by exact_mod_cast h7
    have h9 := Nat.lt_floor_add_one (m n / 2)
    have e : ball1 d / 2 * Real.exp (U.v n) = m n / 2 := by simp only [m]; ring
    linarith
  · have hg := U.g₀_pos
    have h1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ m n / 8 := by
      have h2 : Tendsto (fun n : ℕ => U.g₀ * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hg
      have hc : 0 < Real.exp (U.v 0) * ball1 d * U.g₀ ^ 2 := by positivity
      filter_upwards [h2.eventually (ev_exp_big 2), tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (8 / (Real.exp (U.v 0) * ball1 d * U.g₀ ^ 2))] with n h3 h4
      rw [div_le_iff₀ hc] at h4
      have h5 := U.v_sub_ge (Nat.cast_nonneg (α := ℝ) n)
      have h6 : Real.exp (U.v 0) * (U.g₀ * n) ^ 2 ≤ Real.exp (U.v n) := by
        refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h7 := mul_le_mul_of_nonneg_right h6 hω.le
      have h8 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
      simp only [m]
      linarith [show (n : ℝ) * (n * (Real.exp (U.v 0) * ball1 d * U.g₀ ^ 2)) =
        Real.exp (U.v 0) * (U.g₀ * n) ^ 2 * ball1 d by ring]
    filter_upwards [h1, tendsto_natCast_atTop_atTop.eventually_ge_atTop U.η₁] with n h2 h3
    have h4 : (U.μ (B n)).toReal = m n := by rw [hB n h3, ENNReal.toReal_ofReal (hm n).le]
    refine (prob_few hX (measurableSet_box _ _) (by rw [hB n h3]; exact ENNReal.ofReal_lt_top)
      (by rw [h4]; linarith [Nat.floor_le (hm n).le, Nat.floor_le (half_pos (hm n)).le])).trans ?_
    rw [h4]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

/-! ### Old events -/

/-- The events before `η₁` in a large cone. -/
def old (R : ℝ) : Set (Mink d) := {z | z.t ≤ U.η₁ ∧ ‖z.x‖ + z.t ≤ R}

lemma measurableSet_old (R : ℝ) : MeasurableSet (old U R) :=
  (measurableSet_le meas_t measurable_const).inter
    (measurableSet_le (meas_x.norm.add meas_t) measurable_const)

lemma past_const (p : Mink d) (hp : p.t ≤ U.η₁ + 1) :
    U.μ (Iic p) ≤ U.μ (Iic ((U.η₁ + 1, 0) : Mink d)) := by
  rw [← U.trans (-p.x) _ (measurableSet_past' ((U.η₁ + 1, 0) : Mink d))]
  refine measure_mono fun z hz => ?_
  have hz : ‖p.x - z.x‖ ≤ p.t - z.t := hz
  change ‖(0 : EuclideanSpace ℝ (Fin d)) - (z.x + -p.x)‖ ≤ U.η₁ + 1 - z.t
  rw [show (0 : EuclideanSpace ℝ (Fin d)) - (z.x + -p.x) = p.x - z.x by abel]
  linarith

/-- The volume of the old events grows at most like a power. -/
lemma vol_old {R : ℝ} (hR : U.η₁ ≤ R) (hR0 : 0 ≤ R) :
    U.μ (old U R) ≤ ENNReal.ofReal ((8 * (R + |U.η₁| + 1) * (d + 1) + 5) ^ (d + 1) *
      (U.μ (Iic ((U.η₁ + 1, 0) : Mink d))).toReal) := by
  classical
  obtain ⟨G, hG, hc⟩ := exists_grid d (r := R + |U.η₁|) (k := 1) (by positivity) one_pos
  have h1 : old U R ⊆ ⋃ p ∈ G.filter (fun p : Mink d => p.t ≤ U.η₁ + 1), Iic p := by
    rintro z ⟨h1, h2⟩
    have hs : ∃ c : EuclideanSpace ℝ (Fin d), ‖c‖ ≤ R - U.η₁ ∧ ‖c - z.x‖ ≤ U.η₁ - z.t := by
      rcases le_or_gt ‖z.x‖ (R - U.η₁) with h | h
      · exact ⟨z.x, h, by rw [sub_self, norm_zero]; linarith⟩
      · have h3 : 0 < ‖z.x‖ := by linarith
        have h4 : 0 ≤ (R - U.η₁) / ‖z.x‖ := div_nonneg (by linarith) h3.le
        have h5 : (R - U.η₁) / ‖z.x‖ ≤ 1 := (div_le_one h3).2 h.le
        refine ⟨((R - U.η₁) / ‖z.x‖) • z.x, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg h4, div_mul_cancel₀ _ h3.ne']
        · have e : ((R - U.η₁) / ‖z.x‖) • z.x - z.x = ((R - U.η₁) / ‖z.x‖ - 1) • z.x := by
            rw [sub_smul, one_smul]
          rw [e, norm_smul, Real.norm_of_nonpos (by linarith)]
          have : -((R - U.η₁) / ‖z.x‖ - 1) * ‖z.x‖ = ‖z.x‖ - (R - U.η₁) := by field_simp; ring
          rw [this]; linarith
    obtain ⟨c, hc1, hc2⟩ := hs
    obtain ⟨p, hp, hp1, hp2⟩ := hG ((U.η₁, c) : Mink d) (by
      refine (Prod.norm_def (U.η₁, c)).le.trans (max_le ?_ ?_)
      · change |U.η₁| ≤ _; linarith
      · change ‖c‖ ≤ _; linarith [neg_abs_le U.η₁])
    have hp3 : p.t ≤ U.η₁ + 1 := by
      have h6 := (norm_nonneg _).trans hp2
      change 0 ≤ (U.η₁ + (1 : ℝ)) - p.t at h6
      linarith
    have hz : z ≤ ((U.η₁, c) : Mink d) := hc2
    exact mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, hp3⟩, hz.trans hp1⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun p hp => past_const U p (Finset.mem_filter.1 hp).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  set μ₀ := U.μ (Iic ((U.η₁ + 1, 0) : Mink d))
  have hμ : μ₀ = ENNReal.ofReal μ₀.toReal := (ENNReal.ofReal_toReal (U.past _).ne).symm
  rw [ENNReal.ofReal_mul (by positivity), ← hμ]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ((G.filter (fun p : Mink d => p.t ≤ U.η₁ + 1)).card : ℝ) ≤ G.card := by
    exact_mod_cast Finset.card_filter_le _ _
  refine h2.trans (hc.trans (le_of_eq ?_))
  congr 1; ring

/-! ### The events that enter the far region at one scale -/

/-- The positions at distance at most `(J+1)⁴` under the level of the ceiling at the distance `J³`. -/
def ringBox (C : ℝ) (J : ℕ) : Set (Mink d) :=
  {z | U.v z.t ≤ J + 1 + C - (d + 1) * Real.log (1 + (J : ℝ) ^ 6) ∧ ‖z.x‖ ≤ ((J : ℝ) + 1) ^ 4}

lemma ringBox_vol (C : ℝ) : ∀ᶠ J : ℕ in atTop, U.μ (ringBox U C J) ≤ ENNReal.ofReal
    (Real.exp (J + 1 + C) / (1 + (J : ℝ) ^ 6) ^ (d + 1) * ((((J : ℝ) + 1) ^ 4) ^ d * ball1 d)) := by
  have hr : ∀ {p : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, p x) → ∀ᶠ J : ℕ in atTop, p J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [hr (ev_exp_big (7 * (d + 1) + 1)), hr (eventually_ge_atTop 2),
    hr (eventually_ge_atTop (Real.exp (U.v U.η₁ - 1 - C)))] with J h1 h2 h3
  have h0 : (0 : ℝ) < 1 + (J : ℝ) ^ 6 := by positivity
  have e : Real.exp (J + 1 + C - (d + 1) * Real.log (1 + (J : ℝ) ^ 6)) =
      Real.exp (J + 1 + C) / (1 + (J : ℝ) ^ 6) ^ (d + 1) := by
    rw [Real.exp_sub]; congr 1
    rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log h0]
  have h4 : U.v U.η₁ ≤ J + 1 + C - (d + 1) * Real.log (1 + (J : ℝ) ^ 6) := by
    refine Real.exp_le_exp.1 ?_
    rw [e, le_div_iff₀ (by positivity)]
    have h5 : (1 + (J : ℝ) ^ 6) ≤ (J : ℝ) ^ 7 := by
      have : (1 : ℝ) ≤ (J : ℝ) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (J : ℝ) ^ 6), show (J : ℝ) ^ 7 = (J : ℝ) ^ 6 * J by ring]
    calc Real.exp (U.v U.η₁) * (1 + (J : ℝ) ^ 6) ^ (d + 1)
        ≤ (J * Real.exp (1 + C)) * ((J : ℝ) ^ 7) ^ (d + 1) := by
          gcongr
          have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (1 + C)).le
          rwa [← Real.exp_add, show U.v U.η₁ - 1 - C + (1 + C) = U.v U.η₁ by ring] at this
      _ = (J : ℝ) ^ (7 * (d + 1) + 1) * Real.exp (1 + C) := by ring
      _ ≤ Real.exp J * Real.exp (1 + C) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have h6 := vol_box U (U.le_time_iff.2 h4) (r := ((J : ℝ) + 1) ^ 4) (by positivity)
  have e2 : ringBox U C J = {z : Mink d | z.t ≤ U.time (J + 1 + C - (d + 1) * Real.log (1 + (J : ℝ) ^ 6)) ∧
      ‖z.x‖ ≤ ((J : ℝ) + 1) ^ 4} := by
    ext z; simp only [ringBox, mem_ofPred_eq, U.le_time_iff]
  rw [e2, h6, U.v_time, e]

/-- **Few events enter the far region.** -/
theorem ae_ring (hX : IsPoissonProcess U.μ Pr X) (C : ℝ) : ∀ᵐ ω ∂Pr, ∀ᶠ y : ℝ in atTop,
    ∃ T : Set (Mink d), (X ω ∩ T).Finite ∧ ((X ω ∩ T).ncard : ℝ) ≤ Real.exp y / y ^ 2 ∧
      (∀ z : Mink d, z.t ≤ U.η₁ → ‖z.x‖ + z.t ≤ y ^ 4 → z ∈ T) ∧
      ∀ z : Mink d, ‖z.x‖ ≤ y ^ 4 → y ^ 3 ≤ ‖z.x‖ →
        U.v z.t ≤ y + C - (d + 1) * Real.log (1 + ‖z.x‖ ^ 2) → z ∈ T := by
  have hr : ∀ {p : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, p x) → ∀ᶠ J : ℕ in atTop, p J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  have hω := ball1_pos (d := d)
  set m₀ := (U.μ (Iic ((U.η₁ + 1, 0) : Mink d))).toReal
  have hm₀ : 0 ≤ m₀ := ENNReal.toReal_nonneg
  -- old events
  have k1 := ae_count hX (B := fun J : ℕ => old U (((J : ℝ) + 1) ^ 4))
    (b := fun J : ℕ => (8 * (((J : ℝ) + 1) ^ 4 + |U.η₁| + 1) * (d + 1) + 5) ^ (d + 1) * (m₀ + 1))
    (fun J => measurableSet_old U _) (Eventually.of_forall fun J => by positivity) (by
      filter_upwards [hr (eventually_ge_atTop |U.η₁|)] with J h1
      have h2 : (J : ℝ) ≤ ((J : ℝ) + 1) ^ 4 :=
        (by linarith : (J : ℝ) ≤ J + 1).trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) J]) (by norm_num))
      refine (vol_old U ((le_abs_self _).trans (h1.trans h2)) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      gcongr; linarith)
  have k2 := ae_count hX (B := fun J : ℕ => ringBox U C J)
    (b := fun J : ℕ => Real.exp (J + 1 + C) / (1 + (J : ℝ) ^ 6) ^ (d + 1) * ((((J : ℝ) + 1) ^ 4) ^ d * ball1 d))
    (fun J => (measurableSet_le (meas_v U) measurable_const).inter
      (measurableSet_le meas_x.norm measurable_const)) (Eventually.of_forall fun J => by positivity)
    (ringBox_vol U C)
  -- the two bounds
  have n1 : ∀ᶠ J : ℕ in atTop, (J : ℝ) ^ 2 * ((8 * (((J : ℝ) + 1) ^ 4 + |U.η₁| + 1) * (d + 1) + 5) ^ (d + 1)
      * (m₀ + 1)) ≤ Real.exp J / (2 * ((J : ℝ) + 1) ^ 2) := by
    filter_upwards [hr (ev_exp_big (5 * (d + 1) + 6)), hr (eventually_ge_atTop 4),
      hr (eventually_ge_atTop (8 * (16 + |U.η₁| + 1) * (d + 1) + 5)), hr (eventually_ge_atTop (m₀ + 1))]
      with J h1 h2 h3 h4
    have h5 : ((J : ℝ) + 1) ^ 4 ≤ 16 * (J : ℝ) ^ 4 := by
      calc ((J : ℝ) + 1) ^ 4 ≤ (2 * J) ^ 4 := by gcongr; linarith
        _ = _ := by ring
    have hJ4 : (1 : ℝ) ≤ (J : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have h6 : 8 * (((J : ℝ) + 1) ^ 4 + |U.η₁| + 1) * (d + 1) + 5 ≤ (J : ℝ) ^ 5 := by
      calc 8 * (((J : ℝ) + 1) ^ 4 + |U.η₁| + 1) * (d + 1) + 5
          ≤ 8 * (16 * (J : ℝ) ^ 4 + |U.η₁| * (J : ℝ) ^ 4 + (J : ℝ) ^ 4) * (d + 1) + 5 * (J : ℝ) ^ 4 := by
            gcongr
            · exact le_mul_of_one_le_right (abs_nonneg _) hJ4
            · linarith
        _ = (8 * (16 + |U.η₁| + 1) * (d + 1) + 5) * (J : ℝ) ^ 4 := by ring
        _ ≤ J * (J : ℝ) ^ 4 := by gcongr
        _ = _ := by ring
    rw [le_div_iff₀ (by positivity)]
    have h7 : 2 * ((J : ℝ) + 1) ^ 2 ≤ (J : ℝ) ^ 3 * 1 := by
      have h8 : 4 * (J : ℝ) ^ 2 ≤ J * (J : ℝ) ^ 2 := by gcongr
      nlinarith
    calc _ ≤ (J : ℝ) ^ 2 * (((J : ℝ) ^ 5) ^ (d + 1) * J) * ((J : ℝ) ^ 3 * 1) := by gcongr
      _ = (J : ℝ) ^ (5 * (d + 1) + 6) := by ring
      _ ≤ _ := h1
  have n2 : ∀ᶠ J : ℕ in atTop, (J : ℝ) ^ 2 * (Real.exp (J + 1 + C) / (1 + (J : ℝ) ^ 6) ^ (d + 1) *
      ((((J : ℝ) + 1) ^ 4) ^ d * ball1 d)) ≤ Real.exp J / (2 * ((J : ℝ) + 1) ^ 2) := by
    filter_upwards [hr (eventually_ge_atTop 1), hr (eventually_ge_atTop
      (2 * Real.exp (1 + C) * ball1 d * 2 ^ (4 * d + 2)))] with J h1 h2
    have h3 : (2 * ((J : ℝ) + 1) ^ 2) * ((J : ℝ) ^ 2 * (Real.exp (1 + C) * ((((J : ℝ) + 1) ^ 4) ^ d * ball1 d)))
        ≤ (1 + (J : ℝ) ^ 6) ^ (d + 1) := by
      calc _ = 2 * Real.exp (1 + C) * ball1 d * (J : ℝ) ^ 2 * ((J : ℝ) + 1) ^ (4 * d + 2) := by
            rw [← pow_mul, pow_add]; ring
        _ ≤ 2 * Real.exp (1 + C) * ball1 d * (J : ℝ) ^ 2 * (2 * J) ^ (4 * d + 2) := by gcongr; linarith
        _ = (2 * Real.exp (1 + C) * ball1 d * 2 ^ (4 * d + 2)) * (J : ℝ) ^ (4 * d + 4) := by
            rw [mul_pow]; ring
        _ ≤ J * (J : ℝ) ^ (4 * d + 4) := by gcongr
        _ = (J : ℝ) ^ (4 * d + 5) := by ring
        _ ≤ (J : ℝ) ^ (6 * (d + 1)) := pow_le_pow_right₀ h1 (by omega)
        _ = ((J : ℝ) ^ 6) ^ (d + 1) := by rw [pow_mul]
        _ ≤ _ := by gcongr; linarith
    rw [le_div_iff₀ (by positivity), show (J : ℝ) + 1 + C = J + (1 + C) by ring, Real.exp_add]
    have h4 := div_le_one_of_le₀ h3 (by positivity)
    calc _ = Real.exp J * ((2 * ((J : ℝ) + 1) ^ 2) * ((J : ℝ) ^ 2 * (Real.exp (1 + C) *
          ((((J : ℝ) + 1) ^ 4) ^ d * ball1 d))) / (1 + (J : ℝ) ^ 6) ^ (d + 1)) := by ring
      _ ≤ Real.exp J * 1 := by gcongr
      _ = _ := mul_one _
  filter_upwards [k1, k2] with ω a1 a2
  have hf : Tendsto (fun y : ℝ => ⌊y⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [hf.eventually a1, hf.eventually a2, hf.eventually n1, hf.eventually n2,
    eventually_ge_atTop 1] with y b1 b2 b3 b4 hy
  set J := ⌊y⌋₊
  have hJ1 : (J : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hJ2 : y < J + 1 := Nat.lt_floor_add_one y
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨old U (((J : ℝ) + 1) ^ 4) ∪ ringBox U C J, ?_, ?_, fun z h1 h2 => Or.inl ⟨h1, h2.trans ?_⟩,
    fun z h1 h2 h3 => Or.inr ⟨h3.trans ?_, h1.trans ?_⟩⟩
  · rw [inter_union_distrib_left]; exact b1.1.union b2.1
  · rw [inter_union_distrib_left]
    have h1 : ((X ω ∩ old U (((J : ℝ) + 1) ^ 4) ∪ X ω ∩ ringBox U C J).ncard : ℝ) ≤
        (X ω ∩ old U (((J : ℝ) + 1) ^ 4)).ncard + (X ω ∩ ringBox U C J).ncard := by
      exact_mod_cast ncard_union_le _ _
    have h2 : Real.exp J / (2 * ((J : ℝ) + 1) ^ 2) + Real.exp J / (2 * ((J : ℝ) + 1) ^ 2) =
        Real.exp J / ((J : ℝ) + 1) ^ 2 := by field_simp; ring
    refine h1.trans ((add_le_add (b1.2.trans b3) (b2.2.trans b4)).trans (h2.le.trans ?_))
    gcongr
  · gcongr
  · have h4 : (J : ℝ) ^ 6 ≤ ‖z.x‖ ^ 2 := by
      calc (J : ℝ) ^ 6 = ((J : ℝ) ^ 3) ^ 2 := by ring
        _ ≤ (y ^ 3) ^ 2 := by gcongr
        _ ≤ _ := by gcongr
    have h5 : Real.log (1 + (J : ℝ) ^ 6) ≤ Real.log (1 + ‖z.x‖ ^ 2) := Real.log_le_log (by positivity) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ d + 1)
    linarith
  · gcongr

end UniverseBirth.Near
