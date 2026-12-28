/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.LowCeilingAverage

/-!
# Counting under a low ceiling

Proof of `LowCount d`: almost surely, for infinitely many scales, no down-set of `K j` elements
under a low ceiling has a localized first birth.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

open Classical

variable {d : ℕ}

lemma Uni.measurableSet_low (U : Uni d) (c : ℝ) (K : ℕ) (θ : ℝ) :
    MeasurableSet (U.low c K θ) := by
  have h1 : Continuous fun z : Mink d => U.v z.t := U.v_continuous.comp Mink.continuous_t
  have h2 : Continuous fun z : Mink d => ‖z.x‖ := Mink.continuous_x.norm
  exact (isClosed_le (Real.continuous_exp.comp h1) continuous_const).measurableSet.union
    ((isClosed_le continuous_const h2).measurableSet.inter
      (isClosed_le h1 (continuous_const.mul (continuous_const.add h2.sqrt))).measurableSet)

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (Mink d)}

/-- **The bound at one scale**, with `L = log K`. -/
lemma Uni.prob_bad_low (U : Uni d) (hX : IsPoissonProcess U.μ Pr X) (c : ℝ) {s : ℕ} (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop, ∀ (K : ℕ) (θ : ℝ), 0 < K → Real.log K = L →
    0 < θ → θ ≤ 1 →
    Pr {ω | Bad (X ω) (U.low c K θ) (lateCube d s (-(L ^ 2 / 8))) K ε}
      ≤ ENNReal.ofReal ((4 * (32 * s * (d + 1))) ^ d / ε * (θ + Real.exp (U.v U.η₁) / K)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set κ : ℝ := 32 * s * (d + 1) with hκdef
  have hκ : 0 < κ := by positivity
  filter_upwards [U.low_geom c (d * s), (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop κ]
    with L hgeom hL K θ hK hKL hθ hθ1
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨T, hT1, hT2, hT3⟩ := U.exists_top (Real.log (θ * K))
  have hlog : Real.log (θ * K) ≤ L := by
    rw [← hKL]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hexp : Real.exp (U.v T) ≤ θ * K + Real.exp (U.v U.η₁) := by
    refine (Real.exp_le_exp.2 hT2).trans ?_
    rcases max_choice (Real.log (θ * K)) (U.v U.η₁) with h | h
    · rw [h, Real.exp_log (by positivity)]; linarith [Real.exp_pos (U.v U.η₁)]
    · rw [h]; linarith [mul_pos hθ hK']
  set n := ⌊L ^ 2 / κ⌋₊
  have hq1 : 1 ≤ L ^ 2 / κ := (one_le_div hκ).2 hL
  have hn1 : (n : ℝ) ≤ L ^ 2 / κ := Nat.floor_le (by linarith)
  have hn2 : L ^ 2 / κ ≤ 2 * n := by
    have h1 := Nat.lt_floor_add_one (L ^ 2 / κ)
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.floor_pos.2 hq1
    change _ < (n : ℝ) + 1 at h1
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hgrid : ∀ k : Fin d → Fin n, ‖grid s k‖ ≤ L ^ 2 / 16 := by
    intro k
    have h1 : ‖grid s k‖ ≤ d * (2 * s * n) := norm_le_of_coord fun i => by
      rw [grid_apply, abs_of_nonneg (by positivity)]
      have : ((k i : ℕ) : ℝ) ≤ n := by exact_mod_cast (k i).2.le
      gcongr
    rw [le_div_iff₀ hκ, hκdef] at hn1
    have h2 : (0 : ℝ) < s * n := by positivity
    nlinarith
  -- the bound in each window
  have hwin : ∀ m : ℕ, Pr {ω | Bad (X ω) (U.low c K θ ∩ mbox d m m)
      (lateCube d s (-(L ^ 2 / 8))) K ε}
        ≤ ENNReal.ofReal ((4 * κ) ^ d / ε * (θ + Real.exp (U.v U.η₁) / K)) := by
    intro m
    have h := U.prob_bad_late hX hK hs hε
      ((U.measurableSet_low c K θ).inter (measurableSet_mbox (m : ℝ) m)) inter_subset_right
      (τ := -(L ^ 2 / 8)) (R := L ^ 2) hT1 (n := n) ?_
    · set p := Pr {ω | Bad (X ω) (U.low c K θ ∩ mbox d m m) (lateCube d s (-(L ^ 2 / 8))) K ε}
      have hpf : p ≠ ∞ := measure_ne_top _ _
      have hεK : 0 < ε * K := by positivity
      rw [← ENNReal.ofReal_toReal hpf, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hεK.le, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      rw [← ENNReal.ofReal_toReal hpf]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 2 * L ^ 2 ≤ 4 * κ * n := by
        rw [div_le_iff₀ hκ] at hn2; linarith
      have h2 : (2 * L ^ 2) ^ d ≤ (4 * κ) ^ d * n ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 d
      have h3 : ε * K * (n ^ d * p.toReal)
          ≤ (θ * K + Real.exp (U.v U.η₁)) * ((4 * κ) ^ d * n ^ d) :=
        h.trans (mul_le_mul hexp h2 (by positivity) (by positivity))
      have e : (4 * κ) ^ d / ε * (θ + Real.exp (U.v U.η₁) / K)
          = (θ * K + Real.exp (U.v U.η₁)) * (4 * κ) ^ d / (ε * K) := by field_simp
      rw [e, le_div_iff₀ hεK]
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < n ^ d by positivity)
      linarith
    · rintro k k' _ ⟨a, ha, rfl⟩ _ ⟨w, hw, rfl⟩ hle
      refine hgeom T (hT2.trans (max_le_max_right _ hlog)) (grid s k) (grid s k')
        (mshift (grid s k) a) (mshift (grid s k') w) (hgrid k)
        (hgrid k') ?_ ha.1 hle ?_
      · rw [mshift_x, add_sub_cancel_right]
        exact norm_le_of_coord fun i => abs_le.2 ⟨(ha.2 i).1, (ha.2 i).2.le⟩
      · rw [mshift_x, mshift_t, add_sub_cancel_right]
        rcases hw.1 with h1 | h1
        · left
          have h1 : Real.exp (U.v w.t) ≤ θ * K := h1
          exact hT3 _ ((Real.le_log_iff_exp_le (by positivity)).2 h1)
        · right
          have h1 : Real.log K ^ 2 ≤ ‖w.x‖ ∧ U.v w.t ≤ c * (1 + √‖w.x‖) := h1
          rwa [hKL] at h1
  have h1 : {ω | Bad (X ω) (U.low c K θ) (lateCube d s (-(L ^ 2 / 8))) K ε}
      ⊆ ⋃ m : ℕ, {ω | Bad (X ω) (U.low c K θ ∩ mbox d m m) (lateCube d s (-(L ^ 2 / 8))) K ε} := by
    rintro ω ⟨D, h1, h2, h3, h4⟩
    have h5 : ∀ᶠ m : ℕ in atTop, ∀ x ∈ D, x ∈ mbox d m m := by
      refine (Finset.eventually_all D).2 fun x _ => ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x.t,
        tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x.x‖] with m h h'
      exact mem_mbox.2 ⟨h, h'⟩
    obtain ⟨m, hm⟩ := h5.exists
    exact mem_iUnion.2 ⟨m, D, fun x hx => ⟨(h1 hx).1, (h1 hx).2, hm x hx⟩, h2, h3, h4⟩
  refine (measure_mono h1).trans ?_
  rw [Monotone.measure_iUnion]
  · exact iSup_le hwin
  · rintro i j hij ω ⟨D, h1, h2, h3, h4⟩
    have hij : (i : ℝ) ≤ j := by exact_mod_cast hij
    refine ⟨D, fun x hx => ⟨(h1 hx).1, (h1 hx).2.1, ?_⟩, h2, h3, h4⟩
    have h5 := mem_mbox.1 (h1 hx).2.2
    exact mem_mbox.2 ⟨h5.1.trans hij, h5.2.trans hij⟩

/-- **Late births**: over a cube, very early events are unlikely. -/
lemma Uni.prob_early (U : Uni d) (hX : IsPoissonProcess U.μ Pr X) (s : ℕ) :
    Tendsto (fun τ : ℝ => Pr {ω | (X ω ∩ ({z | z.t < τ} ∩ slabCube d s)).Nonempty}) atBot
      (𝓝 0) := by
  let G : ℝ → Set (Mink d) := fun τ => {z | z.t < τ} ∩ slabCube d s
  have hGm : ∀ τ, MeasurableSet (G τ) := fun τ =>
    (measurable_mt measurableSet_Iio).inter (measurableSet_slabCube s)
  have hG : Monotone G := fun a b hab z hz => ⟨lt_of_lt_of_le hz.1 hab, hz.2⟩
  have hf : ∀ τ, U.μ (G τ) < ∞ := fun τ => by
    have h : G τ ⊆ mbox d τ (d * s) := fun z hz => mem_mbox.2 ⟨le_of_lt hz.1,
      norm_le_of_coord fun i => abs_le.2 ⟨(hz.2 i).1, (hz.2 i).2.le⟩⟩
    exact (measure_mono h).trans_lt (U.measure_mbox_lt _ _)
  have h1 : Tendsto (fun n : ℕ => U.μ (G (-n))) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := U.μ) (s := fun n : ℕ => G (-n))
      (fun n => (hGm _).nullMeasurableSet)
      (fun a b hab => hG (neg_le_neg (by exact_mod_cast hab))) ⟨0, (hf _).ne⟩
    have h3 : ⋂ n : ℕ, G (-n) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (-z.t)
      have h4 : z.t < -n := (mem_iInter.1 hz n).1
      linarith
    rwa [h3, measure_empty] at h2
  rw [ENNReal.tendsto_nhds_zero] at h1 ⊢
  intro δ hδ
  obtain ⟨n, hn⟩ := (h1 δ hδ).exists
  filter_upwards [eventually_le_atBot (-(n : ℝ))] with τ hτ
  refine le_trans ?_ ((measure_mono (hG hτ)).trans hn)
  rw [← lintegral_encard hX (hGm τ) (hf τ)]
  refine le_trans (measure_mono fun ω hω => ?_)
    ((one_mul (Pr _)).symm.le.trans (mul_meas_ge_le_lintegral (measurable_encard hX (hGm τ)) 1))
  have h4 : 1 ≤ (X ω ∩ G τ).encard := one_le_encard_iff_nonempty.2 hω
  exact_mod_cast h4

/-- Bad scales have small probability. -/
lemma Uni.tendsto_prob_bad (U : Uni d) (hX : IsPoissonProcess U.μ Pr X) (c : ℝ) {K : ℕ → ℕ}
    {θ : ℕ → ℝ} (hK : Tendsto K atTop atTop) (hθ : ∀ j, 0 < θ j) (hθ0 : Tendsto θ atTop (𝓝 0))
    {s : ℕ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => Pr {ω | Bad (X ω) (U.low c (K j) (θ j)) (slabCube d s) (K j) ε}) atTop
      (𝓝 0) := by
  have hKr : Tendsto (fun j => (K j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hL : Tendsto (fun j => Real.log (K j)) atTop atTop := Real.tendsto_log_atTop.comp hKr
  have hτ : Tendsto (fun j => -(Real.log (K j) ^ 2 / 8)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (((tendsto_pow_atTop two_ne_zero).comp hL).atTop_div_const (by norm_num))
  have h1 := (U.prob_early hX s).comp hτ
  have h2 : Tendsto (fun j => ENNReal.ofReal ((4 * (32 * s * (d + 1))) ^ d / ε
      * (θ j + Real.exp (U.v U.η₁) / K j))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (hθ0.add (hKr.const_div_atTop (Real.exp (U.v U.η₁)))).const_mul
      ((4 * (32 * s * (d + 1)) : ℝ) ^ d / ε)
    simpa using this
  have h3 := h2.add h1
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hL.eventually (U.prob_bad_low hX c hs hε), hK.eventually_gt_atTop 0,
    hθ0.eventually_le_const one_pos] with j hj hKj hθj
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (hj (K j) (θ j) hKj rfl (hθ j) hθj) le_rfl))
  rintro ω ⟨D, h4, h5, h6, h7⟩
  by_cases he : (X ω ∩ ({z | z.t < -(Real.log (K j) ^ 2 / 8)} ∩ slabCube d s)).Nonempty
  · exact Or.inr he
  · refine Or.inl ⟨D, h4, h5, h6, h7.trans_le (le_of_eq ?_)⟩
    unfold massIn
    refine Finset.sum_congr (Finset.filter_congr fun x hx => ?_) fun _ _ => rfl
    refine ⟨fun hxs => ⟨?_, hxs⟩, fun hxs => hxs.2⟩
    by_contra hc
    exact he ⟨x, (h4 hx).1, show x.t < _ from lt_of_not_ge hc, hxs⟩

omit [IsProbabilityMeasure Pr] in
/-- Events whose probability tends to zero fail infinitely often, almost surely. -/
lemma ae_frequently_not {p : ℕ → Ω → Prop} (h : Tendsto (fun j => Pr {ω | p j ω}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂Pr, ∃ᶠ j in atTop, ¬ p j ω := by
  have h1 : ∀ᵐ ω ∂Pr, ∀ n, ∃ j, n ≤ j ∧ ¬ p j ω := by
    refine ae_all_iff.2 fun n => ?_
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto h ?_) zero_le
    filter_upwards [eventually_ge_atTop n] with j hj
    refine measure_mono fun ω hω => ?_
    by_contra hc
    exact hω ⟨j, hj, hc⟩
  filter_upwards [h1] with ω hω
  exact frequently_atTop.2 hω

/-- **Counting under a low ceiling.** -/
theorem lowCount (d : ℕ) : LowCount.{u} d := by
  intro U c K θ hK hθ hθ0 Ω _ Pr _ X hX
  have h1 : ∀ᵐ ω ∂Pr, ∀ s m : ℕ, ∃ᶠ j in atTop,
      ¬ Bad (X ω) (U.low c (K j) (θ j)) (slabCube d (s + 1)) (K j) (1 / (m + 1)) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun m =>
      ae_frequently_not (U.tendsto_prob_bad hX c hK hθ hθ0 s.succ_pos (by positivity))
  filter_upwards [h1] with ω hω s ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine (hω s m).mono fun j hj A hA1 hA2 hA3 => ?_
  by_contra hc
  push Not at hc
  let i : X ω ↪o Mink d := OrderEmbedding.subtype _
  refine hj ⟨A.map i.toEmbedding, ?_, ?_, by rw [Finset.card_map, hA2], ?_⟩
  · intro x hx
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    exact ⟨x.2, hA3 x hx'⟩
  · intro x hx z hz hzx
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_map.2 ⟨⟨z, hz⟩, hA1 (show (⟨z, hz⟩ : X ω) ≤ x from hzx) hx', rfl⟩
  · rw [massIn_map]
    refine (hm.trans hc).trans_le (massIn_mono A fun x hx k => ?_)
    have h2 : -(s : ℝ) ≤ (x : Mink d).x k ∧ (x : Mink d).x k < s := hx k
    change -((s + 1 : ℕ) : ℝ) ≤ (x : Mink d).x k ∧ (x : Mink d).x k < ((s + 1 : ℕ) : ℝ)
    push_cast
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

end UniverseBirth
