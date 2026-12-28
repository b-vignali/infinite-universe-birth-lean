/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.SinkingBarrier

/-!
# The sinking barrier is a supersolution at each scale, and all the scales are large enough
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Sink

open Stat (G₁ G₁_pos one_le_G₁ Win Lgr shf scl hreg rho qq mul_log_le eventually_log_le)

variable {d : ℕ} {U : Reg d}

/-- **The barrier is a supersolution at the scale `y`.** -/
lemma su_bar {n r p₀ k : ℕ} {A E v₀ v₁ M J y : ℝ} {N : ℕ} {L : List (Cen d)} (hA : 1 ≤ A)
    (hv₀ : 3 ≤ v₀) (hη : U.v U.η₁ ≤ v₀) (hT : Tm U (p₀ + 1) A E v₀) (hv₁ : v₀ ≤ v₁) (hJ : 4 * v₁ ≤ J)
    (hL : Cens U A M J N L)
    (hB : ∀ v x, v₁ ≤ v → (v ^ p₀)⁻¹ ≤ Bf U p₀ A E J N L v x ∧ Bf U p₀ A E J N L v x ≤ v ^ k)
    (hp : 1 ≤ p₀) (hpω : Cω U ≤ p₀ + 1) (hnk : 2 * k ≤ n) (hnp : 2 * p₀ + 4 ≤ n) (h : Bg U n r y) (hyJ : y ≤ 2 * J)
    (y1 : 2 * v₁ ≤ y) (y2 : 200 * qU U ^ 2 * (1 + d) * (p₀ + 1) ^ 2 ≤ p₀ * y) (y3 : 2 * (p₀ + 1) ≤ rw' d (qU U) * y)
    (y4 : y + 1 ≤ U.g₀ * y ^ 2) (hJ18 : 18 ≤ J) :
    ∃ kp Mk, Su U n y kp Mk ∧ ∀ v x, kp.f (v + shf U y) ((U.len y)⁻¹ • x) = Bf U p₀ A E J N L v x := by
  have hq := one_le_qU U
  have hy := h.y0
  have hy2 := h.y2
  have hw := h.win
  have hl := U.len_pos y
  have hG1 := one_le_G₁ U
  have hp0 : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg _
  have hJ0 : 0 < J := by linarith
  have ht : 0 < A * U.len J ^ 2 := t0_pos (U := U) (E := E) (p := p₀ + 1) (J := J) (V := J) hA
  have hLg : 0 ≤ Lgr U := by unfold Lgr; positivity
  obtain ⟨H, hH, hH'⟩ := exists_heat d N ht
  have key : ∀ c : Cen d, ∃ af : ℝ → ℝ, c ∈ L → Prop' (ctr H ((ck U A E (p₀ + 1) J c.V).sc af) c.b (U.len y) (shf U y) c.z)
      af (PU U n y) (qU U) (lU U y) (oU U y) (δq (qU U)) := fun c => by
    by_cases hc : c ∈ L
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hc⟩
    obtain ⟨af, haf⟩ := hT J c.V (shf U y) N (by linarith) (hL.V1 c hc) (hL.V2 c hc) hL.hN H hH hH'
    refine ⟨af, fun _ => haf _ _ _ _ _ _ (hL.b0 c hc) fun v x hv => ?_⟩
    obtain ⟨k1, k2, k3⟩ : _ < v ∧ v < _ ∧ ‖x‖ < _ := hv
    have t1 := h.tp_bd; have t2 := h.wd4
    have w1 : y / 2 ≤ v - shf U y := by linarith
    have w2 : v - shf U y ≤ 2 * y := by linarith
    have w3 : U.v U.η₁ ≤ v - shf U y := by linarith
    have w4 : U.v U.η₁ ≤ y := by linarith
    have hg := one_le_gm U one_le_two
    refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · rw [← qt_eq U w4]
      have h1 := qt_le U w4 w3 (m := 2) (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left (lm_mem U w3).2 (show 0 ≤ gm U 2 by linarith)
      linarith
    · rw [lU, div_mul_cancel₀ _ (by positivity), qq, Stat.lcl_of_mem ⟨w1, w2⟩, qt_eq U w3]
    · rw [oU, Cω, div_le_div_iff₀ hy (by linarith)]
      have h1 : 0 ≤ 2 * Lgr U * G₁ U ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left w2 h1
      linarith
    · have h1 : ‖U.len y • x - c.z‖ ≤ J ^ 5 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hl.le]
        have h2 := mul_le_mul_of_nonneg_left k3.le hl.le
        have h3 : U.len y * (rho U y + y + 1) = y ^ 4 - y ^ 2 + U.len y * (y + 1) := by
          rw [← Stat.len_rho (U := U) (z := y)]; ring
        have h4 : U.len y * (y + 1) ≤ y ^ 2 := by
          have h5 := U.len_le y
          rw [le_div_iff₀ U.g₀_pos] at h5
          calc U.len y * (y + 1) ≤ U.len y * (U.g₀ * y ^ 2) := mul_le_mul_of_nonneg_left y4 hl.le
            _ = (U.len y * U.g₀) * y ^ 2 := by ring
            _ ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg y)
            _ = _ := one_mul _
        have h5 : y ^ 4 ≤ (2 * J) ^ 4 := pow_le_pow_left₀ hy.le hyJ 4
        have h6 := hL.z c hc
        have h7 := mul_le_mul_of_nonneg_right hJ18 (show 0 ≤ J ^ 4 by positivity)
        have e1 : (2 * J) ^ 4 = 16 * J ^ 4 := by ring
        have e2 : J ^ 5 = J * J ^ 4 := by ring
        linarith
      calc _ ≤ (J ^ 5) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = _ := by ring
  choose af haf using key
  have hκ : Prop' (kap d p₀ (shf U y)) (fun v => (p₀ + 1) / (v - shf U y)) (PU U n y) (qU U) (lU U y) (oU U y) (δq (qU U)) := by
    refine prop_kap hq fun v x hv => ?_
    obtain ⟨k1, k2, k3⟩ : _ < v ∧ v < _ ∧ ‖x‖ < _ := hv
    have t1 := h.tp_bd; have t2 := h.wd4
    have w1 : y / 2 ≤ v - shf U y := by linarith
    have w2 : v - shf U y ≤ 2 * y := by linarith
    have w0 : 0 < v - shf U y := by linarith
    have hr := rw'_pos d hq
    refine ⟨w0, ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left w1 hp0; linarith
    · rw [oU, div_le_div_iff₀ hy w0]
      have h1 : 0 ≤ 2 * Lgr U * G₁ U ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left w2 h1
      have h3 := mul_le_mul_of_nonneg_right hpω hy.le
      rw [Cω] at h3
      linarith
    · rw [div_le_iff₀ w0]
      have := mul_le_mul_of_nonneg_left w1 hr.le; linarith
  let F := kap d p₀ (shf U y) + Jet.sum L fun c => ctr H ((ck U A E (p₀ + 1) J c.V).sc (af c)) c.b (U.len y) (shf U y) c.z
  have hf : ∀ v x, F.f v x = Bf U p₀ A E J N L (v - shf U y) (U.len y • x) := fun v x => by
    change ((v - shf U y) ^ p₀)⁻¹ + (Jet.sum L _).f v x = _
    rw [Jet.sum_f, Bf]
    congr 2
    refine List.map_congr_left fun c _ => ?_
    change _ * (_ + H.m _ _) = _
    rw [hH]; rfl
  have hs := Jet.fine_sum L (fun c => ctr H ((ck U A E (p₀ + 1) J c.V).sc (af c)) c.b (U.len y) (shf U y) c.z)
    (fun c v x => af c v * (ctr H ((ck U A E (p₀ + 1) J c.V).sc (af c)) c.b (U.len y) (shf U y) c.z).f v x)
    fun c hc => (haf c hc).fine
  have lvl : ∀ p ∈ PU U n y, y / 2 ≤ p.1 - shf U y ∧ p.1 - shf U y ≤ 2 * y := fun p hv => by
    obtain ⟨k1, k2, k3⟩ : _ < p.1 ∧ p.1 < _ ∧ ‖p.2‖ < _ := hv
    have t1 := h.tp_bd; have t2 := h.wd4
    exact ⟨by linarith, by linarith⟩
  have low : ∀ (w : ℝ) (m : ℕ), 0 < w → w ≤ 2 * y → 2 * m ≤ n → (y ^ n)⁻¹ ≤ (w ^ m)⁻¹ := fun w m h1 h2 h3 => by
    refine inv_anti₀ (by positivity) ?_
    calc w ^ m ≤ (y ^ 2) ^ m := pow_le_pow_left₀ h1.le (by nlinarith) _
      _ = y ^ (2 * m) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) h3
  refine ⟨F, _, ⟨hκ.fine.add hs, fun p hv => ?_, fun p hv => ?_, fun p hv => ?_⟩, fun v x => ?_⟩
  · obtain ⟨w1, w2⟩ := lvl p hv
    rw [hf]
    exact (low _ p₀ (by linarith) w2 (by omega)).trans (hB _ _ (by linarith)).1
  · obtain ⟨w1, w2⟩ := lvl p hv
    rw [hf]
    refine (hB _ _ (by linarith)).2.trans ?_
    calc (p.1 - shf U y) ^ k ≤ (y ^ 2) ^ k := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ = y ^ (2 * k) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hnk
  · obtain ⟨w1, w2⟩ := lvl p hv
    have w0 : 0 < p.1 - shf U y := by linarith
    change _ ≤ (kap d p₀ (shf U y)).S p.1 p.2 + (Jet.sum L _).S p.1 p.2
    refine le_trans ?_ (le_add_of_nonneg_right (hs.S_nonneg _ _ hv))
    refine (low _ (p₀ + 2) w0 w2 (by omega)).trans ?_
    change _ ≤ ((p₀ + 1) / (p.1 - shf U y)) ^ 2 * ((p.1 - shf U y) ^ p₀)⁻¹
    rw [pow_add, mul_inv, mul_comm, div_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · rw [hf, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]; congr 1; ring

set_option maxHeartbeats 1600000 in
-- many conditions
/-- **All the scales are large enough, from some scale on.** -/
lemma ev_big (U : Reg d) : ∃ r : ℕ, ∀ (n p₀ k : ℕ) (v₀ : ℝ), 1 ≤ v₀ → ∀ᶠ z : ℝ in atTop, Big U n r p₀ k v₀ z := by
  obtain ⟨p, p1, hp⟩ := Stat.len_ge U
  refine ⟨p + 4, fun n p₀ k v₀ hv₀ => ?_⟩
  have hG := G₁_pos U
  have hG' := inv_pos.2 hG
  have hg := U.g₀_pos
  have hq := one_le_qU U
  have hr := rx_pos d hq
  have hr' := rw'_pos d hq
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLg : 0 ≤ Lgr U := by unfold Lgr; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal a :=
    ⟨_, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  obtain ⟨b, hb⟩ : ∃ a : ℝ, volume (Metric.ball (0 : Mink d) 1) = ENNReal.ofReal a :=
    ⟨_, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n + 6 : ℕ) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  -- upper bound of the length
  obtain ⟨g', hg'⟩ : ∃ g, g = max (U.g₀⁻¹) 1 := ⟨_, rfl⟩
  have g'1 : 1 ≤ g' := hg' ▸ le_max_right _ _
  have hlen : ∀ z, U.len z ≤ g' := fun z => (U.len_le z).trans (by rw [one_div, hg']; exact le_max_left _ _)
  have hklog : ∀ᶠ z : ℝ in atTop, ∀ v, z / 2 ≤ v → k * Real.log v ≤ v / 4 := by
    obtain ⟨w, hw⟩ := eventually_atTop.1 (mul_log_le (Nat.cast_nonneg (α := ℝ) k) (show (0 : ℝ) < 1 / 4 by norm_num))
    filter_upwards [eventually_ge_atTop (2 * w)] with z hz v hv
    have := hw v (by linarith); linarith
  filter_upwards [eventually_ge_atTop 30, eventually_ge_atTop (2 * U.v U.η₁), eventually_ge_atTop (G₁ U),
    eventually_ge_atTop (2 * Lgr U), eventually_ge_atTop (4 * Real.exp (G₁ U + 4)),
    mul_log_le (mul_nonneg two_pos.le hm0) (half_pos hG'), eventually_ge_atTop (2 / (G₁ U)⁻¹),
    eventually_ge_atTop a, eventually_ge_atTop b, eventually_ge_atTop (8 * (G₁ U + 1)),
    mul_log_le hm0 (show (0 : ℝ) < 1 / 8 by norm_num), hp, eventually_ge_atTop (2 * Lgr U * G₁ U ^ 2 / rw' d (qU U)),
    mul_log_le (show 0 ≤ (d : ℝ) * p by positivity) (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_ge_atTop (2 + d * Real.log g'), eventually_ge_atTop (2 * v₀), eventually_ge_atTop (Real.exp 1), hklog,
    eventually_ge_atTop (33 / U.g₀ ^ 3),
    mul_log_le (show (0 : ℝ) ≤ 3 * n + 24 + (2 * p₀ + 5) by positivity) (half_pos (mul_pos hr hg)),
    eventually_ge_atTop (2 / (rx d (qU U) * U.g₀)), mul_log_le (mul_nonneg two_pos.le hm0) hg]
    with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
  have hz : 0 < z := by linarith
  have hl := U.len_pos z
  have hzz : z ≤ z ^ 2 := by nlinarith
  have hL1 : 1 ≤ Real.log z := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) h17
  have hw1 : 1 / z ≤ 1 := (div_le_one hz).2 (by linarith)
  have hw2 : (z ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hw3 : 0 < 1 / z := by positivity
  have hw4 : 0 < (z ^ 5)⁻¹ := by positivity
  have hwd : wd n z = m * Real.log z := by rw [wd, hm]
  have hs1 : -(d * p * Real.log z) ≤ shf U z := by
    have := Real.log_le_log (by positivity) h12
    rw [Real.log_inv, Real.log_pow] at this
    have := mul_le_mul_of_nonneg_left this hd0
    rw [shf]; linarith
  have hs2 : shf U z ≤ d * Real.log g' := by
    rw [shf]; exact mul_le_mul_of_nonneg_left (Real.log_le_log hl (hlen z)) hd0
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, h3, by rwa [inv_inv], ?_, h5, ?_, ?_, ?_, h10⟩, ?_, ?_, by omega, ?_, ?_, ?_⟩,
    h1, hv₀, by linarith, hL1, h18, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hz]; nlinarith
  · rw [div_le_iff₀ hG'] at h7 ⊢
    rw [hwd]; linarith
  · rw [ha]; exact ENNReal.ofReal_le_ofReal h8
  · rw [hb]; exact ENNReal.ofReal_le_ofReal h9
  · rw [hwd]; linarith
  · rw [rho, div_le_iff₀ hl]
    have h1 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ z ^ (p + 4))
    have e : z ^ (p + 4) * (z ^ p)⁻¹ = z ^ 4 := by rw [pow_add]; field_simp
    rw [e] at h1; linarith [sq_nonneg z]
  · rw [div_le_iff₀ hr'] at h13
    rw [oU, div_le_iff₀ hz]; linarith
  · rw [tp]; linarith
  · rw [tp]; nlinarith
  · rw [div_le_iff₀ (by positivity)] at h19; linarith
  · rw [div_le_iff₀ (by positivity)] at h21
    have := mul_le_mul_of_nonneg_left hzz (mul_pos hr hg).le
    linarith
  · have := mul_le_mul_of_nonneg_left hzz hg.le
    rw [hwd]; linarith

end Sink

end UniverseBirth
