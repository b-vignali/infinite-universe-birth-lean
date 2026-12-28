/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Outline

/-!
# Counting under a low ceiling: growth of `v` and geometry

An event under a translated low ceiling, in the future of a late event of a nearby cube, is under
the level `T` and near the origin: the far part of the ceiling plays no role there.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ}

lemma Uni.v_sub_ge (U : Uni d) {a b : ℝ} (h : a ≤ b) : U.g₀ * (b - a) ≤ U.v b - U.v a :=
  mul_sub_le_image_sub_of_le_deriv (fun x => (U.deriv_v x).differentiableAt)
    (fun x => by rw [(U.deriv_v x).deriv]; exact U.g_ge x) h

lemma Uni.v_strictMono (U : Uni d) : StrictMono U.v := fun a b h => by
  have h1 := U.v_sub_ge h.le
  have h2 := mul_pos U.g₀_pos (sub_pos.2 h)
  linarith

lemma Uni.v_continuous (U : Uni d) : Continuous U.v :=
  continuous_iff_continuousAt.2 fun x => (U.deriv_v x).continuousAt

/-- The last time, after `η₁`, at which the level is at most `a`. -/
lemma Uni.exists_top (U : Uni d) (a : ℝ) :
    ∃ T, U.η₁ ≤ T ∧ U.v T ≤ max a (U.v U.η₁) ∧ ∀ t, U.v t ≤ a → t ≤ T := by
  rcases le_or_gt a (U.v U.η₁) with h | h
  · exact ⟨U.η₁, le_rfl, le_max_right _ _, fun t ht => U.v_strictMono.le_iff_le.1 (ht.trans h)⟩
  · have h0 : 0 ≤ (a - U.v U.η₁) / U.g₀ := div_nonneg (by linarith) U.g₀_pos.le
    have h1 := U.v_sub_ge (a := U.η₁) (b := U.η₁ + (a - U.v U.η₁) / U.g₀) (by linarith)
    rw [add_sub_cancel_left, mul_div_cancel₀ _ U.g₀_pos.ne'] at h1
    obtain ⟨T, hT, hTa⟩ := intermediate_value_Icc
      (show U.η₁ ≤ U.η₁ + (a - U.v U.η₁) / U.g₀ by linarith) U.v_continuous.continuousOn
      (show a ∈ Icc _ _ from ⟨h.le, by linarith⟩)
    exact ⟨T, hT.1, hTa ▸ le_max_left _ _, fun t ht => U.v_strictMono.le_iff_le.1 (hTa ▸ ht)⟩

/-- A linear function of `N` with positive slope is eventually above `c (1 + √N)`. -/
lemma eventually_sqrt_lt {g : ℝ} (hg : 0 < g) (b c : ℝ) :
    ∀ᶠ N : ℝ in atTop, c * (1 + √N) < b + g * N := by
  have h1 : Tendsto (fun u : ℝ => u * (g * u + -c)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hg))
  have h2 := h1.comp Real.tendsto_sqrt_atTop
  filter_upwards [h2.eventually_gt_atTop (c - b), eventually_ge_atTop 0] with N h3 h4
  have h5 := Real.mul_self_sqrt h4
  simp only [Function.comp_apply] at h3
  nlinarith

/-- **Far events disappear.** -/
lemma Uni.low_geom (U : Uni d) (c s' : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ T, U.v T ≤ max L (U.v U.η₁) →
    ∀ (y y' : EuclideanSpace ℝ (Fin d)) (p z : Mink d), ‖y‖ ≤ L ^ 2 / 16 → ‖y'‖ ≤ L ^ 2 / 16 →
    ‖p.x - y‖ ≤ s' → -(L ^ 2 / 8) ≤ p.t → p ≤ z →
    (z.t ≤ T ∨ (L ^ 2 ≤ ‖z.x - y'‖ ∧ U.v z.t ≤ c * (1 + √‖z.x - y'‖))) →
    z.t ≤ T ∧ ‖z.x‖ ≤ L ^ 2 := by
  have hg := U.g₀_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_sqrt_lt (half_pos hg) (U.v 0) c)
  have hsq : Tendsto (fun L : ℝ => L ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hq : Tendsto (fun L : ℝ => L * (U.g₀ / 4 * L + -1)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity)))
  filter_upwards [hsq.eventually_ge_atTop N₀, hsq.eventually_ge_atTop (16 * s'),
    hq.eventually_ge_atTop (|U.v U.η₁| - U.v 0), eventually_ge_atTop 0] with L h1 h2 h3 hL0
  intro T hT y y' p z hy hy' hp hpt hpz hz
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have hpz : ‖z.x - p.x‖ ≤ z.t - p.t := hpz
  have hT4 : T ≤ L ^ 2 / 4 := by
    by_contra hc
    push Not at hc
    have h4 := U.v_sub_ge (a := 0) (b := T) (by linarith)
    have h5 : max L (U.v U.η₁) ≤ L + |U.v U.η₁| :=
      max_le (by linarith [abs_nonneg (U.v U.η₁)]) (by linarith [le_abs_self (U.v U.η₁)])
    have h6 := mul_lt_mul_of_pos_left hc hg
    nlinarith
  have hzT : z.t ≤ T := by
    rcases hz with hz | ⟨hz1, hz2⟩
    · exact hz
    · exfalso
      set N := ‖z.x - y'‖
      have h4 : N ≤ ‖z.x - p.x‖ + ‖p.x - y‖ + ‖y‖ + ‖y'‖ := by
        have e : z.x - y' = (z.x - p.x) + (p.x - y) + y - y' := by abel
        calc N = ‖(z.x - p.x) + (p.x - y) + y - y'‖ := by rw [← e]
          _ ≤ ‖(z.x - p.x) + (p.x - y) + y‖ + ‖y'‖ := norm_sub_le _ _
          _ ≤ _ := by gcongr; exact norm_add₃_le
      have h5 : N / 2 ≤ z.t := by linarith
      have h6 := U.v_sub_ge (a := 0) (b := z.t) (by linarith)
      have h7 := hN₀ N (h1.trans hz1)
      have h8 := mul_le_mul_of_nonneg_left h5 hg.le
      linarith
  refine ⟨hzT, ?_⟩
  have e : z.x = (z.x - p.x) + (p.x - y) + y := by abel
  have h4 : ‖z.x‖ ≤ ‖z.x - p.x‖ + ‖p.x - y‖ + ‖y‖ := by
    conv_lhs => rw [e]
    exact norm_add₃_le
  linarith

/-- The norm is at most `d` times a bound on the coordinates. -/
lemma norm_le_of_coord {w : EuclideanSpace ℝ (Fin d)} {a : ℝ} (h : ∀ i, |w i| ≤ a) :
    ‖w‖ ≤ d * a := by
  have h1 : w = ∑ i, EuclideanSpace.single i (w i) := by
    ext j
    simp [Finset.sum_apply]
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => a) fun i _ => ?_).trans ?_)
  · simpa using h i
  · simp

end UniverseBirth
