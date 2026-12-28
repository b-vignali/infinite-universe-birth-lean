/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.CeilingHypotheses

/-!
# The ceilings at the scale `J`, level `y`

The supersolution is the sum of a small constant, of a kernel part `kp`, and of a wall around the
positions of size `3 J² / 2`. The region `H` starts `4 log J` below the level `y`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

variable {d : ℕ}

/-- The constants of the ceilings. -/
structure Par (U : Uni d) where
  (K δ K₁ c₂ : ℝ)
  small : Jet.Small d ((U.g₁⁻¹) ^ 2) ((U.g₀⁻¹) ^ 2) K δ K₁
  hlip : U.Lg * (U.g₀⁻¹) ^ 2 ≤ K₁
  K2 : 2 ≤ K
  δ2 : δ ≤ 1 / 2
  δg : δ ≤ U.g₀ / 2
  sδ : (U.g₀⁻¹) ^ 2 * δ ≤ 1
  hc : 0 ≤ c₂
  one_le_d : 1 ≤ d

/-- `J` is large. -/
structure Big {U : Uni d} (P : Par U) (J : ℝ) : Prop where
  J2 : 2 ≤ J
  g₁J : U.g₁ ≤ J
  g₀J : U.g₀⁻¹ ≤ J
  LJ : U.Lg ≤ J
  KJ : P.K ≤ J
  dJ : (d : ℝ) ≤ J
  expJ : 4 * Real.exp (U.g₁ + 2 * P.c₂ + 2) ≤ J
  logJ : 4 * Real.log J + |U.v U.η₁| ≤ J / 3
  posJ : 6 * Real.log J / P.δ + (4 * Real.log J + P.c₂ + 1) / U.g₀ ≤ J ^ 2 / 2
  timJ : |U.η₁| + (J + P.c₂ + 1 + |U.v U.η₁|) / U.g₀ ≤ J ^ 2
  volE : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ ENNReal.ofReal J
  volM : volume (Metric.ball (0 : Mink d) 1) ≤ ENNReal.ofReal J
  ρJ : 8 * (U.g₁ + 1) ≤ J
  δJ : J⁻¹ ≤ P.δ

lemma exists_par (U : Uni d) (hd : 1 ≤ d) (c₂ : ℝ) (hc : 0 ≤ c₂) : ∃ P : Par U, P.c₂ = c₂ ∧
    8 * (U.g₀⁻¹) ^ 2 ≤ P.K * (U.g₁⁻¹) ^ 2 ∧ 8 ≤ P.K * (U.g₁⁻¹) ^ 2 := by
  have h0 := U.g₀_pos
  have h1 : 0 < U.g₁ := h0.trans_le ((U.g_ge 0).trans (U.g_le 0))
  have hL : 0 ≤ U.Lg := by
    have := (abs_nonneg _).trans (U.g_lip 1 0); simpa using this
  obtain ⟨s₀, hs₀⟩ : ∃ s, s = (U.g₁⁻¹) ^ 2 := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = (U.g₀⁻¹) ^ 2 := ⟨_, rfl⟩
  have p0 : 0 < s₀ := by rw [hs₀]; positivity
  have p1 : 0 < s₁ := by rw [hs₁]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 2 + 8 * s₁ / s₀ + 8 / s₀ := ⟨_, rfl⟩
  have q1 : 0 < 8 * s₁ / s₀ := by positivity
  have q2 : 0 < 8 / s₀ := by positivity
  have pK : 0 < K := by rw [hK]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 1 + K + s₁ + s₁ * d * K + s₁ ^ 2 * K + U.Lg * s₁ + U.g₀⁻¹ := ⟨_, rfl⟩
  have r1 : 0 ≤ s₁ * d * K := by positivity
  have r2 : 0 ≤ s₁ ^ 2 * K := by positivity
  have r3 : 0 ≤ U.Lg * s₁ := by positivity
  have r4 : 0 < U.g₀⁻¹ := by positivity
  have k1 : 1 ≤ K₁ := by rw [hK₁]; linarith
  have k3 : K₁ ≤ K₁ ^ 3 := le_self_pow₀ k1 (by norm_num)
  have p3 : 0 < K₁ ^ 3 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (200 * K₁ ^ 3) := ⟨_, rfl⟩
  have pδ : 0 < δ := by rw [hδ]; positivity
  have eδ : 200 * K₁ ^ 3 * δ = 1 := by rw [hδ]; field_simp
  have hKδ : K₁ * δ ≤ 1 / 200 := by nlinarith
  refine ⟨⟨K, δ, K₁, c₂, ⟨by rw [← hs₀]; exact p0, pδ, pK.le, k1, by rw [hK₁]; linarith,
    by rw [← hs₁, hK₁]; linarith, by rw [← hs₁, hK₁]; linarith, by rw [← hs₁, hK₁]; linarith, eδ.le⟩,
    by rw [← hs₁, hK₁]; linarith, by rw [hK]; linarith, by nlinarith, ?_, ?_, hc, hd⟩, rfl, ?_, ?_⟩
  · have h2 : U.g₀⁻¹ * δ ≤ 1 / 200 := le_trans (mul_le_mul_of_nonneg_right (by rw [hK₁]; linarith) pδ.le) hKδ
    have h3 := mul_le_mul_of_nonneg_left h2 h0.le
    have e : U.g₀ * (U.g₀⁻¹ * δ) = δ := by field_simp
    rw [e] at h3; linarith
  · rw [← hs₁]
    exact (mul_le_mul_of_nonneg_right (by rw [hK₁]; linarith) pδ.le).trans (hKδ.trans (by norm_num))
  · change 8 * (U.g₀⁻¹) ^ 2 ≤ K * (U.g₁⁻¹) ^ 2
    rw [← hs₁, ← hs₀, hK]
    have : (2 + 8 * s₁ / s₀ + 8 / s₀) * s₀ = 2 * s₀ + 8 * s₁ + 8 := by field_simp
    rw [this]; linarith
  · change 8 ≤ K * (U.g₁⁻¹) ^ 2
    rw [← hs₀, hK]
    have : (2 + 8 * s₁ / s₀ + 8 / s₀) * s₀ = 2 * s₀ + 8 * s₁ + 8 := by field_simp
    rw [this]; linarith

lemma eventually_big {U : Uni d} (P : Par U) : ∀ᶠ J : ℝ in atTop, Big P J := by
  have h0 := U.g₀_pos
  have hlog : ∀ c : ℝ, 0 < c → ∀ᶠ J : ℝ in atTop, Real.log J ≤ c * J := fun c hc => by
    filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop 1] with J h1 h2
    rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ J)] at h1
    exact (le_abs_self _).trans h1
  have hvE : ∃ a : ℝ, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal a :=
    ⟨_, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  have hvM : ∃ a : ℝ, volume (Metric.ball (0 : Mink d) 1) = ENNReal.ofReal a :=
    ⟨_, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  obtain ⟨a, ha⟩ := hvE
  obtain ⟨b, hb⟩ := hvM
  have hδ := P.small.δ_pos
  obtain ⟨c, hc⟩ : ∃ c, c = (P.c₂ + 1) / U.g₀ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = |U.η₁| + (P.c₂ + 1 + |U.v U.η₁|) / U.g₀ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 6 / P.δ + 4 / U.g₀ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop U.g₁, eventually_ge_atTop U.g₀⁻¹,
    eventually_ge_atTop U.Lg, eventually_ge_atTop P.K, eventually_ge_atTop (d : ℝ),
    eventually_ge_atTop (4 * Real.exp (U.g₁ + 2 * P.c₂ + 2)), hlog (1 / 24) (by norm_num),
    eventually_ge_atTop (6 * |U.v U.η₁|), hlog m⁻¹ (by positivity), eventually_ge_atTop (4 * |c| + 4),
    eventually_ge_atTop (2 * |e| + 2 * U.g₀⁻¹ + 2), eventually_ge_atTop a, eventually_ge_atTop b,
    eventually_ge_atTop (8 * (U.g₁ + 1)), eventually_ge_atTop P.δ⁻¹] with J j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  refine ⟨j1, j2, j3, j4, j5, j6, j7, by linarith, ?_, ?_, by rw [ha]; exact ENNReal.ofReal_le_ofReal j13,
    by rw [hb]; exact ENNReal.ofReal_le_ofReal j14, j15,
    inv_le_of_inv_le₀ hδ j16⟩
  · have e1 : 6 * Real.log J / P.δ + (4 * Real.log J + P.c₂ + 1) / U.g₀ = m * Real.log J + c := by
      rw [hm, hc]; field_simp; ring
    rw [e1]
    have h1 := mul_le_mul_of_nonneg_left j10 hm0.le
    rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at h1
    have h2 := le_abs_self c
    have h3 := abs_nonneg c
    nlinarith
  · have e1 : |U.η₁| + (J + P.c₂ + 1 + |U.v U.η₁|) / U.g₀ = e + U.g₀⁻¹ * J := by
      rw [he]; field_simp; ring
    rw [e1]
    have h2 := le_abs_self e
    have h3 := abs_nonneg e
    have h4 : 0 < U.g₀⁻¹ := by positivity
    nlinarith

namespace Par

variable {U : Uni d} (P : Par U)

/-- The rate of the wall. -/
noncomputable def l : ℝ := P.δ / 2

lemma l_pos : 0 < P.l := by have := P.small.δ_pos; rw [l]; linarith
lemma l_le : P.l ≤ 1 / 4 := by have := P.δ2; rw [l]; linarith
lemma l_div : P.l / U.g₀ ≤ 1 / 4 := by
  have h := U.g₀_pos
  rw [div_le_iff₀ h, l]; have := P.δg; linarith

/-- The wall. -/
noncomputable def walls (J : ℝ) : Jet d :=
  Real.exp (-(3 / 2 * P.l * J ^ 2)) • Jet.sum Finset.univ.toList fun i => Jet.wall P.l P.l J i

lemma walls_f (J v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : (P.walls J).f v x =
    Real.exp (-(3 / 2 * P.l * J ^ 2)) * ∑ i, Real.exp (P.l * (J - v)) * Real.cosh (P.l * x i) := by
  rw [walls, Jet.smul_f, Jet.sum_f, Finset.sum_map_toList]; rfl

/-- The supersolution. -/
noncomputable def jet (J : ℝ) (kp : Jet d) : Jet d := J⁻¹ • Jet.const J⁻¹ J + (kp + P.walls J)

lemma good_walls (J v₁ : ℝ) :
    (P.walls J).Good v₁ ((U.g₁⁻¹) ^ 2) ((U.g₀⁻¹) ^ 2) P.K P.δ := by
  have hδ := P.small.δ_pos
  refine (Jet.good_sum _ _ hδ.le fun i _ => ?_).smul (Real.exp_pos _).le
  refine Jet.good_wall J i (sq_nonneg _) hδ (P.δ2.trans (by norm_num)) P.K2 ?_ ?_ ?_ P.l_pos.le
  · rw [l]; ring
  · rw [l]; linarith
  · have := P.sδ; rw [l]; nlinarith [sq_nonneg (U.g₀⁻¹)]

lemma good_jet {J : ℝ} (hJ : Big P J) {v₁ : ℝ} {kp : Jet d}
    (hk : kp.Good v₁ ((U.g₁⁻¹) ^ 2) ((U.g₀⁻¹) ^ 2) P.K P.δ) :
    (P.jet J kp).Good v₁ ((U.g₁⁻¹) ^ 2) ((U.g₀⁻¹) ^ 2) P.K P.δ := by
  have hδ := P.small.δ_pos
  have hJ0 : 0 < J := by linarith [hJ.J2]
  exact ((Jet.good_const J (inv_pos.2 hJ0).le hJ.δJ (by linarith [P.K2])).smul (inv_pos.2 hJ0).le).add hδ.le
    (hk.add hδ.le (P.good_walls J v₁))

lemma jet_f (J v : ℝ) (kp : Jet d) (x : EuclideanSpace ℝ (Fin d)) : (P.jet J kp).f v x =
    J⁻¹ * Real.exp (J⁻¹ * (J - v)) + (kp.f v x + (P.walls J).f v x) := rfl

lemma jet_S (J v : ℝ) (kp : Jet d) (x : EuclideanSpace ℝ (Fin d)) : (P.jet J kp).S v x =
    J⁻¹ * (J⁻¹ * Real.exp (J⁻¹ * (J - v))) + (kp.S v x + (P.walls J).S v x) := rfl

end Par

end UniverseBirth
