/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.CeilingRegion
public import UniverseBirth.Threshold.Birth.RadialSupersolution
public import UniverseBirth.Threshold.Birth.ScaleChange

/-!
# A ceiling at one scale

The supersolution is the sum of a small constant, of a kernel part `kp`, which is arbitrary, and of a
radial wall. The region `H = {t > t₀, |x| < ρ + (t - t₀)}` starts `m log J` below the level `Y`.
All the constants are independent of the universe and of the scale.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Stat

variable {d : ℕ}

/-- The constants of the ceilings, for the universes with the constants `g₀`, `g₁`, `Lg`. -/
structure Cst (d : ℕ) (g₀ g₁ Lg : ℝ) where
  (K δ K₁ lam c₂ : ℝ)
  g₀_pos : 0 < g₀
  g₀₁ : g₀ ≤ g₁
  small : Jet.Small d ((g₁⁻¹) ^ 2) ((g₀⁻¹) ^ 2) K δ K₁
  hlip : Lg * (g₀⁻¹) ^ 2 ≤ K₁
  K2 : 2 ≤ K
  δ2 : δ ≤ 1 / 2
  hc : 0 ≤ c₂
  lam_pos : 0 < lam
  lam_g : lam ≤ g₀
  lam_δ : 6 * lam ≤ δ / 2
  lam_d : 6 * ((g₀⁻¹) ^ 2 * d * lam) ≤ δ / 2

lemma exists_cst (d : ℕ) {g₀ g₁ Lg : ℝ} (h0 : 0 < g₀) (h1 : g₀ ≤ g₁) (hL : 0 ≤ Lg) (K₀ : ℝ)
    {c₂ : ℝ} (hc : 0 ≤ c₂) : ∃ P : Cst d g₀ g₁ Lg, P.c₂ = c₂ ∧ K₀ ≤ P.K := by
  have h2 : 0 < g₁ := h0.trans_le h1
  obtain ⟨s₀, hs₀⟩ : ∃ s, s = (g₁⁻¹) ^ 2 := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = (g₀⁻¹) ^ 2 := ⟨_, rfl⟩
  have p0 : 0 < s₀ := by rw [hs₀]; positivity
  have p1 : 0 < s₁ := by rw [hs₁]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 2 + |K₀| := ⟨_, rfl⟩
  have pK : 0 < K := by rw [hK]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 1 + K + s₁ + s₁ * d * K + s₁ ^ 2 * K + Lg * s₁ := ⟨_, rfl⟩
  have r1 : 0 ≤ s₁ * d * K := by positivity
  have r2 : 0 ≤ s₁ ^ 2 * K := by positivity
  have r3 : 0 ≤ Lg * s₁ := by positivity
  have k1 : 1 ≤ K₁ := by rw [hK₁]; linarith
  have k3 : K₁ ≤ K₁ ^ 3 := le_self_pow₀ k1 (by norm_num)
  have p3 : 0 < K₁ ^ 3 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (200 * K₁ ^ 3) := ⟨_, rfl⟩
  have pδ : 0 < δ := by rw [hδ]; positivity
  have eδ : 200 * K₁ ^ 3 * δ = 1 := by rw [hδ]; field_simp
  obtain ⟨lam, hl⟩ : ∃ lam, lam = min g₀ (δ / (12 * (1 + s₁ * d))) := ⟨_, rfl⟩
  have pl : 0 < lam := by rw [hl]; exact lt_min h0 (by positivity)
  have hl2 : lam * (12 * (1 + s₁ * d)) ≤ δ := by
    rw [← le_div_iff₀ (by positivity), hl]; exact min_le_right _ _
  have r4 : 0 ≤ s₁ * d * lam := by positivity
  exact ⟨⟨K, δ, K₁, lam, c₂, h0, h1, ⟨by rw [← hs₀]; exact p0, pδ, pK.le, k1, by rw [hK₁]; linarith,
    by rw [← hs₁, hK₁]; linarith, by rw [← hs₁, hK₁]; linarith, by rw [← hs₁, hK₁]; linarith, eδ.le⟩,
    by rw [← hs₁, hK₁]; linarith, by rw [hK]; linarith [abs_nonneg K₀], by nlinarith, hc, pl,
    by rw [hl]; exact min_le_left _ _, by linarith, by rw [← hs₁]; linarith⟩, rfl,
    by change K₀ ≤ K; rw [hK]; linarith [le_abs_self K₀]⟩

/-- `J` is large. -/
structure Large {g₀ g₁ Lg : ℝ} (P : Cst d g₀ g₁ Lg) (M : ℕ) (J : ℝ) : Prop where
  J2 : 2 ≤ J
  g₁J : g₁ ≤ J
  g₀J : g₀⁻¹ ≤ J
  LJ : Lg ≤ J
  KJ : P.K ≤ J
  expJ : 4 * Real.exp (g₁ + 2 * P.c₂ + 2) ≤ J
  timJ : ((M + 6 : ℕ) * Real.log J + P.c₂ + 1) / g₀ ≤ J
  volE : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ ENNReal.ofReal J
  volM : volume (Metric.ball (0 : Mink d) 1) ≤ ENNReal.ofReal J
  ρJ : 8 * (g₁ + 1) ≤ J
  δJ : J⁻¹ ≤ P.δ

lemma eventually_log_le {c : ℝ} (hc : 0 < c) : ∀ᶠ J : ℝ in atTop, Real.log J ≤ c * J := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop 1] with J h1 h2
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ J)] at h1
  exact (le_abs_self _).trans h1

lemma eventually_large {g₀ g₁ Lg : ℝ} (P : Cst d g₀ g₁ Lg) (M : ℕ) : ∀ᶠ J : ℝ in atTop, Large P M J := by
  have h0 := P.g₀_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal a :=
    ⟨_, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  obtain ⟨b, hb⟩ : ∃ a : ℝ, volume (Metric.ball (0 : Mink d) 1) = ENNReal.ofReal a :=
    ⟨_, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  have hM : (0 : ℝ) < (M + 6 : ℕ) := by positivity
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop g₁, eventually_ge_atTop g₀⁻¹,
    eventually_ge_atTop Lg, eventually_ge_atTop P.K, 
    eventually_ge_atTop (4 * Real.exp (g₁ + 2 * P.c₂ + 2)),
    eventually_log_le (show 0 < g₀ / (2 * (M + 6 : ℕ)) by positivity),
    eventually_ge_atTop (2 * (P.c₂ + 1) / g₀), eventually_ge_atTop a, eventually_ge_atTop b,
    eventually_ge_atTop (8 * (g₁ + 1)), eventually_ge_atTop P.δ⁻¹] with J j1 j2 j3 j4 j5 j7 j8 j9 j10 j11 j12 j13
  refine ⟨j1, j2, j3, j4, j5, j7, ?_, by rw [ha]; exact ENNReal.ofReal_le_ofReal j10,
    by rw [hb]; exact ENNReal.ofReal_le_ofReal j11, j12, inv_le_of_inv_le₀ P.small.δ_pos j13⟩
  rw [div_le_iff₀ h0] at j9 ⊢
  have h1 := mul_le_mul_of_nonneg_left j8 hM.le
  have e : ((M + 6 : ℕ) : ℝ) * (g₀ / (2 * (M + 6 : ℕ)) * J) = g₀ * J / 2 := by field_simp
  rw [e] at h1; linarith

/-- The data of a ceiling at the scale `J`, level `Y`, with a kernel part `kp`. -/
structure SLvl {g₀ g₁ Lg : ℝ} (P : Cst d g₀ g₁ Lg) (U : Uni d) (J Y t₀ ρ : ℝ) (kp : Jet d)
    (M r ck : ℕ) : Prop where
  big : Large P M J
  e₀ : U.g₀ = g₀
  e₁ : U.g₁ = g₁
  eL : U.Lg = Lg
  hη : U.η₁ ≤ t₀
  ht : U.v t₀ = Y - (M + 6 : ℕ) * Real.log J
  t₀J : |t₀| ≤ J
  ρ0 : 0 ≤ ρ
  ρr : ρ ≤ J ^ r
  r1 : 1 ≤ r
  gk : kp.Good (Y + P.c₂ + 1) ((g₁⁻¹) ^ 2) ((g₀⁻¹) ^ 2) P.K P.δ
  kf : ∀ v x, Y - (M + 6 : ℕ) * Real.log J ≤ v → v < Y + P.c₂ + 1 → kp.f v x ≤ J ^ ck

namespace Cst

variable {g₀ g₁ Lg : ℝ} (P : Cst d g₀ g₁ Lg)

/-- The radial wall, at the distance `ρ`. -/
noncomputable def wall (J Y ρ : ℝ) : Jet d :=
  rad (fun v => -(P.δ / 2 * (v - Y)) - P.lam * ρ + 6 * Real.log J) (fun _ => -(P.δ / 2)) (fun _ => 0)
    (fun u => P.lam * √(1 + u)) (fun u => P.lam / (2 * √(1 + u)))
    (fun u => -(P.lam / (4 * (1 + u) * √(1 + u)))) (P.δ / 4)

lemma wall_f (J Y ρ v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : (P.wall J Y ρ).f v x =
    Real.exp (-(P.δ / 2 * (v - Y)) - P.lam * ρ + 6 * Real.log J + P.lam * √(1 + ‖x‖ ^ 2)) := rfl

lemma good_wall (J Y ρ v₁ : ℝ) : (P.wall J Y ρ).Good v₁ ((g₁⁻¹) ^ 2) ((g₀⁻¹) ^ 2) P.K P.δ := by
  have hl := P.lam_pos
  have hδ := P.small.δ_pos
  have h1 := P.lam_δ
  have h2 := P.lam_d
  have h3 := P.δ2
  have h4 := P.K2
  have hl1 : P.lam ≤ 1 := by linarith
  have hq : P.lam ^ 2 + 2 * P.lam ≤ 3 * P.lam := by nlinarith
  refine good_rad (p := P.lam ^ 2) (q := P.lam ^ 2 + 2 * P.lam) (fun v => ?_) (fun v => hasDerivAt_const _ _)
    (fun u hu => (prof_wall hl.le u hu).1) (fun u hu => (prof_wall hl.le u hu).2.1)
    (fun u hu => (prof_wall hl.le u hu).2.2.1) (fun u hu => (prof_wall hl.le u hu).2.2.2)
    (sq_nonneg _) (by linarith) (fun v => ?_) (fun v => ?_) ?_ (fun v => ?_) ?_ (fun v => ?_) (by linarith)
  · refine (((((hasDerivAt_id v).sub_const Y).const_mul (P.δ / 2)).fun_neg.sub_const _).add_const _).congr_deriv ?_
    ring
  · have h5 : (g₀⁻¹) ^ 2 * (d * (P.lam ^ 2 + 2 * P.lam)) ≤ (g₀⁻¹) ^ 2 * (d * (3 * P.lam)) := by gcongr
    linarith
  · rw [abs_neg, abs_of_pos (by linarith)]; nlinarith
  · nlinarith
  · rw [abs_zero]; nlinarith
  · nlinarith
  · rw [abs_neg, abs_of_pos (by linarith)]; linarith

/-- The supersolution. -/
noncomputable def jet (J Y ρ : ℝ) (kp : Jet d) (M : ℕ) : Jet d :=
  (J ^ M)⁻¹ • Jet.const J⁻¹ Y + (kp + P.wall J Y ρ)

lemma jet_f (J Y ρ v : ℝ) (kp : Jet d) (M : ℕ) (x : EuclideanSpace ℝ (Fin d)) : (P.jet J Y ρ kp M).f v x =
    (J ^ M)⁻¹ * Real.exp (J⁻¹ * (Y - v)) + (kp.f v x + (P.wall J Y ρ).f v x) := rfl

lemma jet_S (J Y ρ v : ℝ) (kp : Jet d) (M : ℕ) (x : EuclideanSpace ℝ (Fin d)) : (P.jet J Y ρ kp M).S v x =
    (J ^ M)⁻¹ * (J⁻¹ * Real.exp (J⁻¹ * (Y - v))) + (kp.S v x + (P.wall J Y ρ).S v x) := rfl

/-- The duration of the region. -/
noncomputable def dur (M : ℕ) (J : ℝ) : ℝ := ((M + 6 : ℕ) * Real.log J + P.c₂ + 1) / g₀

end Cst

/-- The region where the ceiling matters. -/
def reg (d : ℕ) (t₀ ρ : ℝ) : Set (Mink d) := {z | t₀ < z.t ∧ ‖z.x‖ < ρ + (z.t - t₀)}

/-- The box where all the bounds hold. -/
def bx (U : Uni d) (t₀ v₂ ρ : ℝ) : Set (Mink d) := {z | t₀ ≤ z.t ∧ U.v z.t ≤ v₂ ∧ ‖z.x‖ ≤ ρ}

lemma isOpen_reg (t₀ ρ : ℝ) : IsOpen (reg d t₀ ρ) := by
  have ct : Continuous fun z : Mink d => z.t := continuous_fst
  have cx : Continuous fun z : Mink d => z.x := continuous_snd
  exact (isOpen_lt continuous_const ct).inter
    (isOpen_lt cx.norm (continuous_const.add (ct.sub continuous_const)))

lemma upper_reg (t₀ ρ : ℝ) : IsUpperSet (reg d t₀ ρ) := by
  intro z w hzw hz
  have h1 : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
  have h0 := norm_nonneg (w.x - z.x)
  have h2 : ‖w.x‖ ≤ ‖z.x‖ + ‖w.x - z.x‖ := by
    have := norm_add_le z.x (w.x - z.x); rwa [add_sub_cancel] at this
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

lemma convex_bx (U : Uni d) (t₀ v₂ ρ : ℝ) : Convex ℝ (bx U t₀ v₂ ρ) := by
  have hlt : IsLinearMap ℝ fun z : Mink d => z.t := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hlx : IsLinearMap ℝ fun z : Mink d => z.x := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have e : bx U t₀ v₂ ρ = {z : Mink d | t₀ ≤ z.t} ∩ ({z | U.v z.t ≤ v₂} ∩
      (fun z : Mink d => z.x) ⁻¹' Metric.closedBall 0 ρ) := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_closedBall_zero_iff]; exact Iff.rfl
  rw [e]
  refine (convex_halfSpace_ge (𝕜 := ℝ) (β := ℝ) hlt t₀).inter (Convex.inter ?_
    ((convex_closedBall _ _).is_linear_preimage hlx))
  have hm : Monotone U.v := U.v_strictMono.monotone
  have ho : ({a : ℝ | U.v a ≤ v₂}).OrdConnected := ⟨fun a _ b hb x hx => (hm hx.2).trans hb⟩
  exact ho.convex.is_linear_preimage hlt

namespace SLvl

variable {g₀ g₁ Lg : ℝ} {P : Cst d g₀ g₁ Lg} {U : Uni d} {J Y t₀ ρ : ℝ} {kp : Jet d} {M r ck : ℕ}
  (h : SLvl P U J Y t₀ ρ kp M r ck)
include h

lemma J0 : 0 < J := by linarith [h.big.J2]
lemma J1 : 1 ≤ J := by linarith [h.big.J2]
lemma log0 : 0 ≤ Real.log J := Real.log_nonneg h.J1
lemma pow_eq (n : ℕ) : J ^ n = Real.exp (n * Real.log J) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log h.J0, Real.rpow_natCast]
lemma ple {m n : ℕ} (hmn : m ≤ n) : J ^ m ≤ J ^ n := pow_le_pow_right₀ h.J1 hmn
lemma g₁0 : 0 < g₁ := P.g₀_pos.trans_le P.g₀₁

lemma expc {a : ℝ} (ha : a ≤ g₁ + 2 * P.c₂ + 2) : 4 * Real.exp a ≤ J :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ha) (by norm_num)).trans h.big.expJ

lemma good : (P.jet J Y ρ kp M).Good (Y + P.c₂ + 1) ((g₁⁻¹) ^ 2) ((g₀⁻¹) ^ 2) P.K P.δ := by
  have hδ := P.small.δ_pos
  have hJ := h.J0
  exact ((Jet.good_const Y (inv_pos.2 hJ).le h.big.δJ (by linarith [P.K2])).smul (by positivity)).add hδ.le
    (h.gk.add hδ.le (P.good_wall J Y ρ _))

lemma const_ge {v : ℝ} (hv : v < Y + P.c₂ + 1) : J⁻¹ ≤ Real.exp (J⁻¹ * (Y - v)) := by
  have hJ := h.J0
  have h1 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.J1
  have h2 := P.hc
  have h3 : 0 < J⁻¹ := inv_pos.2 hJ
  have h5 : Real.exp (-(P.c₂ + 1)) ≤ Real.exp (J⁻¹ * (Y - v)) := by
    refine Real.exp_le_exp.2 ?_
    by_cases h4 : v ≤ Y
    · have := mul_nonneg h3.le (sub_nonneg.2 h4); linarith
    · push Not at h4; nlinarith
  refine le_trans ?_ h5
  rw [Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have h1 := h.expc (a := P.c₂ + 1) (by have := h.g₁0; linarith)
  linarith [Real.exp_pos (P.c₂ + 1)]

lemma f_low {v : ℝ} (hv : v < Y + P.c₂ + 1) (x : EuclideanSpace ℝ (Fin d)) :
    (J ^ (M + 1))⁻¹ ≤ (P.jet J Y ρ kp M).f v x := by
  have hJ := h.J0
  rw [P.jet_f, pow_succ, mul_inv]
  have h1 := mul_le_mul_of_nonneg_left (h.const_ge hv) (inv_pos.2 (pow_pos hJ M)).le
  have h2 := h.gk.f_nonneg v hv x
  have h3 := (P.good_wall J Y ρ _).f_nonneg v hv x
  linarith

lemma S_low {v : ℝ} (hv : v < Y + P.c₂ + 1) (x : EuclideanSpace ℝ (Fin d)) :
    (J ^ (M + 2))⁻¹ ≤ (P.jet J Y ρ kp M).S v x := by
  have hJ := h.J0
  have e : (J ^ (M + 2))⁻¹ = (J ^ M)⁻¹ * (J⁻¹ * J⁻¹) := by rw [pow_add, mul_inv, sq, mul_inv]
  rw [P.jet_S, e]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.const_ge hv) (inv_pos.2 hJ).le)
    (inv_pos.2 (pow_pos hJ M)).le
  have h2 := h.gk.S_nonneg v hv x
  have h3 := (P.good_wall J Y ρ _).S_nonneg v hv x
  linarith

lemma v_ge {t : ℝ} (ht : t₀ ≤ t) : Y - (M + 6 : ℕ) * Real.log J ≤ U.v t := by
  rw [← h.ht]; exact U.v_strictMono.monotone ht

/-- The wall is at most a power of `J` in the box. -/
lemma wall_up {v : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hv : Y - (M + 6 : ℕ) * Real.log J ≤ v)
    (hx : ‖x‖ ≤ ρ + P.dur M J) : (P.wall J Y ρ).f v x ≤ J ^ (2 * (M + 6) + 7) := by
  have hl := P.lam_pos
  have hg := P.g₀_pos
  have hL := h.log0
  have hc := P.hc
  have hδ := P.small.δ_pos
  have hδ2 := P.δ2
  have hlδ := P.lam_δ
  have hx0 := norm_nonneg x
  have h1 : √(1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖ := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 : P.lam * √(1 + ‖x‖ ^ 2) ≤ P.lam * (1 + (ρ + P.dur M J)) :=
    mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hl.le
  have hD : 0 ≤ (M + 6 : ℕ) * Real.log J + P.c₂ + 1 := by positivity
  have h3 : P.lam * P.dur M J ≤ (M + 6 : ℕ) * Real.log J + P.c₂ + 1 := by
    rw [Cst.dur, ← mul_div_assoc, div_le_iff₀ hg, mul_comm]
    exact mul_le_mul_of_nonneg_left P.lam_g hD
  have h4 : P.δ / 2 * (Y - v) ≤ (M + 6 : ℕ) * Real.log J := by
    have h5 : 0 ≤ (M + 6 : ℕ) * Real.log J := by positivity
    have h6 := mul_le_mul_of_nonneg_left (show Y - v ≤ (M + 6 : ℕ) * Real.log J by linarith) (half_pos hδ).le
    have h7 := mul_le_mul_of_nonneg_right (show P.δ / 2 ≤ 1 by linarith) h5
    linarith
  have h5 := h.expc (a := P.c₂ + 2) (by have := h.g₁0; linarith)
  have h6 : Real.exp (P.c₂ + 2) ≤ J := by linarith [Real.exp_pos (P.c₂ + 2)]
  calc (P.wall J Y ρ).f v x ≤ Real.exp ((2 * (M + 6) + 6 : ℕ) * Real.log J + (P.c₂ + 2)) := by
        rw [P.wall_f]; refine Real.exp_le_exp.2 ?_
        push_cast at h3 h4 ⊢; linarith
    _ = J ^ (2 * (M + 6) + 6) * Real.exp (P.c₂ + 2) := by rw [Real.exp_add, h.pow_eq (2 * (M + 6) + 6)]
    _ ≤ J ^ (2 * (M + 6) + 6) * J := by have := h.J0; gcongr
    _ = _ := (pow_succ _ _).symm

/-- The box of the ceiling. -/
noncomputable abbrev box (_ : SLvl P U J Y t₀ ρ kp M r ck) : Set (Mink d) := bx U t₀ (Y + P.c₂ + 1 / 2) (ρ + P.dur M J)

lemma v_lt {z : Mink d} (hz : z ∈ h.box) : U.v z.t < Y + P.c₂ + 1 := by linarith [hz.2.1]

lemma f_up {z : Mink d} (hz : z ∈ h.box) : (P.jet J Y ρ kp M).f (U.v z.t) z.x ≤ J ^ (ck + 2 * M + 21) := by
  have hJ := h.J0
  have hv := h.v_ge hz.1
  rw [P.jet_f]
  have h1 := h.kf _ z.x hv (h.v_lt hz)
  have h2 := h.wall_up hv hz.2.2
  have h3 : (J ^ M)⁻¹ * Real.exp (J⁻¹ * (Y - U.v z.t)) ≤ J ^ (M + 6) := by
    have h4 : (J ^ M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.J1)
    have h5 : J⁻¹ * (Y - U.v z.t) ≤ (M + 6 : ℕ) * Real.log J := by
      have h6 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.J1
      have h7 := mul_le_mul_of_nonneg_left (show Y - U.v z.t ≤ (M + 6 : ℕ) * Real.log J by linarith) (inv_pos.2 hJ).le
      have h8 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (Nat.cast_nonneg (α := ℝ) (M + 6)) h.log0)
      linarith
    rw [h.pow_eq (M + 6)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le h4).trans (Real.exp_le_exp.2 h5)
  have k1 : J ^ ck ≤ J ^ (ck + 2 * M + 19) := h.ple (by omega)
  have k2 : J ^ (2 * (M + 6) + 7) ≤ J ^ (ck + 2 * M + 19) := h.ple (by omega)
  have k3 : J ^ (M + 6) ≤ J ^ (ck + 2 * M + 19) := h.ple (by omega)
  have k4 : J ^ (ck + 2 * M + 21) = J ^ 2 * J ^ (ck + 2 * M + 19) := by ring
  have k5 : 4 ≤ J ^ 2 := by nlinarith [h.big.J2]
  have k6 : 0 < J ^ (ck + 2 * M + 19) := by positivity
  nlinarith

lemma dur_le : 0 ≤ P.dur M J ∧ P.dur M J ≤ J :=
  ⟨div_nonneg (by have := h.log0; have := P.hc; positivity) P.g₀_pos.le, h.big.timJ⟩

lemma dur_ge {z : Mink d} (h1 : t₀ ≤ z.t) (h2 : U.v z.t ≤ Y + P.c₂ + 1) : z.t - t₀ ≤ P.dur M J := by
  have h3 := U.v_sub_ge h1
  rw [h.ht, h.e₀] at h3
  rw [Cst.dur, le_div_iff₀ P.g₀_pos]; linarith

lemma bdd_bx {z : Mink d} (hz : z ∈ h.box) : ‖z‖ ≤ J ^ (r + 2) := by
  have hJ := h.big.J2
  have hJ0 := h.J0
  have h1 := h.dur_le
  refine max_le ?_ ?_
  · change |z.t| ≤ _
    have h2 := h.dur_ge hz.1 (h.v_lt hz).le
    have h3 : |z.t| ≤ |t₀| + |z.t - t₀| := by
      have := abs_add_le t₀ (z.t - t₀); rwa [add_sub_cancel] at this
    rw [abs_of_nonneg (sub_nonneg.2 hz.1)] at h3
    have h4 := h.t₀J
    have h5 : J ^ 2 ≤ J ^ (r + 2) := h.ple (by omega)
    nlinarith
  · change ‖z.x‖ ≤ _
    have h2 := hz.2.2
    have h3 := h.ρr
    have h4 : J ^ 1 ≤ J ^ r := h.ple h.r1
    have h5 : J ^ (r + 2) = J ^ 2 * J ^ r := by ring
    have h6 : 0 < J ^ r := by positivity
    have h7 : 2 ≤ J ^ 2 := by nlinarith
    rw [pow_one] at h4
    nlinarith

/-- The configuration. -/
noncomputable def cfg : Cfg d where
  U := U
  F := P.jet J Y ρ kp M
  v₁ := Y + P.c₂ + 1
  s₀ := (g₁⁻¹) ^ 2
  s₁ := (g₀⁻¹) ^ 2
  K := P.K
  δ := P.δ
  K₁ := P.K₁
  J := J
  y := Y
  m₀ := (J ^ (M + 1))⁻¹
  k := ck + 2 * M + 21 + (r + 2) * (d + 1) + 1
  s := h.box
  m₀_pos := inv_pos.2 (pow_pos h.J0 _)
  f_low := fun v hv x => h.f_low hv x
  conv := convex_bx _ _ _ _
  good := h.good
  small := P.small
  hℓ := fun η => by
    have h1 := U.g₀_pos.trans_le (U.g_ge η)
    rw [← h.e₀, ← h.e₁]
    exact ⟨pow_le_pow_left₀ (inv_pos.2 (h1.trans_le (U.g_le η))).le (inv_anti₀ h1 (U.g_le η)) 2,
      pow_le_pow_left₀ (inv_pos.2 h1).le (inv_anti₀ U.g₀_pos (U.g_ge η)) 2⟩
  hlip := by rw [h.eL, h.e₀]; exact P.hlip
  J2 := h.big.J2
  g₁J := by rw [h.e₁]; exact h.big.g₁J
  g₀J := by rw [h.e₀]; exact h.big.g₀J
  LJ := by rw [h.eL]; exact h.big.LJ
  KJ := h.big.KJ
  lt := fun z hz => h.v_lt hz
  after := fun z hz => h.hη.trans hz.1
  f_ge := fun z hz => (inv_anti₀ (pow_pos h.J0 _) (h.ple (by omega))).trans (h.f_low (h.v_lt hz) z.x)
  f_le := fun z hz => (h.f_up hz).trans (h.ple (by omega))
  E_ge := fun z hz => by
    have h1 : (J ^ (M + 6))⁻¹ ≤ Real.exp (U.v z.t - Y) := by
      rw [h.pow_eq (M + 6), ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith [h.v_ge hz.1])
    exact (inv_anti₀ (pow_pos h.J0 _) (h.ple (by omega))).trans h1
  E_le := fun z hz => by
    have h1 := h.expc (a := U.v z.t - Y) (by have := h.g₁0; have := P.hc; linarith [hz.2.1])
    have h2 := Real.exp_pos (U.v z.t - Y)
    exact (by linarith : Real.exp (U.v z.t - Y) ≤ J).trans (le_self_pow₀ h.J1 (by omega))
  S_ge := fun z hz => (inv_anti₀ (pow_pos h.J0 _) (h.ple (by omega))).trans (h.S_low (h.v_lt hz) z.x)

lemma cfg_W (z : Mink d) : h.cfg.W z = Real.exp (U.v z.t - Y) / (P.jet J Y ρ kp M).f (U.v z.t) z.x := rfl

lemma reg_sub {z : Mink d} (hz : z ∈ reg d t₀ ρ) (hv : U.v z.t ≤ Y + P.c₂ + 1 / 2) : z ∈ h.box :=
  ⟨hz.1.le, hv, by have := h.dur_ge hz.1.le (by linarith); linarith [hz.2]⟩

lemma J5 {a : ℝ} (ha : a ≤ g₁ + 2 * P.c₂ + 2) : Real.exp a * (J ^ 5)⁻¹ ≤ (J ^ 4)⁻¹ / 4 := by
  have hJ := h.J0
  have h1 := h.expc ha
  have e : (J ^ 4)⁻¹ / 4 = J / 4 * (J ^ 5)⁻¹ := by field_simp
  rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Under the threshold near the bottom of the region. -/
lemma W_bottom {z : Mink d} (hv : U.v z.t < Y + P.c₂ + 1)
    (hz : U.v z.t ≤ Y - (M + 6 : ℕ) * Real.log J + g₁) : h.cfg.W z ≤ (J ^ 4)⁻¹ / 4 := by
  have hJ := h.J0
  have hf := h.f_low hv z.x
  have hm : 0 < (J ^ (M + 1))⁻¹ := by positivity
  rw [cfg_W, div_le_iff₀ (hm.trans_le hf)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  have h1 : Real.exp (U.v z.t - Y) ≤ Real.exp g₁ * (J ^ (M + 6))⁻¹ := by
    rw [h.pow_eq (M + 6), ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_right (h.J5 (a := g₁) (by have := P.hc; linarith)) hm.le
  refine le_trans (le_of_eq ?_) h2
  rw [mul_assoc, ← mul_inv, ← pow_add]; congr 3; ring

/-- Under the threshold near the side of the region. -/
lemma W_side {z : Mink d} (hz : U.v z.t ≤ Y + P.c₂) (hx : ρ - 2 ≤ ‖z.x‖) :
    h.cfg.W z ≤ (J ^ 4)⁻¹ / 4 := by
  have hJ := h.J0
  have hc := P.hc
  have hl := P.lam_pos
  have hδ := P.small.δ_pos
  have hδ2 := P.δ2
  have hlδ := P.lam_δ
  have hv : U.v z.t < Y + P.c₂ + 1 := by linarith
  have hw : Real.exp (P.δ / 2 * (Y - U.v z.t) - 2 * P.lam) * J ^ 6 ≤ (P.jet J Y ρ kp M).f (U.v z.t) z.x := by
    have h1 : ρ - 2 ≤ √(1 + ‖z.x‖ ^ 2) := hx.trans (Real.le_sqrt_of_sq_le (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 hl.le
    have h3 := h.gk.f_nonneg _ hv z.x
    have h4 : 0 ≤ (J ^ M)⁻¹ * Real.exp (J⁻¹ * (Y - U.v z.t)) := by positivity
    have h5 : Real.exp (P.δ / 2 * (Y - U.v z.t) - 2 * P.lam) * J ^ 6 ≤ (P.wall J Y ρ).f (U.v z.t) z.x := by
      rw [h.pow_eq 6, ← Real.exp_add, P.wall_f]
      refine Real.exp_le_exp.2 ?_
      push_cast; linarith
    rw [P.jet_f]; linarith
  have h0 : 0 < Real.exp (P.δ / 2 * (Y - U.v z.t) - 2 * P.lam) * J ^ 6 := by positivity
  rw [cfg_W, div_le_iff₀ (h0.trans_le hw)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  have h3 : Real.exp (U.v z.t - Y) ≤
      Real.exp (2 * P.c₂ + 1) * Real.exp (P.δ / 2 * (Y - U.v z.t) - 2 * P.lam) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  refine h3.trans ?_
  have h4 := h.expc (a := 2 * P.c₂ + 1) (by have := h.g₁0; linarith)
  have e : (J ^ 4)⁻¹ / 4 * (Real.exp (P.δ / 2 * (Y - U.v z.t) - 2 * P.lam) * J ^ 6) =
      J ^ 2 / 4 * Real.exp (P.δ / 2 * (Y - U.v z.t) - 2 * P.lam) := by field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  nlinarith [h.J1]

lemma margin {z : Mink d} (hz : z ∈ reg d t₀ ρ) (hv : U.v z.t ≤ Y + P.c₂)
    (hW : (J ^ 4)⁻¹ / 2 < h.cfg.W z) {w : Mink d} (hw : ‖w - z‖ ≤ 1 / (2 * (g₁ + 1))) :
    w ∈ reg d t₀ ρ ∩ h.box := by
  have hJ := h.J0
  have hg1 := h.g₁0
  have hp : 0 < (J ^ 4)⁻¹ := by positivity
  have hle : 1 / (2 * (g₁ + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have ht : |w.t - z.t| ≤ 1 / (2 * (g₁ + 1)) :=
    (norm_fst_le (w - z : ℝ × EuclideanSpace ℝ (Fin d))).trans hw
  have hx : ‖w.x - z.x‖ ≤ 1 / 2 :=
    ((norm_snd_le (w - z : ℝ × EuclideanSpace ℝ (Fin d))).trans hw).trans hle
  have hvle : ∀ {a b : ℝ}, a ≤ b → U.v b - U.v a ≤ g₁ * (b - a) := fun {a b} hab =>
    image_sub_le_mul_sub_of_deriv_le (fun x => (U.deriv_v x).differentiableAt)
      (fun x => by rw [(U.deriv_v x).deriv, ← h.e₁]; exact U.g_le x) hab
  have h1 : t₀ + 1 < z.t := by
    by_contra h2
    push Not at h2
    have h3 := hvle hz.1.le
    have h4 : g₁ * (z.t - t₀) ≤ g₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) hg1.le
    have := h.W_bottom (z := z) (by linarith) (by rw [← h.ht]; linarith)
    linarith
  have h2 : ‖z.x‖ < ρ - 2 := by
    by_contra h3
    push Not at h3
    have := h.W_side hv h3
    linarith
  have ht' := abs_le.1 ht
  have hw1 : w ∈ reg d t₀ ρ := by
    refine ⟨by linarith, ?_⟩
    have h4 : ‖w.x‖ ≤ ‖z.x‖ + ‖w.x - z.x‖ := by
      have := norm_add_le z.x (w.x - z.x); rwa [add_sub_cancel] at this
    linarith
  refine ⟨hw1, h.reg_sub hw1 ?_⟩
  have hg : g₁ * (1 / (2 * (g₁ + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  rcases le_total w.t z.t with h5 | h5
  · have := U.v_strictMono.monotone h5; linarith
  · have h6 := hvle h5
    have h7 := mul_le_mul_of_nonneg_left (show w.t - z.t ≤ 1 / (2 * (g₁ + 1)) by linarith) hg1.le
    linarith

/-- The region of the ceiling. -/
noncomputable def region : h.cfg.Reg where
  H := reg d t₀ ρ
  vb := Y + P.c₂
  ρ := 1 / (2 * (g₁ + 1))
  γ := (J ^ 4)⁻¹
  R := J ^ (r + 2)
  openH := isOpen_reg _ _
  upperH := upper_reg _ _
  hs := fun z hz hv => h.reg_sub hz (hv.trans (by linarith))
  γ_pos := by have := h.J0; positivity
  ρ_pos := by have := h.g₁0; positivity
  vb_lt := by change Y + P.c₂ < Y + P.c₂ + 1; linarith
  margin := fun z hz hv hW w hw => h.margin hz hv hW hw
  R_nonneg := by have := h.J0; positivity
  bdd := fun z hz => h.bdd_bx hz
  R_le := by
    have hJ := h.big.J2
    have h1 : 1 ≤ J ^ (r + 2) := one_le_pow₀ (by linarith)
    calc J ^ (r + 2) + 1 ≤ J ^ (r + 2 + 1) := by rw [pow_succ J (r + 2)]; nlinarith
      _ ≤ _ := h.ple (by change r + 2 + 1 ≤ ck + 2 * M + 21 + (r + 2) * (d + 1) + 1; nlinarith)
  sect := by
    have hJ := h.J0
    rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    refine (mul_le_mul_right h.big.volE _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← pow_mul, ← pow_succ]
    exact h.ple (by change (r + 2) * d + 1 ≤ ck + 2 * M + 21 + (r + 2) * (d + 1) + 1; nlinarith)
  vol := by
    have hJ := h.J0
    have h1 : h.box ⊆ Metric.closedBall (0 : Mink d) (J ^ (r + 2)) := fun z hz => by
      rw [mem_closedBall_zero_iff]; exact h.bdd_bx hz
    refine (measure_mono h1).trans ?_
    have hr : Module.finrank ℝ (Mink d) = d + 1 := by
      change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1
      rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self, add_comm]
    rw [Measure.addHaar_closedBall _ _ (by positivity), hr]
    refine (mul_le_mul_right h.big.volM _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← pow_mul, ← pow_succ]
    exact h.ple (by change (r + 2) * (d + 1) + 1 ≤ ck + 2 * M + 21 + (r + 2) * (d + 1) + 1; omega)

/-- **The ceiling at the scale `J`, level `Y`**, for each measure `ν` that agrees with the volume of the
universe in the window. -/
theorem exists_ceil (ν : Measure (Mink d)) (hν : ν ≪ volume)
    (hW : ∀ A ⊆ {z : Mink d | t₀ ≤ z.t ∧ U.v z.t ≤ Y + P.c₂ + 1 / 2}, MeasurableSet A → ν A = U.μ A) :
    ∃ S : Ceil d (J ^ (12 * (ck + 2 * M + 21 + (r + 2) * (d + 1) + 1) + 40)) (Real.exp Y), S.μ = ν ∧
    S.D = {z | z ∈ reg d t₀ ρ ∧ U.v z.t ≤ Y + P.c₂ ∧
      Real.exp (U.v z.t - Y) / (P.jet J Y ρ kp M).f (U.v z.t) z.x ≤ 1} ∧
    ∀ z ∈ S.D, S.U z = Real.exp (U.v z.t - Y) / (P.jet J Y ρ kp M).f (U.v z.t) z.x - (J ^ 4)⁻¹ / 2 := by
  have hJ := h.J0
  have hg1 := h.g₁0
  have hρ : 4 / h.region.Λ ≤ h.region.ρ := by
    change 4 / J ^ (12 * (ck + 2 * M + 21 + (r + 2) * (d + 1) + 1) + 40) ≤ 1 / (2 * (g₁ + 1))
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : J ≤ J ^ (12 * (ck + 2 * M + 21 + (r + 2) * (d + 1) + 1) + 40) := le_self_pow₀ h.J1 (by omega)
    linarith [h.big.ρJ]
  obtain ⟨S, h1, h2, h3⟩ := exists_withMeasure h.region hρ ν
    (fun A hA hm => hW A (fun z hz => ⟨(hA hz).1, (hA hz).2.1⟩) hm) hν
  refine ⟨S, h1, h2, fun z hz => ?_⟩
  rw [h2] at hz
  rw [h3]; exact h.region.V_eq_of hz.1 hz.2.1

end SLvl

end Stat

end UniverseBirth
