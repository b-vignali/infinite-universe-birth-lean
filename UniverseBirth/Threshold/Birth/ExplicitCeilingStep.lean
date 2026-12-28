/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.OriginalCoordinates

/-!
# One step under the explicit ceiling
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

namespace Stat

variable {d : ℕ}

/-- The constants of the explicit ceiling. -/
structure Dat (U : Reg d) where
  P : RCst U
  c : ℝ
  p : ℕ
  hc : 0 ≤ c
  hK : 2 * G₁ U ^ 4 ≤ P.K
  c1 : 2 * G₁ U ^ 4 * (d * ((d + 1) ^ 2 + 3 * (d + 1))) ≤ c
  c2 : 2 * G₁ U ^ 2 * (d + 1) ^ 2 ≤ P.δ * c
  c3 : 2 * G₁ U ^ 2 * ((d + 1) ^ 2 + 3 * (d + 1)) ≤ P.K * c
  hc₂ : P.c₂ = c * (U.tail U.η₁).toReal + 1
  p1 : 1 ≤ p
  hp : ∀ᶠ y : ℝ in atTop, (y ^ p)⁻¹ ≤ U.len y

/-- The exponent of the small constant. -/
def Mx (d : ℕ) : ℕ := 9 * (d + 1) + 5

lemma exists_dat (U : Reg d) : Nonempty (Dat U) := by
  have hG := G₁_pos U
  have hG1 := one_le_G₁ U
  obtain ⟨P, -, hK⟩ := exists_cst d (g₀ := (G₁ U)⁻¹) (g₁ := G₁ U) (Lg := Lgr U) (inv_pos.2 hG)
    ((inv_le_one_of_one_le₀ hG1).trans hG1) (by unfold Lgr; positivity) (2 * G₁ U ^ 4) (c₂ := 0) le_rfl
  obtain ⟨p, p1, hp⟩ := len_ge U
  have hδ := P.small.δ_pos
  have hK0 : 0 < P.K := by linarith [P.K2]
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * G₁ U ^ 4 * (d * (((d : ℝ) + 1) ^ 2 + 3 * (d + 1))) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = 2 * G₁ U ^ 2 * ((d : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ a, a = 2 * G₁ U ^ 2 * (((d : ℝ) + 1) ^ 2 + 3 * (d + 1)) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have e0 : 0 ≤ e := by rw [he]; positivity
  have hc : 0 ≤ a + b / P.δ + e / P.K := by positivity
  refine ⟨{ P := { P with c₂ := (a + b / P.δ + e / P.K) * (U.tail U.η₁).toReal + 1, hc := by positivity }
            c := a + b / P.δ + e / P.K, p := p, hc := hc, hK := hK, c1 := ?_, c2 := ?_, c3 := ?_, hc₂ := rfl, p1 := p1
            hp := hp }⟩
  · rw [← ha]; have : 0 ≤ b / P.δ + e / P.K := by positivity
    linarith
  · change _ ≤ P.δ * _
    rw [← hb]
    have e1 : P.δ * (a + b / P.δ + e / P.K) = b + P.δ * (a + e / P.K) := by field_simp; ring
    rw [e1]; have : 0 ≤ P.δ * (a + e / P.K) := by positivity
    linarith
  · change _ ≤ P.K * _
    rw [← he]
    have e1 : P.K * (a + b / P.δ + e / P.K) = e + P.K * (a + b / P.δ) := by field_simp; ring
    rw [e1]; have : 0 ≤ P.K * (a + b / P.δ) := by positivity
    linarith

variable {U : Reg d}

/-- `z` is large. -/
structure Nice (D : Dat U) (z : ℝ) : Prop where
  win : Win U z
  large : Large D.P (Mx d) z
  z30 : 30 ≤ z
  hcz : D.P.c₂ + 2 ≤ z / 2
  hlog : (Mx d + 6 : ℕ) * Real.log z ≤ z / 2
  log1 : 1 ≤ Real.log z
  len1 : U.len z ≤ 1
  c4 : D.c * G₁ U ^ 2 * U.len z ^ 2 ≤ 1
  c5 : D.c * U.len z ^ 2 ≤ D.P.δ
  c6 : 2 * G₁ U ^ 2 * (D.c * G₁ U ^ 4 * U.len z ^ 2 + 4 * Lgr U / z) ≤ D.P.δ
  kexp : Real.exp (D.c * (U.tail U.η₁).toReal + 1) ≤ z
  lenp : (z ^ D.p)⁻¹ ≤ U.len z
  dlog : d * D.p * Real.log z ≤ z / 2
  far : 33 ≤ U.g₀ ^ 3 * z
  wallc : (2 * Mx d + 12) * Real.log z + D.P.lam ≤ D.P.lam * z ^ 2
  cnt : (Mx d + 6 : ℕ) * Real.log z + D.P.c₂ + 1 ≤ U.g₀ * z ^ 2

lemma mul_log_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) : ∀ᶠ z : ℝ in atTop, A * Real.log z ≤ B * z := by
  filter_upwards [eventually_log_le (show 0 < B / (A + 1) by positivity), eventually_ge_atTop 1] with z h h1
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ A + 1)
  have e : (A + 1) * (B / (A + 1) * z) = B * z := by field_simp
  rw [e] at h2
  have := Real.log_nonneg h1; linarith

lemma len_small (hT : U.tail U.η₁ < ∞) {η : ℝ} (hη : 0 < η) : ∀ᶠ z : ℝ in atTop, U.len z ^ 2 ≤ η := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2 * U.v U.η₁),
    eventually_ge_atTop (G₁ U ^ 2 * (U.tail U.η₁).toReal / η)] with z h1 h2 h3
  have hw : Win U z := ⟨h1, by linarith⟩
  refine (len_sq_le hw hT).trans ?_
  rw [div_le_iff₀ hη] at h3
  rw [div_le_iff₀ hw.y0]; linarith

lemma eventually_nice (hT : U.tail U.η₁ < ∞) (D : Dat U) : ∀ᶠ z : ℝ in atTop, Nice D z := by
  have hG := G₁_pos U
  have hδ := D.P.small.δ_pos
  have hg := U.g₀_pos
  have hl := D.P.lam_pos
  have hc := D.hc
  have hLg : 0 ≤ Lgr U := by unfold Lgr; positivity
  have small : ∀ {A B : ℝ}, 0 ≤ A → 0 < B → ∀ᶠ z : ℝ in atTop, A * U.len z ^ 2 ≤ B := fun {A B} hA hB => by
    filter_upwards [len_small hT (show 0 < B / (A + 1) by positivity)] with z h
    have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ A + 1)
    rw [mul_div_cancel₀ _ (by linarith : A + 1 ≠ 0)] at h2
    have := sq_nonneg (U.len z); linarith
  filter_upwards [eventually_ge_atTop 30, eventually_ge_atTop (2 * U.v U.η₁), eventually_large D.P (Mx d),
    eventually_ge_atTop (2 * (D.P.c₂ + 2)), mul_log_le (Nat.cast_nonneg (Mx d + 6)) (one_half_pos (α := ℝ)),
    eventually_ge_atTop (Real.exp 1), small zero_le_one one_pos,
    small (A := D.c * G₁ U ^ 2) (by positivity) one_pos, small hc hδ,
    small (A := 2 * G₁ U ^ 2 * (D.c * G₁ U ^ 4)) (by positivity) (half_pos hδ),
    eventually_ge_atTop (2 * (2 * G₁ U ^ 2 * (4 * Lgr U)) / D.P.δ),
    eventually_ge_atTop (Real.exp (D.c * (U.tail U.η₁).toReal + 1)), D.hp,
    mul_log_le (show (0 : ℝ) ≤ d * D.p by positivity) (one_half_pos (α := ℝ)),
    eventually_ge_atTop (33 / U.g₀ ^ 3), 
    mul_log_le (show (0 : ℝ) ≤ 2 * Mx d + 12 by positivity) (half_pos hl),
    mul_log_le (Nat.cast_nonneg (Mx d + 6)) (half_pos hg), eventually_ge_atTop (2 * (D.P.c₂ + 1) / U.g₀)]
    with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have hz : 0 < z := by linarith
  have hzz : z ≤ z ^ 2 := by nlinarith
  refine ⟨⟨by linarith, by linarith⟩, h3, h1, by linarith, by linarith, ?_, ?_, h8, h9, ?_, h12, h13, by linarith, ?_, ?_, ?_⟩
  · rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) h6
  · rw [one_mul] at h7; nlinarith [U.len_pos z]
  · rw [div_le_iff₀ hδ] at h11
    have e : 2 * G₁ U ^ 2 * (4 * Lgr U / z) ≤ D.P.δ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hz]; linarith
    linarith
  · rw [div_le_iff₀ (by positivity)] at h15; linarith
  · have h19 := mul_le_mul_of_nonneg_left hzz hl.le
    have h20 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ z by linarith) hl.le
    linarith
  · rw [div_le_iff₀ hg] at h18
    have h19 := mul_le_mul_of_nonneg_left hzz hg.le
    linarith

/-- The top level. -/
noncomputable def top (z : ℝ) : ℝ := z + 1 / z
/-- The radius of the wall. -/
noncomputable def rho (U : Reg d) (z : ℝ) : ℝ := (z ^ 4 - z ^ 2) / U.len z

/-- The kernel part. -/
noncomputable abbrev Dat.kp (D : Dat U) (z : ℝ) : Jet d := ker U D.c z (z ^ 4)⁻¹
/-- The region. -/
noncomputable abbrev Dat.H (_ : Dat U) (z : ℝ) : Set (Mink d) := hreg U (Mx d) z (top z) (rho U z)
/-- The points under the ceiling. -/
noncomputable abbrev Dat.R (D : Dat U) (z : ℝ) : Set (Mink d) := rreg U D.P z (top z) (rho U z) (D.kp z) (Mx d)
/-- The ceiling. -/
noncomputable abbrev Dat.W (D : Dat U) (z : ℝ) (q : Mink d) : ℝ :=
  Real.exp (U.v q.t - top z) / sup U D.P z (top z) (rho U z) (D.kp z) (Mx d) q

section Fixed

variable {D : Dat U} {z : ℝ} (hz : Nice D z) (hT : U.tail U.η₁ < ∞)
include hz

lemma Nice.z0 : 0 < z := by linarith [hz.z30]

lemma top_bd : z ≤ top z ∧ top z ≤ z + 1 := by
  have h := hz.z0
  have h1 : 1 / z ≤ 1 := (div_le_one h).2 (by linarith [hz.z30])
  have h2 : 0 < 1 / z := by positivity
  rw [top]; constructor <;> linarith

lemma Nice.logM0 : 0 ≤ (Mx d + 6 : ℕ) * Real.log z :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith [hz.log1])

omit hz in
lemma v_bot : U.v (bot U (Mx d) z (top z)) = top z - (Mx d + 6 : ℕ) * Real.log z := U.v_time _

lemma mem_win {q : Mink d} (h1 : bot U (Mx d) z (top z) ≤ q.t) (h2 : U.v q.t ≤ top z + D.P.c₂) :
    U.v q.t ∈ Icc (z / 2) (2 * z) ∧ U.η₁ ≤ q.t := by
  have h3 := U.v_strictMono.monotone h1
  rw [v_bot] at h3
  have h4 := top_bd hz
  have h5 := hz.hlog
  have h6 := hz.hcz
  have h7 : z / 2 ≤ U.v q.t := by linarith
  exact ⟨⟨h7, by linarith⟩, U.v_strictMono.le_iff_le.1 (hz.win.2.trans h7)⟩

/-- The kernel is the explicit ceiling, up to a small factor. -/
lemma ker_bd (hT : U.tail U.η₁ < ∞) {q : Mink d} (h : U.v q.t ∈ Icc (z / 2) (2 * z)) :
    Real.exp (D.c * (U.tail q.t).toReal - (d + 1) * Real.log (1 + ‖q.x‖ ^ 2)) ≤
      (D.kp z).f (U.v q.t + shf U z) ((U.len z)⁻¹ • q.x) ∧
    (D.kp z).f (U.v q.t + shf U z) ((U.len z)⁻¹ • q.x) ≤
      Real.exp (D.c * (U.tail q.t).toReal - (d + 1) * Real.log (1 + ‖q.x‖ ^ 2)) * Real.exp ((z ^ 4)⁻¹) := by
  have hz0 := hz.z0
  have he : 0 < (z ^ 4)⁻¹ := by positivity
  have h1 := st_bd hz.win he (U.v q.t)
  rw [sg_eq hz.win hT h, U.time_v, inv_inv] at h1
  rw [ker_f, ← Real.exp_add]
  have h2 := mul_le_mul_of_nonneg_left h1.1 D.hc
  have h3 := mul_le_mul_of_nonneg_left h1.2 D.hc
  have h4 := mul_le_mul_of_nonneg_right hz.c4 he.le
  constructor <;> refine Real.exp_le_exp.2 ?_ <;> linarith

include hT in
/-- **The explicit ceiling at the level `z`.** -/
lemma slab : Slab U.μ (12 * (1 + 2 * Mx d + 21 + (D.p + 4 + 2) * (d + 1) + 1) + 40) z (D.R z) (D.W z) := by
  have hz0 := hz.z0
  have hz1 : 1 ≤ z := by linarith [hz.z30]
  have hw := hz.win
  have he : 0 < (z ^ 4)⁻¹ := by positivity
  have hl := U.len_pos z
  have htop := top_bd hz
  have h24 : z ^ 2 ≤ z ^ 4 := pow_le_pow_right₀ hz1 (by norm_num)
  have hlen : -(D.p * Real.log z) ≤ Real.log (U.len z) := by
    have := Real.log_le_log (by positivity) hz.lenp
    rwa [Real.log_inv, Real.log_pow] at this
  have hlen' : Real.log (U.len z) ≤ 0 := Real.log_nonpos hl.le hz.len1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine exists_slab hw hz.large htop.1 htop.2 hz.hcz hz.hlog (div_nonneg (by linarith) hl.le) ?_ (by omega)
    (good_ker hw he D.hc (by linarith [D.P.K2]) D.P.small.δ_pos.le D.hK D.c1 D.c2 D.c3 hz.c4 hz.c5 hz.c6)
    (fun v x hv => ?_) (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_)
  · change (z ^ 4 - z ^ 2) / U.len z ≤ z ^ (D.p + 4)
    rw [div_le_iff₀ hl]
    have h1 := mul_le_mul_of_nonneg_left hz.lenp (by positivity : 0 ≤ z ^ (D.p + 4))
    have e : z ^ (D.p + 4) * (z ^ D.p)⁻¹ = z ^ 4 := by rw [pow_add]; field_simp
    rw [e] at h1; linarith [sq_nonneg z]
  · have e : x = (U.len z)⁻¹ • (U.len z • x) := by rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [e, ker_f, pow_one]
    refine le_trans (Real.exp_le_exp.2 ?_) hz.kexp
    have h1 := (st_bd hw he v).2
    have hv2 : z / 2 ≤ v := by linarith [hz.hlog]
    have h2 := (sg_sub hw hv2).1
    have h3 : 0 ≤ ((G₁ U)⁻¹) ^ 2 * U.len z ^ 2 * (v - z / 2) := mul_nonneg (by positivity) (by linarith)
    rw [sg_eq hw hT (left_mem_Icc.2 (by linarith))] at h2
    have h4 := tail_toReal_le hT (U.le_time_iff.2 hw.2)
    rw [inv_inv] at h1
    have h5 := mul_le_mul_of_nonneg_left (show st U z (z ^ 4)⁻¹ v ≤ (U.tail U.η₁).toReal + G₁ U ^ 2 * U.len z ^ 2 * (z ^ 4)⁻¹ by
      linarith) D.hc
    have h6 : D.c * G₁ U ^ 2 * U.len z ^ 2 * (z ^ 4)⁻¹ ≤ 1 :=
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg D.hc (sq_nonneg _)) (sq_nonneg _))
        (inv_le_one_of_one_le₀ (one_le_pow₀ hz1))).trans hz.c4
    have h7 : 0 ≤ (d + 1) * Real.log (1 + ‖U.len z • x‖ ^ 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg ‖U.len z • x‖]))
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hlen hd0
    have h2 := hz.dlog
    rw [shf]; linarith
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hd0 hlen'
    rw [shf]; nlinarith [hz.z30]

lemma pow4_near {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) : z - 1 ≤ y ∧ z ^ 4 - 1 ≤ y ^ 4 := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have h1 : (z ^ 5)⁻¹ * z ^ 3 ≤ 1 / 4 := by
    have e : (z ^ 5)⁻¹ * z ^ 3 = 1 / z ^ 2 := by field_simp
    rw [e]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2 : 0 < (z ^ 5)⁻¹ := by positivity
  have h3 : 1 ≤ z ^ 3 := one_le_pow₀ (by linarith)
  have h4 : (z ^ 5)⁻¹ ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by linarith
  refine ⟨by linarith, ?_⟩
  have e : z ^ 4 - y ^ 4 = (z - y) * ((z + y) * (z ^ 2 + y ^ 2)) := by ring
  have h5 : (z + y) * (z ^ 2 + y ^ 2) ≤ (2 * z) * (2 * z ^ 2) :=
    mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
  have h6 : (z - y) * ((z + y) * (z ^ 2 + y ^ 2)) ≤ (z ^ 5)⁻¹ * ((2 * z) * (2 * z ^ 2)) :=
    mul_le_mul (by linarith) h5 (by positivity) h2.le
  have h7 : (z ^ 5)⁻¹ * ((2 * z) * (2 * z ^ 2)) = 4 * ((z ^ 5)⁻¹ * z ^ 3) := by ring
  linarith

omit hz in
lemma len_rho : U.len z * rho U z = z ^ 4 - z ^ 2 := mul_div_cancel₀ _ (U.len_pos z).ne'

/-- The events of the region that are far from the center are too late. -/
lemma not_far {q : Mink d} (hq : q ∈ D.H z) (h1 : z ^ 4 - 1 ≤ ‖q.x‖)
    (h2 : U.v q.t ≤ ‖q.x‖ ^ (1 / 3 : ℝ)) : False := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hg := U.g₀_pos
  obtain ⟨u, hu⟩ : ∃ u, u = ‖q.x‖ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = u ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have z2 : 900 ≤ z ^ 2 := by nlinarith
  have hz4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
  rw [← hu] at h1 h2
  rw [← hw] at h2
  have hu0 : 0 < u := by nlinarith
  have hw0 : 0 < w := hw ▸ Real.rpow_pos_of_pos hu0 _
  have hw3 : w ^ 3 = u := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have h3 := U.v_sub_ge hq.1.le
  rw [v_bot] at h3
  have h4 := hq.2
  rw [len_rho, ← hu] at h4
  have h5 := (top_bd hz).1
  have h6 := hz.hlog
  have h7 := mul_le_mul_of_nonneg_left (show u - (z ^ 4 - z ^ 2) ≤ q.t - bot U (Mx d) z (top z) by linarith) hg.le
  have h8 : U.g₀ * (u - (z ^ 4 - z ^ 2)) ≤ w := by linarith
  have h9 : u ≤ 2 * z ^ 2 * (u - (z ^ 4 - z ^ 2)) := by nlinarith
  have h10 : U.g₀ * w ^ 3 ≤ 2 * z ^ 2 * w := by
    rw [hw3]
    calc U.g₀ * u ≤ U.g₀ * (2 * z ^ 2 * (u - (z ^ 4 - z ^ 2))) := mul_le_mul_of_nonneg_left h9 hg.le
      _ = 2 * z ^ 2 * (U.g₀ * (u - (z ^ 4 - z ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
  have h11 : U.g₀ * w ^ 2 ≤ 2 * z ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hw0
    linarith
  have h12 := pow_le_pow_left₀ (by positivity) h11 3
  have h13 : (U.g₀ * w ^ 2) ^ 3 = U.g₀ ^ 3 * u ^ 2 := by rw [← hw3]; ring
  rw [h13] at h12
  have h14 : (z ^ 4 / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h15 := mul_le_mul_of_nonneg_left h14 (pow_pos hg 3).le
  have h16 : U.g₀ ^ 3 * z ^ 2 * z ^ 6 ≤ 32 * z ^ 6 := by linarith
  have h17 := le_of_mul_le_mul_right h16 (by positivity)
  have h18 := hz.far
  nlinarith [pow_pos hg 3]

include hT in
/-- The events of `D` in the region are under the ceiling. -/
lemma det1 {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d} (hq : q ∈ D.H z)
    (h1 : ‖q.x‖ ≤ y ^ 4 → U.score D.c q ≤ y + 1 / y)
    (h2 : y ^ 4 < ‖q.x‖ → U.v q.t ≤ ‖q.x‖ ^ (1 / 3 : ℝ)) : q ∈ D.R z := by
  have hz0 := hz.z0
  have h30 := hz.z30
  obtain ⟨n1, n2⟩ := pow4_near hz hy hyz
  rcases lt_or_ge (y ^ 4) ‖q.x‖ with h | h
  · exact (not_far hz hq (by linarith) (h2 h)).elim
  have h3 := h1 h
  have hy0 : 0 < y := by linarith
  have h4 : y + 1 / y ≤ top z := by
    have e : top z - (y + 1 / y) = (z - y) * (1 - 1 / (y * z)) := by rw [top]; field_simp; ring
    have h5 : 1 / (y * z) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    have := mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h5); linarith
  have hb1 : U.η₁ ≤ q.t := by
    refine le_trans (U.v_strictMono.le_iff_le.1 ?_) hq.1.le
    rw [v_bot]; have := hz.win.2; have := (top_bd hz).1; have := hz.hlog; linarith
  have h5 := mul_le_mul_of_nonneg_left (tail_toReal_le hT hb1) D.hc
  have h6 : 0 ≤ (d + 1) * Real.log (1 + ‖q.x‖ ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg ‖q.x‖]))
  rw [Reg.score] at h3
  have h7 : U.v q.t ≤ top z + D.P.c₂ := by rw [D.hc₂]; linarith
  refine ⟨hq, h7, ?_⟩
  have h8 := (ker_bd hz hT (mem_win hz hq.1.le h7).1).1
  have h9 : Real.exp (U.v q.t - top z) ≤ sup U D.P z (top z) (rho U z) (D.kp z) (Mx d) q := by
    rw [sup, Cst.jet_f]
    have h10 : 0 ≤ (z ^ Mx d)⁻¹ * Real.exp (z⁻¹ * (top z + shf U z - (U.v q.t + shf U z))) := by positivity
    have h11 : 0 ≤ (D.P.wall z (top z + shf U z) (rho U z)).f (U.v q.t + shf U z) ((U.len z)⁻¹ • q.x) := by
      rw [Cst.wall_f]; positivity
    have h12 := (Real.exp_le_exp.2 (show U.v q.t - top z ≤
      D.c * (U.tail q.t).toReal - (d + 1) * Real.log (1 + ‖q.x‖ ^ 2) by linarith)).trans h8
    linarith
  exact (div_le_one ((Real.exp_pos _).trans_le h9)).2 h9

include hT in
/-- The supersolution is at most the explicit ceiling, up to a small factor. -/
lemma sup_le {q : Mink d} (hq : q ∈ D.H z) (hv : U.v q.t ≤ top z + D.P.c₂)
    (hx : ‖q.x‖ ≤ (z - 1 / 2) ^ 4) : sup U D.P z (top z) (rho U z) (D.kp z) (Mx d) q ≤
      Real.exp (D.c * (U.tail q.t).toReal - (d + 1) * Real.log (1 + ‖q.x‖ ^ 2)) * (1 + 4 * (z ^ 4)⁻¹) := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hz1 : 1 ≤ z := by linarith
  have hl := U.len_pos z
  have hL := hz.log1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = Real.exp (D.c * (U.tail q.t).toReal - (d + 1) * Real.log (1 + ‖q.x‖ ^ 2)) := ⟨_, rfl⟩
  have pe : ∀ n : ℕ, (z ^ n)⁻¹ = Real.exp (-(n * Real.log z)) := fun n => by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hz0, Real.rpow_natCast]
  have hx' : ‖q.x‖ ≤ z ^ 4 := hx.trans (pow_le_pow_left₀ (by linarith) (by linarith) 4)
  have hlog : Real.log (1 + ‖q.x‖ ^ 2) ≤ 9 * Real.log z := by
    have h1 : 1 + ‖q.x‖ ^ 2 ≤ z ^ 9 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg q.x) hx' 2
      have h3 : 1 ≤ z ^ 8 := one_le_pow₀ hz1
      have h4 : z ^ 9 = z * z ^ 8 := by ring
      have h5 : (z ^ 4) ^ 2 = z ^ 8 := by ring
      nlinarith
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  have h1 : (z ^ (9 * (d + 1)))⁻¹ ≤ Φ := by
    rw [pe, hΦ]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ d + 1)
    have h3 : 0 ≤ D.c * (U.tail q.t).toReal := mul_nonneg D.hc ENNReal.toReal_nonneg
    push_cast; linarith
  have hM : (z ^ Mx d)⁻¹ ≤ (z ^ 5)⁻¹ * Φ := by
    rw [Mx, pow_add, mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hvb := U.v_strictMono.monotone hq.1.le
  rw [v_bot] at hvb
  have hΦ0 : 0 < Φ := hΦ ▸ Real.exp_pos _
  -- the constant
  have t1 : (z ^ Mx d)⁻¹ * Real.exp (z⁻¹ * (top z + shf U z - (U.v q.t + shf U z))) ≤ 3 * ((z ^ 5)⁻¹ * Φ) := by
    have h2 : z⁻¹ * (top z + shf U z - (U.v q.t + shf U z)) ≤ 1 := by
      rw [inv_mul_le_iff₀ hz0]; linarith [hz.hlog]
    have h3 := (Real.exp_le_exp.2 h2).trans Real.exp_one_lt_d9.le
    have h4 := mul_le_mul hM h3 (Real.exp_pos _).le (by positivity)
    have h5 : 0 < (z ^ 5)⁻¹ * Φ := by positivity
    nlinarith
  -- the wall
  have t2 : (D.P.wall z (top z + shf U z) (rho U z)).f (U.v q.t + shf U z) ((U.len z)⁻¹ • q.x) ≤ (z ^ 5)⁻¹ * Φ := by
    refine le_trans ?_ hM
    rw [Cst.wall_f, pe]
    refine Real.exp_le_exp.2 ?_
    have hlam := D.P.lam_pos
    have h2 : √(1 + ‖(U.len z)⁻¹ • q.x‖ ^ 2) ≤ 1 + (U.len z)⁻¹ * ‖q.x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le]
      have : 0 ≤ (U.len z)⁻¹ * ‖q.x‖ := by positivity
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h3 : (U.len z)⁻¹ * ‖q.x‖ - rho U z ≤ -z ^ 2 := by
      have e : (U.len z)⁻¹ * ‖q.x‖ - rho U z = (‖q.x‖ - (z ^ 4 - z ^ 2)) / U.len z := by rw [rho]; ring
      have h4 : ‖q.x‖ - (z ^ 4 - z ^ 2) ≤ -z ^ 2 := by
        have h5 : (z - 1 / 2) ^ 4 = z ^ 4 - 2 * z ^ 3 + 3 / 2 * z ^ 2 - 1 / 2 * z + 1 / 16 := by ring
        have h6 : z ^ 3 = z * z ^ 2 := by ring
        nlinarith [sq_nonneg z]
      rw [e, div_le_iff₀ hl]
      have := mul_le_mul_of_nonneg_left hz.len1 (sq_nonneg z)
      linarith
    have h4 := mul_le_mul_of_nonneg_left (show √(1 + ‖(U.len z)⁻¹ • q.x‖ ^ 2) - rho U z ≤ 1 - z ^ 2 by linarith) hlam.le
    have h5 := hz.wallc
    have h6 := D.P.small.δ_pos
    have h7 := D.P.δ2
    have h8 : D.P.δ / 2 * (top z - U.v q.t) ≤ (Mx d + 6 : ℕ) * Real.log z := by
      have h9 := mul_le_mul_of_nonneg_left (show top z - U.v q.t ≤ (Mx d + 6 : ℕ) * Real.log z by linarith) (half_pos h6).le
      have h10 := mul_le_mul_of_nonneg_right (show D.P.δ / 2 ≤ 1 by linarith) hz.logM0
      linarith
    push_cast at h8
    linarith
  have t3 := (ker_bd hz hT (mem_win hz hq.1.le hv).1).2
  rw [← hΦ] at t3
  have h4 : 0 < (z ^ 4)⁻¹ := by positivity
  have h4' : (z ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hz1)
  have t4 : Real.exp ((z ^ 4)⁻¹) ≤ 1 + 2 * (z ^ 4)⁻¹ := by
    have := Real.abs_exp_sub_one_sub_id_le (x := (z ^ 4)⁻¹) (by rwa [abs_of_pos h4])
    have := (abs_le.1 this).2; nlinarith
  have t5 := mul_le_mul_of_nonneg_left t4 hΦ0.le
  have t6 : (z ^ 5)⁻¹ ≤ (z ^ 4)⁻¹ / 2 := by
    rw [pow_succ z 4, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos (by linarith)) h4.le
  have t7 := mul_le_mul_of_nonneg_right t6 hΦ0.le
  rw [sup, Cst.jet_f, ← hΦ]
  linarith

include hT in
/-- The events above the next ceiling are in the region, and well above the threshold `1 / 2`. -/
lemma det2 {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d} (h1 : ‖q.x‖ ≤ (y - Real.log 2) ^ 4)
    (h2 : y - Real.log 2 + 1 / (y - Real.log 2) < U.score D.c q) :
    q ∈ D.H z ∧ (q ∈ D.R z → 1 / 2 + 1 / y ^ 4 ≤ D.W z q) := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hz1 : 1 ≤ z := by linarith
  obtain ⟨n1, -⟩ := pow4_near hz hy hyz
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨s, hs⟩ : ∃ s, s = y - Real.log 2 := ⟨_, rfl⟩
  rw [← hs] at h1 h2
  have s1 : s ≤ z - 1 / 2 := by linarith
  have s2 : z - 2 ≤ s := by linarith
  have s0 : 0 < s := by linarith
  have hx : ‖q.x‖ ≤ (z - 1 / 2) ^ 4 := h1.trans (pow_le_pow_left₀ s0.le s1 4)
  have hx' : ‖q.x‖ ≤ z ^ 4 := hx.trans (pow_le_pow_left₀ (by linarith) (by linarith) 4)
  have hlog : Real.log (1 + ‖q.x‖ ^ 2) ≤ 9 * Real.log z := by
    have h1 : 1 + ‖q.x‖ ^ 2 ≤ z ^ 9 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg q.x) hx' 2
      have h3 : 1 ≤ z ^ 8 := one_le_pow₀ hz1
      have h4 : z ^ 9 = z * z ^ 8 := by ring
      have h5 : (z ^ 4) ^ 2 = z ^ 8 := by ring
      nlinarith
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  have p1 : 0 < 1 / s := by positivity
  have hσ : 0 ≤ D.c * (U.tail q.t).toReal := mul_nonneg D.hc ENNReal.toReal_nonneg
  have hH : q ∈ D.H z := by
    have h3 : bot U (Mx d) z (top z) < q.t := by
      refine U.v_strictMono.lt_iff_lt.1 ?_
      rw [v_bot]
      rw [Reg.score] at h2
      have h4 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ d + 1)
      have h5 := (top_bd hz).2
      have h6 := hz.log1
      rw [Mx]; push_cast; linarith
    refine ⟨h3, ?_⟩
    rw [len_rho]
    have h5 : (z - 1 / 2) ^ 4 = z ^ 4 - 2 * z ^ 3 + 3 / 2 * z ^ 2 - 1 / 2 * z + 1 / 16 := by ring
    have h6 : z ^ 3 = z * z ^ 2 := by ring
    nlinarith [sq_nonneg z]
  refine ⟨hH, fun hR => ?_⟩
  have h3 := sup_le hz hT hH hR.2.1 hx
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = Real.exp (D.c * (U.tail q.t).toReal - (d + 1) * Real.log (1 + ‖q.x‖ ^ 2)) := ⟨_, rfl⟩
  have hΦ0 : 0 < Φ := hΦ ▸ Real.exp_pos _
  rw [← hΦ] at h3
  have hsup : 0 < sup U D.P z (top z) (rho U z) (D.kp z) (Mx d) q := by
    have h8 := (ker_bd hz hT (mem_win hz hH.1.le hR.2.1).1).1
    rw [sup, Cst.jet_f]
    have h10 : 0 ≤ (z ^ Mx d)⁻¹ * Real.exp (z⁻¹ * (top z + shf U z - (U.v q.t + shf U z))) := by positivity
    have h11 : 0 ≤ (D.P.wall z (top z + shf U z) (rho U z)).f (U.v q.t + shf U z) ((U.len z)⁻¹ • q.x) := by
      rw [Cst.wall_f]; positivity
    have := (Real.exp_pos _).trans_le h8
    linarith
  rw [Dat.W, le_div_iff₀ hsup]
  obtain ⟨a, ha⟩ : ∃ a, a = (z ^ 2)⁻¹ := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 / 900 := by
    rw [ha, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have ea : (z ^ 4)⁻¹ = a ^ 2 := by rw [ha]; field_simp
  rw [ea] at h3
  -- the gain
  have h4 : 1 / 2 * Φ * (1 + a / 4) ≤ Real.exp (U.v q.t - top z) := by
    have h5 : -Real.log 2 + a / 4 ≤ s + 1 / s - top z := by
      have h6 : a / 2 ≤ 1 / s - 1 / z := by
        have e : 1 / s - 1 / z = (z - s) / (s * z) := by field_simp
        rw [e, ha, le_div_iff₀ (by positivity)]
        have h7 : (z ^ 2)⁻¹ * (s * z) ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
        linarith
      have h7 : (z ^ 5)⁻¹ ≤ a / 4 := by
        have e : (z ^ 5)⁻¹ = a * (z ^ 3)⁻¹ := by rw [ha]; field_simp
        have h8 : (z ^ 3)⁻¹ ≤ 1 / 4 := by
          rw [← one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : z ^ 1 ≤ z ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
          linarith
        rw [e]; have := mul_le_mul_of_nonneg_left h8 a0.le; linarith
      rw [top]; linarith
    have h6 : s + 1 / s + Real.log Φ < U.v q.t := by
      rw [hΦ, Real.log_exp]; rw [Reg.score] at h2; linarith
    have h7 := Real.add_one_le_exp (a / 4)
    calc 1 / 2 * Φ * (1 + a / 4) ≤ 1 / 2 * Φ * Real.exp (a / 4) := by gcongr; linarith
      _ = Real.exp (-Real.log 2 + Real.log Φ + a / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hΦ0, Real.exp_neg, Real.exp_log two_pos]; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine le_trans ?_ h4
  have h5 : 1 / y ^ 4 ≤ 16 * a ^ 2 := by
    rw [← ea]
    have h6 : (z / 2) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h7 := one_div_le_one_div_of_le (by positivity) h6
    refine h7.trans (le_of_eq ?_)
    field_simp; norm_num
  have h6 : 0 ≤ 1 / y ^ 4 := by have : 0 < y := by linarith
                                positivity
  calc (1 / 2 + 1 / y ^ 4) * sup U D.P z (top z) (rho U z) (D.kp z) (Mx d) q
      ≤ (1 / 2 + 16 * a ^ 2) * (Φ * (1 + 4 * a ^ 2)) := by gcongr
    _ = Φ * ((1 / 2 + 16 * a ^ 2) * (1 + 4 * a ^ 2)) := by ring
    _ ≤ Φ * (1 / 2 * (1 + a / 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ hΦ0.le
        have h8 : a ^ 2 ≤ a / 900 := by nlinarith
        have h9 : a ^ 2 * a ^ 2 ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) (by nlinarith)
        nlinarith
    _ = _ := by ring

/-- The region is in a fixed box. -/
lemma rreg_sub {n : ℝ} (hn : z ≤ n + 1) : D.R z ⊆
    {q : Mink d | q.t ≤ U.time (n + 2 + D.P.c₂) ∧ q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n + 1) ^ 4)} := by
  intro q hq
  have hz0 := hz.z0
  have h1 := hq.2.1
  have h2 := (top_bd hz).2
  refine ⟨U.le_time_iff.2 (by linarith), ?_⟩
  rw [mem_closedBall_zero_iff]
  have h3 := hq.1.2
  rw [len_rho] at h3
  have h4 := U.v_sub_ge hq.1.1.le
  rw [v_bot] at h4
  have h5 := hz.cnt
  have h6 : q.t - bot U (Mx d) z (top z) ≤ z ^ 2 := le_of_mul_le_mul_left (by linarith) U.g₀_pos
  have h7 : z ^ 4 ≤ (n + 1) ^ 4 := pow_le_pow_left₀ hz0.le hn 4
  linarith

end Fixed

/-- The number of events in the regions. -/
lemma ae_ncard (D : Dat U) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop,
    (X ω ∩ {q : Mink d | q.t ≤ U.time (n + 2 + D.P.c₂) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)}).Finite ∧
    ((X ω ∩ {q : Mink d | q.t ≤ U.time (n + 2 + D.P.c₂) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)}).ncard : ℝ) ≤ Real.exp (2 * n) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  have key := ae_count hX (B := fun n : ℕ => {q : Mink d | q.t ≤ U.time (n + 2 + D.P.c₂) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)})
    (b := fun n : ℕ => Real.exp (n + 2 + D.P.c₂) * ((((n : ℝ) + 1) ^ 4) ^ d * (a + 1))) (fun n => ?_)
    (fun n => by positivity) ?_
  · filter_upwards [key] with ω h
    filter_upwards [h, hreal (eventually_exp_big (2 + 1 + 8 * d + 1) (show (0 : ℝ) < 1 / 2 by norm_num)),
      hreal (eventually_ge_atTop 2), hreal (eventually_ge_atTop (2 * (2 + D.P.c₂))), hreal (eventually_ge_atTop (a + 1))]
      with n h1 h2 h3 h4 h5
    refine ⟨h1.1, h1.2.trans ?_⟩
    have h6 : (((n : ℝ) + 1) ^ 4) ^ d ≤ (n : ℝ) ^ (8 * d) := by
      rw [← pow_mul, show 8 * d = 2 * (4 * d) by ring, pow_mul _ 2]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have hn0 : (0 : ℝ) < n := by linarith
    have h7 : Real.exp (n + 2 + D.P.c₂) ≤ Real.exp (n + n / 2) := Real.exp_le_exp.2 (by linarith)
    calc (n : ℝ) ^ 2 * (Real.exp (n + 2 + D.P.c₂) * ((((n : ℝ) + 1) ^ 4) ^ d * (a + 1)))
        ≤ (n : ℝ) ^ 2 * (Real.exp (n + n / 2) * ((n : ℝ) ^ (8 * d) * n)) := by
          gcongr
      _ = Real.exp (n + n / 2) * (n : ℝ) ^ (2 + 1 + 8 * d) := by ring
      _ ≤ Real.exp (n + n / 2) * (n : ℝ) ^ (2 + 1 + 8 * d + 1) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Real.exp_pos _).le
      _ ≤ Real.exp (n + n / 2) * Real.exp (1 / 2 * n) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · have h1 : Measurable fun q : Mink d => q.t := measurable_fst
    have h2 : Measurable fun q : Mink d => q.x := measurable_snd
    exact (measurableSet_le h1 measurable_const).inter (h2 measurableSet_closedBall)
  · filter_upwards [hreal (eventually_ge_atTop (U.v U.η₁))] with n hn
    have hc := D.P.hc
    rw [U.vol _ (U.le_time_iff.2 (by linarith)) _ measurableSet_closedBall, U.v_time,
      Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin, ha,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr; linarith

/-- **One step under the explicit ceiling** (Theorem B (1), existence). -/
theorem staticStep (d : ℕ) : StaticStep.{u} d := by
  intro _ U hT
  obtain ⟨D⟩ := exists_dat U
  refine ⟨D.c, D.hc, ?_⟩
  intro Ω _ Pr _ X hX
  have hnice := eventually_nice hT D
  have hS : ∀ᶠ z : ℝ in atTop, Slab U.μ (12 * (1 + 2 * Mx d + 21 + (D.p + 4 + 2) * (d + 1) + 1) + 40) z
      (D.R z) (D.W z) := by
    filter_upwards [hnice] with z hz using slab hz hT
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.1 hnice
  filter_upwards [ae_slab_real hX (by omega) 6 hS, ae_ncard D hX] with ω h1 h2
  have h2' := (tendsto_nat_floor_atTop (α := ℝ)).eventually h2
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (h1.and (h2'.and ((eventually_ge_atTop z₀).and ((eventually_ge_atTop 40).and
    (eventually_exp_big 1 (show (0 : ℝ) < 1 by norm_num))))))
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.1 (eventually_exp_big 2 (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨max (max y₀ y₁) 2, le_max_right _ _, fun y hy A hA hs hf => ?_⟩
  have hyy := (le_max_left _ _).trans hy
  obtain ⟨⟨z, hyz, hz1, hz2, hb⟩, ⟨hfin, hcard⟩, hyz₀, hy40, -⟩ := hy₀ y ((le_max_left _ _).trans hyy)
  have hz := hz₀ z (hyz₀.trans hyz)
  have hy0 : 0 < y := by linarith
  have hyf := Nat.floor_le hy0.le
  -- the level of the grid is close to `y`
  have hclose : z - (z ^ 5)⁻¹ ≤ y := by
    have h3 : (y ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h4 : z ^ 5 ≤ y ^ 6 := by
      have h5 : z ^ 5 ≤ (2 * y) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have h6 : (2 * y) ^ 5 = 32 * y ^ 5 := by ring
      have h7 : y ^ 6 = y * y ^ 5 := by ring
      have h8 : 0 < y ^ 5 := by positivity
      nlinarith
    have h5 := inv_anti₀ (by have := hz.z0; positivity) h4
    linarith
  have hsub := rreg_sub hz hz2
  have hRf : (X ω ∩ D.R z).Finite := hfin.subset (inter_subset_inter_right _ hsub)
  classical
  refine ⟨D.H z, D.R z, fun q => if q ∈ D.R z then D.W z q else 1, upper_hreg _ _ _ _ _, fun q hq => hq.1, hRf,
    ?_, fun x hx hxH => ?_, ?_, fun q hq => ?_⟩
  · refine le_trans ?_ (hcard.trans (Real.exp_le_exp.2 (by linarith)))
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ hsub) hfin
  · exact det1 hz hT hclose hyz hxH (fun h => hs x hx h) (fun h => hf x hx h)
  · refine (badProb_mono (V := D.W z) (g := 1 / z ^ 4) fun x hx => ?_).trans (hb.trans (Real.exp_le_exp.2 ?_))
    · rw [ite_eq_left hx.2]
      have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hy0.le hyz 4)
      linarith
    · have h3 := hy₁ y ((le_max_right _ _).trans hyy)
      have h4 : Real.exp (1 / 4 * y) ≤ Real.exp (z / 4) := Real.exp_le_exp.2 (by linarith)
      nlinarith
  · obtain ⟨h3, h4⟩ := det2 hz hT hclose hyz hq.1 hq.2
    refine ⟨h3, ?_⟩
    change _ ≤ if q ∈ D.R z then D.W z q else 1
    by_cases h5 : q ∈ D.R z
    · rw [ite_eq_left h5]; exact h4 h5
    · rw [ite_eq_right h5]
      have : 1 / y ^ 4 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by
        have : y ≤ y ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith)
      linarith

end Stat

end UniverseBirth
