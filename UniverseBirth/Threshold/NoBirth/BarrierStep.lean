/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.AllSupersolutions

/-!
# One step under a sinking barrier

`F v x` is the barrier, in the original coordinates, which does not depend on the scale. At the level `y` the
elements of `D` satisfy `e^v ≤ e^{y + 1/y} F v x`. This gives the hypotheses `Blocks` of one step.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Sink

open Stat (G₁ G₁_pos one_le_G₁ Win Lgr shf scl hreg rho bot)

variable {d : ℕ} {U : Reg d} {n r p₀ k : ℕ} {v₀ z : ℝ}

variable (U) in
/-- `z` is large. -/
structure Big (n r p₀ k : ℕ) (v₀ z : ℝ) : Prop where
  bg : Bg U n r z
  z30 : 30 ≤ z
  v1 : 1 ≤ v₀
  v₀z : v₀ ≤ z / 2
  log1 : 1 ≤ Real.log z
  klog : ∀ v, z / 2 ≤ v → k * Real.log v ≤ v / 4
  far : 33 ≤ U.g₀ ^ 3 * z
  wallc : (3 * n + 24 + (2 * p₀ + 5)) * Real.log z + 1 ≤ rx d (qU U) * (U.g₀ * z ^ 2)
  cnt : 2 * wd n z ≤ U.g₀ * z ^ 2

variable (U) in
/-- The element `q` is under the barrier `F`, at the level `y`. -/
def Und (v₀ : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (y : ℝ) (q : Mink d) : Prop :=
  v₀ ≤ U.v q.t → Real.exp (U.v q.t) ≤ Real.exp (y + 1 / y) * F (U.v q.t) q.x

namespace Big

variable (hz : Big U n r p₀ k v₀ z)
include hz

lemma z0 : 0 < z := by linarith [hz.z30]

lemma v_bot : U.v (bot U n z (tp z)) = tp z - wd n z := U.v_time _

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

/-- The events of the region that are far from the center are too late. -/
lemma not_far {q : Mink d} (hq : q ∈ hreg U n z (tp z) (rho U z)) (h1 : z ^ 4 - 1 ≤ ‖q.x‖)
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
  rw [hz.v_bot] at h3
  have h4 := hq.2
  rw [Stat.len_rho, ← hu] at h4
  have h5 := hz.bg.tp_bd.1
  have h6 := hz.bg.wd4
  have h7 := mul_le_mul_of_nonneg_left (show u - (z ^ 4 - z ^ 2) ≤ q.t - bot U n z (tp z) by linarith) hg.le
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

/-- A bound of the levels. -/
lemma lev_up (hk : 2 * k ≤ n) {v : ℝ} (hv : z / 2 ≤ v) (h : v ≤ z + 1 / z + k * Real.log v) : v ≤ tp z + wd n z := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hL := hz.log1
  have h1 := hz.klog v hv
  have h2 : 1 / z ≤ 1 := (div_le_one hz0).2 (by linarith)
  have h3 : v ≤ 2 * z := by linarith
  have h4 : Real.log v ≤ 2 * Real.log z := by
    have h5 := Real.log_le_log (by linarith) h3
    rw [Real.log_mul two_ne_zero hz0.ne'] at h5
    have := Real.log_le_log two_pos (show 2 ≤ z by linarith); linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) k)
  have h6 : (2 * k : ℝ) ≤ (n + 6 : ℕ) := by exact_mod_cast (by omega : 2 * k ≤ n + 6)
  have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ Real.log z by linarith)
  have h8 : 0 < (z ^ 5)⁻¹ := by positivity
  rw [tp, wd]; linarith

end Big

variable {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {kp : Jet d} {Mk : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The ceiling in the original coordinates. -/
lemma WL_eq (hz : Big U n r p₀ k v₀ z) (hF : ∀ v x, kp.f (v + shf U z) ((U.len z)⁻¹ • x) = F v x) {q : Mink d}
    (hq : q ∈ hreg U n z (tp z) (rho U z)) (hv : U.v q.t ≤ tp z + wd n z) :
    WL U n z kp (sc U z q) = Real.exp (U.v q.t - tp z) / (F (U.v q.t) q.x +
      (wal d (qU U) z (tp z + shf U z) (rho U z) n).f (U.v q.t + shf U z) ((U.len z)⁻¹ • q.x)) := by
  have h1 := lv_eq hz.bg.win (hreg_time hz.bg hq.1.le (by linarith))
  rw [WL, h1, show U.v q.t + shf U z - (tp z + shf U z) = U.v q.t - tp z by ring]
  change _ / (kp.f _ _ + _) = _
  rw [show (sc U z q).x = (U.len z)⁻¹ • q.x from rfl, hF]

/-- The elements of `D` in the region are under the ceiling `g`. -/
lemma det1' (hz : Big U n r p₀ k v₀ z) (hk : 2 * k ≤ n) (hF : ∀ v x, kp.f (v + shf U z) ((U.len z)⁻¹ • x) = F v x)
    (hF0 : ∀ v x, v₀ ≤ v → 0 < F v x) (hF1 : ∀ v x, v₀ ≤ v → F v x ≤ v ^ k) (hS : Su U n z kp Mk) {g : Mink d → ℝ}
    (hg : ∀ w ∈ BX U n z, |WL U n z kp w - g w| ≤ (z ^ (4 * kk d n r + 5))⁻¹)
    {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d} (hq : q ∈ hreg U n z (tp z) (rho U z))
    (h1 : ‖q.x‖ ≤ y ^ 4 → Und U v₀ F y q)
    (h2 : y ^ 4 < ‖q.x‖ → U.v q.t ≤ ‖q.x‖ ^ (1 / 3 : ℝ)) : q ∈ RG U n z g := by
  have hz0 := hz.z0
  have h30 := hz.z30
  obtain ⟨n1, n2⟩ := hz.pow4_near hy hyz
  rcases lt_or_ge (y ^ 4) ‖q.x‖ with h | h
  · exact (hz.not_far hq (by linarith) (h2 h)).elim
  have hb := U.v_strictMono.monotone hq.1.le
  rw [hz.v_bot] at hb
  have t1 := hz.bg.tp_bd; have t2 := hz.bg.wd4; have t3 := hz.v₀z
  have hvz : z / 2 ≤ U.v q.t := by linarith
  have hv0 : v₀ ≤ U.v q.t := by linarith
  have h3 := h1 h hv0
  have hy0 : 0 < y := by linarith
  have h4 : y + 1 / y ≤ z + 1 / z := by
    have e : z + 1 / z - (y + 1 / y) = (z - y) * (1 - 1 / (y * z)) := by field_simp; ring
    have h5 : 1 / (y * z) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    have := mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h5); linarith
  have hFp := hF0 (U.v q.t) q.x hv0
  have h5 : Real.exp (U.v q.t) ≤ Real.exp (z + 1 / z) * F (U.v q.t) q.x :=
    h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h4) hFp.le)
  have hvp : 0 < U.v q.t := by linarith
  have h6 : U.v q.t ≤ tp z + wd n z := by
    refine hz.lev_up hk hvz ?_
    have h7 := h5.trans (mul_le_mul_of_nonneg_left (hF1 _ q.x hv0) (Real.exp_pos _).le)
    have h8 := Real.log_le_log (Real.exp_pos _) h7
    rwa [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h8
  refine ⟨hq, h6, ?_⟩
  have h7 := hg _ (hreg_box hz.bg ⟨_, kp, Mk, hS, rfl⟩ hq h6)
  have h8 := (abs_le.1 h7).1
  have hw := wal_pos (d := d) (qU U) z (tp z + shf U z) (rho U z) (U.v q.t + shf U z) n ((U.len z)⁻¹ • q.x)
  have h9 : WL U n z kp (sc U z q) ≤ 1 - (z ^ 5)⁻¹ / 2 := by
    rw [WL_eq hz hF hq h6]
    have i1 : 0 < (z ^ 5)⁻¹ := by positivity
    have i2 : (z ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have i3 : Real.exp (-(z ^ 5)⁻¹) ≤ 1 - (z ^ 5)⁻¹ / 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := -(z ^ 5)⁻¹) (by rw [abs_neg, abs_of_pos i1]; exact i2)
      have := (abs_le.1 this).2
      have i5 : (z ^ 5)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos ((show 2 ≤ z by linarith).trans (le_self_pow₀ (by linarith) (by norm_num)))
      nlinarith
    refine le_trans ?_ i3
    rw [div_le_iff₀ (by linarith)]
    have i4 : Real.exp (U.v q.t - tp z) ≤ Real.exp (-(z ^ 5)⁻¹) * F (U.v q.t) q.x := by
      have e : Real.exp (-(z ^ 5)⁻¹) = Real.exp (z + 1 / z) * Real.exp (-tp z) := by
        rw [← Real.exp_add, tp]; congr 1; ring
      rw [e, sub_eq_add_neg, Real.exp_add]
      have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-tp z)).le
      linarith
    have := mul_pos (Real.exp_pos (-(z ^ 5)⁻¹)) hw
    rw [mul_add]; linarith
  have h10 : (z ^ (4 * kk d n r + 5))⁻¹ ≤ (z ^ 5)⁻¹ / 2 := by
    have j1 : z ^ 6 ≤ z ^ (4 * kk d n r + 5) := pow_le_pow_right₀ (by linarith) (by unfold kk; omega)
    refine (inv_anti₀ (by positivity) j1).trans ?_
    rw [pow_succ z 5, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos (by linarith)) (by positivity)
  linarith

/-- The wall is negligible near the center. -/
lemma wal_small (hz : Big U n r p₀ k v₀ z) (hF2 : ∀ v x, v₀ ≤ v → (v ^ p₀)⁻¹ ≤ F v x) {q : Mink d}
    (hq : q ∈ hreg U n z (tp z) (rho U z)) (hv : U.v q.t ≤ tp z + wd n z) (hx : ‖q.x‖ ≤ (z - 1 / 2) ^ 4) :
    (wal d (qU U) z (tp z + shf U z) (rho U z) n).f (U.v q.t + shf U z) ((U.len z)⁻¹ • q.x) ≤
      (z ^ 5)⁻¹ * F (U.v q.t) q.x := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hl := U.len_pos z
  have hL := hz.log1
  have hqU := one_le_qU U
  have pe : ∀ m : ℕ, z ^ m = Real.exp (m * Real.log z) := fun m => by
    rw [mul_comm, Real.exp_mul, Real.exp_log hz0, Real.rpow_natCast]
  have hb := U.v_strictMono.monotone hq.1.le
  rw [hz.v_bot] at hb
  have t1 := hz.bg.tp_bd; have t2 := hz.bg.wd4; have t3 := hz.v₀z; have t4 := hz.v1; have t5 := hz.bg.wd0
  have hv0 : v₀ ≤ U.v q.t := by linarith
  have hvp : 0 < U.v q.t := by linarith
  have h1 : (z ^ (2 * p₀))⁻¹ ≤ F (U.v q.t) q.x := by
    refine le_trans ?_ (hF2 _ q.x hv0)
    refine inv_anti₀ (by positivity) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ hvp.le (by nlinarith) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [wal_f, ← mul_inv, ← pow_add, pe, ← Real.exp_neg]
  refine Real.exp_le_exp.2 ?_
  have hr := rx_pos d hqU
  have hr1 := rx_le d hqU
  have hr2 := rw'_le' d hqU
  have hr3 := rw'_pos d hqU
  have h2 : √(1 + ‖(U.len z)⁻¹ • q.x‖ ^ 2) ≤ 1 + (U.len z)⁻¹ * ‖q.x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le]
    have : 0 ≤ (U.len z)⁻¹ * ‖q.x‖ := by positivity
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h3 : (U.len z)⁻¹ * ‖q.x‖ - rho U z ≤ -(U.g₀ * z ^ 2) := by
    have e : (U.len z)⁻¹ * ‖q.x‖ - rho U z = (‖q.x‖ - (z ^ 4 - z ^ 2)) / U.len z := by rw [rho]; ring
    have h4 : ‖q.x‖ - (z ^ 4 - z ^ 2) ≤ -z ^ 2 := by
      have h5 : (z - 1 / 2) ^ 4 = z ^ 4 - 2 * z ^ 3 + 3 / 2 * z ^ 2 - 1 / 2 * z + 1 / 16 := by ring
      have h6 : z ^ 3 = z * z ^ 2 := by ring
      nlinarith [sq_nonneg z]
    rw [e, div_le_iff₀ hl]
    have h6 := U.len_le z
    rw [le_div_iff₀ U.g₀_pos] at h6
    have := mul_le_mul_of_nonneg_left h6 (sq_nonneg z)
    linarith
  have h4 := mul_le_mul_of_nonneg_left (show √(1 + ‖(U.len z)⁻¹ • q.x‖ ^ 2) - rho U z ≤ 1 - U.g₀ * z ^ 2 by linarith) hr.le
  have h5 := hz.wallc
  have h6 : rw' d (qU U) * (tp z - U.v q.t) ≤ wd n z := by
    have h7 := mul_le_mul_of_nonneg_left (show tp z - U.v q.t ≤ wd n z by linarith) hr3.le
    have h8 := mul_le_mul_of_nonneg_right (show rw' d (qU U) ≤ 1 by linarith) t5
    linarith
  rw [wd] at h6
  push_cast at h6 ⊢
  linarith

set_option maxHeartbeats 1000000 in
-- a long numerical proof
/-- The events above the next barrier are in the region, and well above the threshold `1 / 2`. -/
lemma det2' (hz : Big U n r p₀ k v₀ z) (hp : p₀ ≤ n) (hF : ∀ v x, kp.f (v + shf U z) ((U.len z)⁻¹ • x) = F v x)
    (hF2 : ∀ v x, v₀ ≤ v → (v ^ p₀)⁻¹ ≤ F v x) (hS : Su U n z kp Mk) {g : Mink d → ℝ}
    (hg : ∀ w ∈ BX U n z, |WL U n z kp w - g w| ≤ (z ^ (4 * kk d n r + 5))⁻¹)
    {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d}
    (h1 : ‖q.x‖ ≤ (y - Real.log 2) ^ 4) (h2 : ¬ Und U v₀ F (y - Real.log 2) q) :
    q ∈ hreg U n z (tp z) (rho U z) ∧ (q ∈ RG U n z g → 1 / 2 + 1 / y ^ 4 ≤ g (sc U z q)) := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hz1 : 1 ≤ z := by linarith
  have hL := hz.log1
  obtain ⟨n1, -⟩ := hz.pow4_near hy hyz
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨s, hs⟩ : ∃ s, s = y - Real.log 2 := ⟨_, rfl⟩
  rw [← hs] at h1 h2
  unfold Und at h2
  push Not at h2
  obtain ⟨hv0, h2⟩ := h2
  have s1 : s ≤ z - 1 / 2 := by linarith
  have s2 : z - 2 ≤ s := by linarith
  have s0 : 0 < s := by linarith
  have hx : ‖q.x‖ ≤ (z - 1 / 2) ^ 4 := h1.trans (pow_le_pow_left₀ s0.le s1 4)
  have p1 : 0 < 1 / s := by positivity
  have t1 := hz.bg.tp_bd; have t2 := hz.bg.wd4; have t3 := hz.v₀z; have t4 := hz.v1; have t5 := hz.bg.wd0
  have hvp : 0 < U.v q.t := by linarith
  have hFp : 0 < F (U.v q.t) q.x := lt_of_lt_of_le (by positivity) (hF2 _ q.x hv0)
  have hH : q ∈ hreg U n z (tp z) (rho U z) := by
    have h3 : bot U n z (tp z) < q.t := by
      refine U.v_strictMono.lt_iff_lt.1 ?_
      rw [hz.v_bot]
      by_contra hcon
      push Not at hcon
      have h4 : U.v q.t ≤ z := by
        have : 6 * 1 ≤ wd n z := by
          rw [wd]; exact mul_le_mul (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) hL zero_le_one (by positivity)
        linarith
      have h5 := (mul_le_mul_of_nonneg_left (hF2 _ q.x hv0) (Real.exp_pos (s + 1 / s)).le).trans_lt h2
      have h6 := Real.log_lt_log (by positivity) h5
      rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_inv, Real.log_pow] at h6
      have h7 := mul_le_mul_of_nonneg_left (Real.log_le_log hvp h4) (Nat.cast_nonneg (α := ℝ) p₀)
      have h8 : (p₀ : ℝ) ≤ n := by exact_mod_cast hp
      have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ Real.log z by linarith)
      rw [wd] at hcon
      push_cast at hcon
      linarith
    refine ⟨h3, ?_⟩
    rw [Stat.len_rho]
    have h5 : (z - 1 / 2) ^ 4 = z ^ 4 - 2 * z ^ 3 + 3 / 2 * z ^ 2 - 1 / 2 * z + 1 / 16 := by ring
    have h6 : z ^ 3 = z * z ^ 2 := by ring
    nlinarith [sq_nonneg z]
  refine ⟨hH, fun hR => ?_⟩
  have h3 := wal_small hz hF2 hH hR.2.1 hx
  have h7 := hg _ (hreg_box hz.bg ⟨_, kp, Mk, hS, rfl⟩ hH hR.2.1)
  have h8 := (abs_le.1 h7).2
  rw [WL_eq hz hF hH hR.2.1] at h8
  have hw := wal_pos (d := d) (qU U) z (tp z + shf U z) (rho U z) (U.v q.t + shf U z) n ((U.len z)⁻¹ • q.x)
  obtain ⟨W, hW⟩ : ∃ W, W = (wal d (qU U) z (tp z + shf U z) (rho U z) n).f (U.v q.t + shf U z) ((U.len z)⁻¹ • q.x) := ⟨_, rfl⟩
  rw [← hW] at h3 h8 hw
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = F (U.v q.t) q.x := ⟨_, rfl⟩
  rw [← hΦ] at h2 h3 h8 hFp
  obtain ⟨a, ha⟩ : ∃ a, a = (z ^ 2)⁻¹ := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 / 900 := by
    rw [ha, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have ea : (z ^ 4)⁻¹ = a ^ 2 := by rw [ha]; field_simp
  have ea5 : (z ^ 5)⁻¹ ≤ a ^ 2 := by rw [← ea]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hz1 (by norm_num))
  have e5 : (z ^ 5)⁻¹ ≤ a / 8 := by
    have e : (z ^ 5)⁻¹ = a * (z ^ 3)⁻¹ := by rw [ha]; field_simp
    have h8 : (z ^ 3)⁻¹ ≤ 1 / 8 := by
      rw [← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : z ^ 1 ≤ z ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
      linarith
    rw [e]; have := mul_le_mul_of_nonneg_left h8 a0.le; linarith
  -- the gain
  have h4 : 1 / 2 * Φ * (1 + a / 4) ≤ Real.exp (U.v q.t - tp z) := by
    have h5 : -Real.log 2 + a / 4 ≤ s + 1 / s - tp z := by
      have h6 : a / 2 ≤ 1 / s - 1 / z := by
        have e : 1 / s - 1 / z = (z - s) / (s * z) := by field_simp
        rw [e, ha, le_div_iff₀ (by positivity)]
        have h7 : (z ^ 2)⁻¹ * (s * z) ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
        linarith
      rw [tp]; linarith
    have h7 := Real.add_one_le_exp (a / 4)
    calc 1 / 2 * Φ * (1 + a / 4) ≤ 1 / 2 * Φ * Real.exp (a / 4) := by gcongr; linarith
      _ = Real.exp (-Real.log 2 + a / 4) * Φ := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log two_pos]; ring
      _ ≤ Real.exp (s + 1 / s - tp z) * Φ := by gcongr
      _ = Real.exp (-tp z) * (Real.exp (s + 1 / s) * Φ) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Real.exp (-tp z) * Real.exp (U.v q.t) := mul_le_mul_of_nonneg_left h2.le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h5 : 1 / y ^ 4 ≤ 16 * a ^ 2 := by
    rw [← ea]
    have h6 : (z / 2) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h7 := one_div_le_one_div_of_le (by positivity) h6
    refine h7.trans (le_of_eq ?_)
    field_simp; norm_num
  have h10 : (z ^ (4 * kk d n r + 5))⁻¹ ≤ a ^ 2 :=
    le_trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hz1 (Nat.le_add_left 5 _))) ea5
  have h11 : 1 / 2 + 17 * a ^ 2 ≤ Real.exp (U.v q.t - tp z) / (Φ + W) := by
    rw [le_div_iff₀ (by linarith)]
    refine le_trans ?_ h4
    have h12 : W ≤ a ^ 2 * Φ := h3.trans (mul_le_mul_of_nonneg_right ea5 hFp.le)
    calc (1 / 2 + 17 * a ^ 2) * (Φ + W) ≤ (1 / 2 + 17 * a ^ 2) * (Φ + a ^ 2 * Φ) := by gcongr
      _ = Φ * ((1 / 2 + 17 * a ^ 2) * (1 + a ^ 2)) := by ring
      _ ≤ Φ * (1 / 2 * (1 + a / 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ hFp.le
          have h8 : a ^ 2 ≤ a / 900 := by nlinarith
          have h9 : a ^ 2 * a ^ 2 ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) (by nlinarith)
          nlinarith
      _ = _ := by ring
  linarith

/-- The region is in a fixed box. -/
lemma RG_sub (hz : Big U n r p₀ k v₀ z) {m : ℝ} (hm : z ≤ m + 1) (hm' : 10 ≤ m) (g : Mink d → ℝ) : RG U n z g ⊆
    {q : Mink d | q.t ≤ U.time (3 / 2 * m) ∧ q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1) ^ 4)} := by
  intro q hq
  have hz0 := hz.z0
  have h1 := hq.2.1
  have t1 := hz.bg.tp_bd; have t2 := hz.bg.wd4
  refine ⟨U.le_time_iff.2 (by linarith), ?_⟩
  rw [mem_closedBall_zero_iff]
  have h3 := hq.1.2
  rw [Stat.len_rho] at h3
  have h4 := U.v_sub_ge hq.1.1.le
  rw [hz.v_bot] at h4
  have h5 := hz.cnt
  have h6 : q.t - bot U n z (tp z) ≤ z ^ 2 := le_of_mul_le_mul_left (by linarith) U.g₀_pos
  have h7 : z ^ 4 ≤ (m + 1) ^ 4 := pow_le_pow_left₀ hz0.le hm 4
  linarith

/-- The number of events in the regions. -/
lemma ae_ncard' (U : Reg d) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop,
    (X ω ∩ {q : Mink d | q.t ≤ U.time (3 / 2 * n) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)}).Finite ∧
    ((X ω ∩ {q : Mink d | q.t ≤ U.time (3 / 2 * n) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)}).ncard : ℝ) ≤ Real.exp (2 * n) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  have key := ae_count hX (B := fun n : ℕ => {q : Mink d | q.t ≤ U.time (3 / 2 * n) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)})
    (b := fun n : ℕ => Real.exp (3 / 2 * n) * ((((n : ℝ) + 1) ^ 4) ^ d * (a + 1))) (fun n => ?_)
    (fun n => by positivity) ?_
  · filter_upwards [key] with ω h
    filter_upwards [h, hreal (eventually_exp_big (2 + 1 + 8 * d + 1) (show (0 : ℝ) < 1 / 2 by norm_num)),
      hreal (eventually_ge_atTop 2), hreal (eventually_ge_atTop (a + 1))]
      with n h1 h2 h3 h5
    refine ⟨h1.1, h1.2.trans ?_⟩
    have h6 : (((n : ℝ) + 1) ^ 4) ^ d ≤ (n : ℝ) ^ (8 * d) := by
      rw [← pow_mul, show 8 * d = 2 * (4 * d) by ring, pow_mul _ 2]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have hn0 : (0 : ℝ) < n := by linarith
    calc (n : ℝ) ^ 2 * (Real.exp (3 / 2 * n) * ((((n : ℝ) + 1) ^ 4) ^ d * (a + 1)))
        ≤ (n : ℝ) ^ 2 * (Real.exp (3 / 2 * n) * ((n : ℝ) ^ (8 * d) * n)) := by
          gcongr
      _ = Real.exp (3 / 2 * n) * (n : ℝ) ^ (2 + 1 + 8 * d) := by ring
      _ ≤ Real.exp (3 / 2 * n) * (n : ℝ) ^ (2 + 1 + 8 * d + 1) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Real.exp_pos _).le
      _ ≤ Real.exp (3 / 2 * n) * Real.exp (1 / 2 * n) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · have h1 : Measurable fun q : Mink d => q.t := measurable_fst
    have h2 : Measurable fun q : Mink d => q.x := measurable_snd
    exact (measurableSet_le h1 measurable_const).inter (h2 measurableSet_closedBall)
  · filter_upwards [hreal (eventually_ge_atTop (U.v U.η₁)), hreal (eventually_ge_atTop 0)] with n hn hn0
    rw [U.vol _ (U.le_time_iff.2 (by linarith)) _ measurableSet_closedBall, U.v_time,
      Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin, ha,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr; linarith

/-- **One step under a sinking barrier**, for all the barriers at once. -/
theorem ae_blocks (hn : 2 * k ≤ n) (hp : p₀ ≤ n) (hB : ∀ᶠ y : ℝ in atTop, Big U n r p₀ k v₀ y) {Ω : Type*}
    [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)}
    (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∃ y₀ : ℝ, 300 ≤ y₀ ∧ ∀ y, y₀ ≤ y → ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ v x, v₀ ≤ v → (v ^ p₀)⁻¹ ≤ F v x ∧ F v x ≤ v ^ k) →
      (∀ z, y ≤ z → z ≤ y + 1 → ∃ kp Mk, Su U n z kp Mk ∧ ∀ v x, kp.f (v + shf U z) ((U.len z)⁻¹ • x) = F v x) →
      ∀ D : Finset (X ω), (∀ q ∈ D, ‖(q : Mink d).x‖ ≤ y ^ 4 → Und U v₀ F y (q : Mink d)) → U.Far y D →
      Blocks (X ω) y D {q | ‖q.x‖ ≤ (y - Real.log 2) ^ 4 ∧ ¬ Und U v₀ F (y - Real.log 2) q} := by
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.1 hB
  filter_upwards [ae_fam (hB.mono fun y h => h.bg) hX, ae_ncard' U hX] with ω h1 h2
  have h2' := (tendsto_nat_floor_atTop (α := ℝ)).eventually h2
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (h1.and (h2'.and ((eventually_ge_atTop z₀).and
    (eventually_exp_big 2 (show (0 : ℝ) < 1 / 4 by norm_num)))))
  refine ⟨max y₀ 300, le_max_right _ _, fun y hy F hF hFk D hs hf => ?_⟩
  have hy40 := (le_max_right _ _).trans hy
  obtain ⟨⟨z, hyz, hz1, hz2, hb⟩, ⟨hfin, hcard⟩, hyz₀, h3e⟩ := hy₀ y ((le_max_left _ _).trans hy)
  have hz := hz₀ z (hyz₀.trans hyz)
  have hy0 : 0 < y := by linarith
  have hyf := Nat.floor_le hy0.le
  have hyf' := Nat.lt_floor_add_one y
  have h3 : (y ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨kp, Mk, hS, hkF⟩ := hFk z hyz (by linarith)
  obtain ⟨g, -, hg, hbad⟩ := hb _ ⟨kp, Mk, hS, rfl⟩
  have hclose : z - (z ^ 5)⁻¹ ≤ y := by
    have h4 : z ^ 5 ≤ y ^ 6 := by
      have h5 : z ^ 5 ≤ (2 * y) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have h6 : (2 * y) ^ 5 = 32 * y ^ 5 := by ring
      have h7 : y ^ 6 = y * y ^ 5 := by ring
      have h8 : 0 < y ^ 5 := by positivity
      nlinarith
    have h5 := inv_anti₀ (by have := hz.z0; positivity) h4
    linarith
  have hF0 : ∀ v x, v₀ ≤ v → 0 < F v x := fun v x hv =>
    lt_of_lt_of_le (by have := hz.v1; have : 0 < v := by linarith
                       positivity) (hF v x hv).1
  have hsub := RG_sub hz hz2 (by linarith) g
  have hRf : (X ω ∩ RG U n z g).Finite := hfin.subset (inter_subset_inter_right _ hsub)
  classical
  refine ⟨hreg U n z (tp z) (rho U z), RG U n z g, fun q => if q ∈ RG U n z g then g (sc U z q) else 1,
    Stat.upper_hreg _ _ _ _ _, fun q hq => hq.1, hRf, ?_, fun x hx hxH => ?_, ?_, fun q hq => ?_⟩
  · refine le_trans ?_ (hcard.trans (Real.exp_le_exp.2 (by linarith)))
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ hsub) hfin
  · exact det1' hz hn hkF hF0 (fun v x hv => (hF v x hv).2) hS hg hclose hyz hxH (fun h => hs x hx h) (fun h => hf x hx h)
  · refine (Stat.badProb_mono (V := fun q => g (sc U z q)) (g := 1 / z ^ 4) fun x hx => ?_).trans
      (hbad.trans (Real.exp_le_exp.2 ?_))
    · rw [ite_eq_left hx.2]
      have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hy0.le hyz 4)
      linarith
    · have h4 : Real.exp (1 / 4 * y) ≤ Real.exp (z / 4) := Real.exp_le_exp.2 (by linarith)
      nlinarith
  · obtain ⟨h3, h4⟩ := det2' hz hp hkF (fun v x hv => (hF v x hv).1) hS hg hclose hyz hq.1 hq.2
    refine ⟨h3, ?_⟩
    change _ ≤ if q ∈ RG U n z g then g (sc U z q) else 1
    by_cases h5 : q ∈ RG U n z g
    · rw [ite_eq_left h5]; exact h4 h5
    · rw [ite_eq_right h5]
      have : 1 / y ^ 4 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by
        have : y ≤ y ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith)
      linarith

end Sink

end UniverseBirth
