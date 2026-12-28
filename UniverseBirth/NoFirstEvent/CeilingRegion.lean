/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.CeilingAtScale

/-!
# The ceilings at the scale `J`, level `y`: the region
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

variable {d : ℕ}

/-- The data of a ceiling at the scale `J`, level `y`. -/
structure Lvl {U : Uni d} (P : Par U) (J y t₀ : ℝ) (kp : Jet d) (ck : ℕ) : Prop where
  big : Big P J
  yl : J / 3 ≤ y
  yu : y ≤ J
  ht : U.v t₀ = y - 4 * Real.log J
  gk : kp.Good (J + P.c₂ + 1) ((U.g₁⁻¹) ^ 2) ((U.g₀⁻¹) ^ 2) P.K P.δ
  kf : ∀ v < J + P.c₂ + 1, ∀ x, kp.f v x ≤ J ^ ck

namespace Par

variable {U : Uni d} (P : Par U)

/-- The radius of the region. -/
noncomputable def rad (J y : ℝ) : ℝ := 3 / 2 * J ^ 2 - (J - y) + 3 * Real.log J / P.l
/-- The largest coordinate. -/
noncomputable def rad' (J y : ℝ) : ℝ := P.rad J y + (4 * Real.log J + P.c₂ + 1) / U.g₀

/-- The region where the ceiling matters. -/
def reg (J y t₀ : ℝ) : Set (Mink d) := {z | t₀ < z.t ∧ ∀ i, |z.x i| < P.rad J y + (z.t - t₀)}

/-- The box where all the bounds hold. -/
def bx (J y t₀ : ℝ) : Set (Mink d) :=
  {z | t₀ ≤ z.t ∧ U.v z.t ≤ y + P.c₂ + 1 / 2 ∧ ∀ i, |z.x i| ≤ P.rad' J y}

end Par

namespace Lvl

variable {U : Uni d} {P : Par U} {J y t₀ : ℝ} {kp : Jet d} {ck : ℕ} (h : Lvl P J y t₀ kp ck)
include h

lemma J0 : 0 < J := by linarith [h.big.J2]
lemma log0 : 0 ≤ Real.log J := Real.log_nonneg (by linarith [h.big.J2])
lemma pow_eq (n : ℕ) : J ^ n = Real.exp (n * Real.log J) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log h.J0, Real.rpow_natCast]
lemma t₀_ge : 0 ≤ U.v t₀ ∧ U.η₁ ≤ t₀ := by
  have h1 := h.big.logJ
  have h2 := le_abs_self (U.v U.η₁)
  have h3 := h.yl
  have h4 := h.ht
  have h5 := abs_nonneg (U.v U.η₁)
  exact ⟨by linarith, U.v_strictMono.le_iff_le.1 (by linarith)⟩

/-- Exponentials of constants. -/
lemma expc {a : ℝ} (ha : a ≤ U.g₁ + 2 * P.c₂ + 2) : 4 * Real.exp a ≤ J :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ha) (by norm_num)).trans h.big.expJ

lemma g₁0 : 0 ≤ U.g₁ := U.g₀_pos.le.trans ((U.g_ge 0).trans (U.g_le 0))

lemma good : (P.jet J kp).Good (J + P.c₂ + 1) ((U.g₁⁻¹) ^ 2) ((U.g₀⁻¹) ^ 2) P.K P.δ :=
  P.good_jet h.big h.gk

lemma const_ge {v : ℝ} (hv : v < J + P.c₂ + 1) : Real.exp (-(P.c₂ + 1)) ≤ Real.exp (J⁻¹ * (J - v)) := by
  refine Real.exp_le_exp.2 ?_
  have hJ := h.J0
  have h1 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.big.J2])
  have h2 := P.hc
  have h3 : 0 < J⁻¹ := inv_pos.2 hJ
  by_cases h4 : v ≤ J
  · have := mul_nonneg h3.le (sub_nonneg.2 h4); linarith
  · push Not at h4
    nlinarith

lemma walls_nonneg (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ (P.walls J).f v x := by
  rw [P.walls_f]
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)

lemma f_low {v : ℝ} (hv : v < J + P.c₂ + 1) (x : EuclideanSpace ℝ (Fin d)) :
    J⁻¹ * Real.exp (-(P.c₂ + 1)) ≤ (P.jet J kp).f v x := by
  rw [P.jet_f]
  have h1 := mul_le_mul_of_nonneg_left (h.const_ge hv) (inv_pos.2 h.J0).le
  have h2 := h.gk.f_nonneg v hv x
  have h3 := h.walls_nonneg v x
  linarith

lemma S_low {v : ℝ} (hv : v < J + P.c₂ + 1) (x : EuclideanSpace ℝ (Fin d)) :
    J⁻¹ * (J⁻¹ * Real.exp (-(P.c₂ + 1))) ≤ (P.jet J kp).S v x := by
  rw [P.jet_S]
  have hJ := inv_pos.2 h.J0
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.const_ge hv) hJ.le) hJ.le
  have h2 := h.gk.S_nonneg v hv x
  have h3 := (P.good_walls J (J + P.c₂ + 1)).S_nonneg v hv x
  linarith

lemma expm : J⁻¹ ≤ Real.exp (-(P.c₂ + 1)) := by
  rw [Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have h1 := h.expc (a := P.c₂ + 1) (by have := P.hc; have := h.g₁0; linarith)
  linarith [Real.exp_pos (P.c₂ + 1)]

lemma v_lt {z : Mink d} (hz : z ∈ P.bx J y t₀) : U.v z.t < J + P.c₂ + 1 := by
  linarith [hz.2.1, h.yu]

lemma wall_rad : P.l * P.rad J y = 3 / 2 * P.l * J ^ 2 - P.l * (J - y) + 3 * Real.log J := by
  have := P.l_pos; rw [Par.rad]; field_simp

/-- The wall is large at the boundary of the region. -/
lemma wall_low {v : ℝ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hx : P.rad J y - 2 ≤ |x i|) :
    1 / 2 * Real.exp (P.l * (y - v) - 2 * P.l + 3 * Real.log J) ≤ (P.walls J).f v x := by
  rw [P.walls_f]
  have h1 : Real.exp (P.l * (J - v)) * Real.cosh (P.l * x i) ≤
      ∑ i, Real.exp (P.l * (J - v)) * Real.cosh (P.l * x i) :=
    Finset.single_le_sum (f := fun i => Real.exp (P.l * (J - v)) * Real.cosh (P.l * x i))
      (fun i _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) (Finset.mem_univ i)
  have hl := P.l_pos
  have h2 : 1 / 2 * Real.exp (P.l * |x i|) ≤ Real.cosh (P.l * x i) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos hl, Real.cosh_eq]
    linarith [Real.exp_pos (-(P.l * |x i|))]
  have h3 := mul_le_mul_of_nonneg_left hx hl.le
  have h4 := h.wall_rad
  rw [mul_sub] at h3
  calc 1 / 2 * Real.exp (P.l * (y - v) - 2 * P.l + 3 * Real.log J)
      ≤ 1 / 2 * Real.exp (-(3 / 2 * P.l * J ^ 2) + (P.l * (J - v) + P.l * |x i|)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        linarith
    _ = Real.exp (-(3 / 2 * P.l * J ^ 2)) * (Real.exp (P.l * (J - v)) * (1 / 2 * Real.exp (P.l * |x i|))) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp (-(3 / 2 * P.l * J ^ 2)) * (Real.exp (P.l * (J - v)) * Real.cosh (P.l * x i)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- The wall is at most a power of `J` in the box. -/
lemma wall_up {z : Mink d} (hz : z ∈ P.bx J y t₀) : (P.walls J).f (U.v z.t) z.x ≤ J ^ 7 := by
  rw [P.walls_f]
  have hl := P.l_pos
  have hl' := P.l_le
  have hg := U.g₀_pos
  have hL := h.log0
  have hc := P.hc
  have hv : U.v t₀ ≤ U.v z.t := U.v_strictMono.monotone hz.1
  have h1 : ∀ i ∈ Finset.univ, Real.exp (P.l * (J - U.v z.t)) * Real.cosh (P.l * z.x i) ≤
      Real.exp (3 / 2 * P.l * J ^ 2 + 5 * Real.log J + P.c₂ + 1) := fun i _ => by
    have h2 : Real.cosh (P.l * z.x i) ≤ Real.exp (P.l * P.rad' J y) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos hl]
      have h3 := mul_le_mul_of_nonneg_left (hz.2.2 i) hl.le
      have h4 : Real.cosh (P.l * |z.x i|) ≤ Real.exp (P.l * |z.x i|) := by
        rw [Real.cosh_eq]
        have : Real.exp (-(P.l * |z.x i|)) ≤ Real.exp (P.l * |z.x i|) :=
          Real.exp_le_exp.2 (by have := mul_nonneg hl.le (abs_nonneg (z.x i)); linarith)
        linarith
      exact h4.trans (Real.exp_le_exp.2 h3)
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Par.rad', mul_add, h.wall_rad]
    have h5 : P.l * ((4 * Real.log J + P.c₂ + 1) / U.g₀) = P.l / U.g₀ * (4 * Real.log J + P.c₂ + 1) := by ring
    have h6 := mul_le_mul_of_nonneg_right P.l_div (by linarith : 0 ≤ 4 * Real.log J + P.c₂ + 1)
    have h7 : P.l * (y - U.v z.t) ≤ P.l * (4 * Real.log J) :=
      mul_le_mul_of_nonneg_left (by rw [h.ht] at hv; linarith) hl.le
    have h8 := mul_le_mul_of_nonneg_right hl' (by linarith : 0 ≤ 4 * Real.log J)
    rw [h5]; linarith
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
  have e : Real.exp (-(3 / 2 * P.l * J ^ 2)) * (d * Real.exp (3 / 2 * P.l * J ^ 2 + 5 * Real.log J + P.c₂ + 1)) =
      d * (Real.exp (P.c₂ + 1) * J ^ 5) := by
    rw [h.pow_eq 5, ← Real.exp_add, mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
  rw [e]
  have h3 := h.expc (a := P.c₂ + 1) (by have := h.g₁0; linarith)
  have hJ := h.J0
  calc (d : ℝ) * (Real.exp (P.c₂ + 1) * J ^ 5) ≤ J * (J * J ^ 5) := by
        have := h.big.dJ
        have : Real.exp (P.c₂ + 1) ≤ J := by linarith [Real.exp_pos (P.c₂ + 1)]
        gcongr
    _ = J ^ 7 := by ring

lemma f_up {z : Mink d} (hz : z ∈ P.bx J y t₀) : (P.jet J kp).f (U.v z.t) z.x ≤ J ^ (ck + 9) := by
  rw [P.jet_f]
  have hJ := h.J0
  have h1 := h.kf _ (h.v_lt hz) z.x
  have h2 := h.wall_up hz
  have hv : U.v t₀ ≤ U.v z.t := U.v_strictMono.monotone hz.1
  have h3 : J⁻¹ * Real.exp (J⁻¹ * (J - U.v z.t)) ≤ J := by
    have h4 : J⁻¹ * (J - U.v z.t) ≤ 1 := by
      rw [inv_mul_le_iff₀ hJ]; linarith [h.t₀_ge.1]
    have h5 : Real.exp (J⁻¹ * (J - U.v z.t)) ≤ J := by
      have := h.expc (a := 1) (by have := h.g₁0; have := P.hc; linarith)
      have := Real.exp_le_exp.2 h4; linarith [Real.exp_pos 1]
    have h6 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.big.J2])
    calc _ ≤ 1 * J := mul_le_mul h6 h5 (Real.exp_pos _).le zero_le_one
      _ = J := one_mul _
  have k1 : J ^ ck ≤ J ^ (ck + 7) := pow_le_pow_right₀ (by linarith [h.big.J2]) (by omega)
  have k2 : J ^ 7 ≤ J ^ (ck + 7) := pow_le_pow_right₀ (by linarith [h.big.J2]) (by omega)
  have k3 : J ≤ J ^ (ck + 7) := le_self_pow₀ (by linarith [h.big.J2]) (by omega)
  have k4 : J ^ (ck + 9) = J ^ 2 * J ^ (ck + 7) := by ring
  have k5 : 4 ≤ J ^ 2 := by nlinarith [h.big.J2]
  have k6 : 0 < J ^ (ck + 7) := by positivity
  nlinarith

lemma convex_bx : Convex ℝ (P.bx J y t₀) := by
  have e : P.bx J y t₀ = {z : Mink d | t₀ ≤ z.t} ∩ ({z | U.v z.t ≤ y + P.c₂ + 1 / 2} ∩ ⋂ i, {z | |z.x i| ≤ P.rad' J y}) := by
    ext z; simp only [mem_inter_iff, mem_iInter]; exact Iff.rfl
  have hlt : IsLinearMap ℝ fun z : Mink d => z.t := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hlx : ∀ i, IsLinearMap ℝ fun z : Mink d => z.x i := fun i => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [e]
  refine (convex_halfSpace_ge (𝕜 := ℝ) (β := ℝ) hlt t₀).inter (Convex.inter ?_ (convex_iInter fun i => ?_))
  · have hm : Monotone U.v := U.v_strictMono.monotone
    have hcv : Convex ℝ {a : ℝ | U.v a ≤ y + P.c₂ + 1 / 2} := by
      have ho : ({a : ℝ | U.v a ≤ y + P.c₂ + 1 / 2}).OrdConnected := ⟨fun a _ b hb x hx => (hm hx.2).trans hb⟩
      exact ho.convex
    exact hcv.is_linear_preimage hlt
  · have e2 : {z : Mink d | |z.x i| ≤ P.rad' J y} = {z | -P.rad' J y ≤ z.x i} ∩ {z | z.x i ≤ P.rad' J y} := by
      ext z; exact abs_le (a := z.x i) (b := P.rad' J y)
    rw [e2]; exact (convex_halfSpace_ge (𝕜 := ℝ) (β := ℝ) (hlx i) _).inter (convex_halfSpace_le (𝕜 := ℝ) (β := ℝ) (hlx i) _)

lemma rad'_le : P.rad' J y ≤ 2 * J ^ 2 ∧ J ^ 2 ≤ P.rad J y := by
  have h1 := h.big.posJ
  have h2 : 3 * Real.log J / P.l = 6 * Real.log J / P.δ := by
    have := P.small.δ_pos; rw [Par.l]; field_simp; ring
  have h3 := h.yu
  have h4 := h.yl
  have h5 := h.log0
  have h6 : 0 ≤ 3 * Real.log J / P.l := div_nonneg (by linarith) P.l_pos.le
  have h7 := h.big.J2
  refine ⟨?_, ?_⟩
  · rw [Par.rad', Par.rad, h2]; linarith
  · rw [Par.rad]; nlinarith

lemma bdd_bx {z : Mink d} (hz : z ∈ P.bx J y t₀) : ‖z‖ ≤ J ^ 4 := by
  have hJ := h.J0
  have hg := U.g₀_pos
  refine max_le ?_ ?_
  · change |z.t| ≤ J ^ 4
    have h1 : U.η₁ ≤ z.t := h.t₀_ge.2.trans hz.1
    have h2 := U.v_sub_ge h1
    have h3 : z.t - U.η₁ ≤ (J + P.c₂ + 1 + |U.v U.η₁|) / U.g₀ := by
      rw [le_div_iff₀ hg]
      have := h.v_lt hz; have := neg_abs_le (U.v U.η₁); linarith
    have h4 := h.big.timJ
    have h5 : |z.t| ≤ |U.η₁| + (z.t - U.η₁) := by
      have := abs_add_le U.η₁ (z.t - U.η₁)
      rwa [add_sub_cancel, abs_of_nonneg (sub_nonneg.2 h1)] at this
    have : J ^ 2 ≤ J ^ 4 := pow_le_pow_right₀ (by linarith [h.big.J2]) (by norm_num)
    linarith
  · change ‖z.x‖ ≤ J ^ 4
    refine (norm_le_of_coord hz.2.2).trans ?_
    have h1 := h.rad'_le
    have h2 := h.big.dJ
    have h3 := h.big.J2
    have h4 : 0 ≤ P.rad' J y := by
      have := div_nonneg (by linarith [h.log0, P.hc] : 0 ≤ 4 * Real.log J + P.c₂ + 1) hg.le
      rw [Par.rad']; nlinarith
    calc (d : ℝ) * P.rad' J y ≤ J * (2 * J ^ 2) := mul_le_mul h2 h1.1 h4 hJ.le
      _ ≤ J * (J * J ^ 2) := by gcongr
      _ = J ^ 4 := by ring

/-- The configuration. -/
noncomputable def cfg : Cfg d where
  U := U
  F := P.jet J kp
  v₁ := J + P.c₂ + 1
  s₀ := (U.g₁⁻¹) ^ 2
  s₁ := (U.g₀⁻¹) ^ 2
  K := P.K
  δ := P.δ
  K₁ := P.K₁
  J := J
  y := y
  m₀ := J⁻¹ * Real.exp (-(P.c₂ + 1))
  k := ck + 4 * d + 20
  s := P.bx J y t₀
  m₀_pos := mul_pos (inv_pos.2 h.J0) (Real.exp_pos _)
  f_low := fun v hv x => h.f_low hv x
  conv := h.convex_bx
  good := h.good
  small := P.small
  hℓ := fun η => by
    have h1 := U.g₀_pos.trans_le (U.g_ge η)
    exact ⟨pow_le_pow_left₀ (inv_pos.2 (h1.trans_le (U.g_le η))).le (inv_anti₀ h1 (U.g_le η)) 2,
      pow_le_pow_left₀ (inv_pos.2 h1).le (inv_anti₀ U.g₀_pos (U.g_ge η)) 2⟩
  hlip := P.hlip
  J2 := h.big.J2
  g₁J := h.big.g₁J
  g₀J := h.big.g₀J
  LJ := h.big.LJ
  KJ := h.big.KJ
  lt := fun z hz => h.v_lt hz
  after := fun z hz => h.t₀_ge.2.trans hz.1
  f_ge := fun z hz => by
    have hJ := h.J0
    refine le_trans ?_ (h.f_low (h.v_lt hz) z.x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.expm (inv_pos.2 hJ).le)
    rw [← mul_inv, ← sq]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [h.big.J2]) (by omega))
  f_le := fun z hz => (h.f_up hz).trans (pow_le_pow_right₀ (by linarith [h.big.J2]) (by omega))
  E_ge := fun z hz => by
    have hJ := h.J0
    have hv : U.v t₀ ≤ U.v z.t := U.v_strictMono.monotone hz.1
    have h1 : (J ^ 4)⁻¹ ≤ Real.exp (U.v z.t - y) := by
      rw [h.pow_eq 4, ← Real.exp_neg]
      refine Real.exp_le_exp.2 ?_
      rw [h.ht] at hv; push_cast; linarith
    exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [h.big.J2]) (by omega))).trans h1
  E_le := fun z hz => by
    have h1 := h.expc (a := U.v z.t - y) (by have := h.g₁0; have := P.hc; linarith [hz.2.1])
    have h2 := Real.exp_pos (U.v z.t - y)
    exact (by linarith : Real.exp (U.v z.t - y) ≤ J).trans (le_self_pow₀ (by linarith [h.big.J2]) (by omega))
  S_ge := fun z hz => by
    have hJ := h.J0
    refine le_trans ?_ (h.S_low (h.v_lt hz) z.x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.expm (inv_pos.2 hJ).le)
      (inv_pos.2 hJ).le)
    rw [← mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc J * (J * J) = J ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith [h.big.J2]) (by omega)

lemma cfg_W (z : Mink d) : h.cfg.W z = Real.exp (U.v z.t - y) / (P.jet J kp).f (U.v z.t) z.x := rfl

lemma reg_sub {z : Mink d} (hz : z ∈ P.reg J y t₀) {e : ℝ} (hv : U.v z.t ≤ y + P.c₂ + e) (he : e ≤ 1 / 2) :
    z ∈ P.bx J y t₀ := by
  have hg := U.g₀_pos
  refine ⟨hz.1.le, by linarith, fun i => (hz.2 i).le.trans ?_⟩
  rw [Par.rad']
  have h1 := U.v_sub_ge hz.1.le
  rw [h.ht] at h1
  have : z.t - t₀ ≤ (4 * Real.log J + P.c₂ + 1) / U.g₀ := by rw [le_div_iff₀ hg]; linarith
  linarith

/-- Under the threshold near the bottom of the region. -/
lemma W_bottom {z : Mink d} (hz : U.v z.t ≤ y - 4 * Real.log J + U.g₁) : h.cfg.W z ≤ (J⁻¹) ^ 2 / 4 := by
  have hJ := h.J0
  have hc := P.hc
  have hL := h.log0
  have hv : U.v z.t < J + P.c₂ + 1 := by
    have h1 := h.expc (a := U.g₁) (by linarith)
    have h2 := Real.add_one_le_exp U.g₁
    by_contra h3
    push Not at h3
    have h4 := h.yu
    have h5 : 4 * Real.log J ≤ U.g₁ := by linarith
    have h6 := Real.exp_le_exp.2 h5
    rw [show 4 * Real.log J = ((4 : ℕ) : ℝ) * Real.log J by norm_num, ← h.pow_eq 4] at h6
    have h7 : J ≤ J ^ 4 := le_self_pow₀ (by linarith [h.big.J2]) (by norm_num)
    linarith [Real.exp_pos U.g₁]
  have hf := h.f_low hv z.x
  have hm : 0 < J⁻¹ * Real.exp (-(P.c₂ + 1)) := mul_pos (inv_pos.2 hJ) (Real.exp_pos _)
  rw [cfg_W, div_le_iff₀ (hm.trans_le hf)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  have h1 : Real.exp (U.v z.t - y) ≤ Real.exp U.g₁ * (J ^ 4)⁻¹ := by
    rw [h.pow_eq 4, ← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith
  refine h1.trans ?_
  have h2 := h.expc (a := U.g₁ + (P.c₂ + 1)) (by linarith)
  rw [Real.exp_add] at h2
  rw [Real.exp_neg]
  have p1 := Real.exp_pos (P.c₂ + 1)
  have e1 : (J⁻¹) ^ 2 / 4 * (J⁻¹ * (Real.exp (P.c₂ + 1))⁻¹) = J / (4 * J ^ 4 * Real.exp (P.c₂ + 1)) := by
    field_simp
  rw [e1, le_div_iff₀ (by positivity)]
  have e2 : Real.exp U.g₁ * (J ^ 4)⁻¹ * (4 * J ^ 4 * Real.exp (P.c₂ + 1)) =
      4 * (Real.exp U.g₁ * Real.exp (P.c₂ + 1)) := by field_simp
  rw [e2]; exact h2

/-- Under the threshold near the side of the region. -/
lemma W_side {z : Mink d} (hz : U.v z.t ≤ y + P.c₂) {i : Fin d} (hx : P.rad J y - 2 ≤ |z.x i|) :
    h.cfg.W z ≤ (J⁻¹) ^ 2 / 2 := by
  have hJ := h.J0
  have hc := P.hc
  have hl := P.l_pos
  have hl' := P.l_le
  have hv : U.v z.t < J + P.c₂ + 1 := by linarith [h.yu]
  have h1 := h.wall_low (v := U.v z.t) hx
  have hf : (P.walls J).f (U.v z.t) z.x ≤ (P.jet J kp).f (U.v z.t) z.x := by
    rw [P.jet_f]
    have h2 := h.gk.f_nonneg _ hv z.x
    have h3 := mul_pos (inv_pos.2 hJ) (Real.exp_pos (J⁻¹ * (J - U.v z.t)))
    linarith
  have h0 := (mul_pos one_half_pos (Real.exp_pos (P.l * (y - U.v z.t) - 2 * P.l + 3 * Real.log J))).trans_le h1
  rw [cfg_W, div_le_iff₀ (h0.trans_le hf)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1.trans hf) (by positivity))
  have h2 := h.expc (a := 2 * P.c₂ + 1) (by have := h.g₁0; linarith)
  have h3 : Real.exp (U.v z.t - y) ≤
      Real.exp (2 * P.c₂ + 1) * Real.exp (P.l * (y - U.v z.t) - 2 * P.l) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  rw [Real.exp_add, show 3 * Real.log J = ((3 : ℕ) : ℝ) * Real.log J by norm_num, ← h.pow_eq 3]
  refine h3.trans ?_
  have e : (J⁻¹) ^ 2 / 2 * (1 / 2 * (Real.exp (P.l * (y - U.v z.t) - 2 * P.l) * J ^ 3)) =
      J / 4 * Real.exp (P.l * (y - U.v z.t) - 2 * P.l) := by field_simp; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

omit h in
lemma isOpen_reg : IsOpen (P.reg J y t₀) := by
  have e : P.reg J y t₀ = {z : Mink d | t₀ < z.t} ∩ ⋂ i, {z | |z.x i| < P.rad J y + (z.t - t₀)} := by
    ext z; simp only [mem_inter_iff, mem_iInter]; exact Iff.rfl
  have ct : Continuous fun z : Mink d => z.t := continuous_fst
  have cx : ∀ i, Continuous fun z : Mink d => z.x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp continuous_snd
  rw [e]
  exact (isOpen_lt continuous_const ct).inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt (cx i).abs (continuous_const.add (ct.sub continuous_const)))

omit h in
lemma upper_reg : IsUpperSet (P.reg J y t₀) := by
  intro z w hzw hz
  have h1 : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
  have h0 := norm_nonneg (w.x - z.x)
  refine ⟨by linarith [hz.1], fun i => ?_⟩
  have h2 : |w.x i - z.x i| ≤ ‖w.x - z.x‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (w.x - z.x) i
  have h3 := hz.2 i
  have h4 : |w.x i| ≤ |z.x i| + |w.x i - z.x i| := by
    have := abs_add_le (z.x i) (w.x i - z.x i); rwa [add_sub_cancel] at this
  linarith

lemma margin {z : Mink d} (hz : z ∈ P.reg J y t₀) (hv : U.v z.t ≤ y + P.c₂)
    (hW : (J⁻¹) ^ 2 / 2 < h.cfg.W z) {w : Mink d} (hw : ‖w - z‖ ≤ 1 / (2 * (U.g₁ + 1))) :
    w ∈ P.reg J y t₀ ∩ P.bx J y t₀ := by
  have hJ := h.J0
  have hg1 := h.g₁0
  have hp : 0 < (J⁻¹) ^ 2 := by positivity
  have hle : 1 / (2 * (U.g₁ + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have ht : |w.t - z.t| ≤ 1 / (2 * (U.g₁ + 1)) :=
    (norm_fst_le (w - z : ℝ × EuclideanSpace ℝ (Fin d))).trans hw
  have hx : ∀ i, |w.x i - z.x i| ≤ 1 / 2 := fun i => by
    have h1 : |w.x i - z.x i| ≤ ‖w.x - z.x‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (w.x - z.x) i
    exact h1.trans (((norm_snd_le (w - z : ℝ × EuclideanSpace ℝ (Fin d))).trans hw).trans hle)
  have hvle : ∀ {a b : ℝ}, a ≤ b → U.v b - U.v a ≤ U.g₁ * (b - a) := fun {a b} hab =>
    image_sub_le_mul_sub_of_deriv_le (fun x => (U.deriv_v x).differentiableAt)
      (fun x => by rw [(U.deriv_v x).deriv]; exact U.g_le x) hab
  have h1 : t₀ + 1 < z.t := by
    by_contra h2
    push Not at h2
    have h3 := hvle hz.1.le
    have h4 : U.g₁ * (z.t - t₀) ≤ U.g₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) hg1
    have := h.W_bottom (z := z) (by rw [← h.ht]; linarith)
    linarith
  have h2 : ∀ i, |z.x i| < P.rad J y - 2 := fun i => by
    by_contra h3
    push Not at h3
    have := h.W_side hv h3
    linarith
  have ht' := abs_le.1 ht
  have hw1 : w ∈ P.reg J y t₀ := by
    refine ⟨by linarith, fun i => ?_⟩
    have h4 : |w.x i| ≤ |z.x i| + |w.x i - z.x i| := by
      have := abs_add_le (z.x i) (w.x i - z.x i); rwa [add_sub_cancel] at this
    have := h2 i; have := hx i; linarith
  refine ⟨hw1, h.reg_sub hw1 (e := 1 / 2) ?_ le_rfl⟩
  have hg : U.g₁ * (1 / (2 * (U.g₁ + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  rcases le_total w.t z.t with h5 | h5
  · have := U.v_strictMono.monotone h5; linarith
  · have h6 := hvle h5
    have h7 := mul_le_mul_of_nonneg_left (show w.t - z.t ≤ 1 / (2 * (U.g₁ + 1)) by linarith) hg1
    linarith

/-- The region of the ceiling. -/
noncomputable def region : h.cfg.Reg where
  H := P.reg J y t₀
  vb := y + P.c₂
  ρ := 1 / (2 * (U.g₁ + 1))
  γ := (J⁻¹) ^ 2
  R := J ^ 4
  openH := isOpen_reg
  upperH := upper_reg
  hs := fun z hz hv => h.reg_sub hz (e := 0) (by rw [add_zero]; exact hv) (by norm_num)
  γ_pos := by have := h.J0; positivity
  ρ_pos := by have := h.g₁0; positivity
  vb_lt := by have := h.yu; change y + P.c₂ < J + P.c₂ + 1; linarith
  margin := fun z hz hv hW w hw => h.margin hz hv hW hw
  R_nonneg := by have := h.J0; positivity
  bdd := fun z hz => h.bdd_bx hz
  R_le := by
    have hJ := h.big.J2
    have h1 : 1 ≤ J ^ 4 := one_le_pow₀ (by linarith)
    calc J ^ 4 + 1 ≤ J ^ 5 := by rw [pow_succ J 4]; nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by change 5 ≤ ck + 4 * d + 20; omega)
  sect := by
    have hJ := h.J0
    rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    refine (mul_le_mul_right h.big.volE _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← pow_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by linarith [h.big.J2]) (by change 4 * d + 1 ≤ ck + 4 * d + 20; omega)
  vol := by
    have hJ := h.J0
    have h1 : P.bx J y t₀ ⊆ Metric.closedBall (0 : Mink d) (J ^ 4) := fun z hz => by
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
    exact pow_le_pow_right₀ (by linarith [h.big.J2]) (by change 4 * (d + 1) + 1 ≤ ck + 4 * d + 20; omega)

/-- **The ceiling at the scale `J`, level `y`.** -/
theorem exists_ceil : ∃ S : Ceil d (J ^ (12 * (ck + 4 * d + 20) + 40)) (Real.exp y), S.μ = U.μ ∧
    S.D = {z | z ∈ P.reg J y t₀ ∧ U.v z.t ≤ y + P.c₂ ∧ Real.exp (U.v z.t - y) / (P.jet J kp).f (U.v z.t) z.x ≤ 1} ∧
    ∀ z ∈ S.D, S.U z = Real.exp (U.v z.t - y) / (P.jet J kp).f (U.v z.t) z.x - (J⁻¹) ^ 2 / 2 := by
  have hJ := h.J0
  have hg1 := h.g₁0
  have hρ : 4 / h.region.Λ ≤ h.region.ρ := by
    change 4 / J ^ (12 * (ck + 4 * d + 20) + 40) ≤ 1 / (2 * (U.g₁ + 1))
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : J ≤ J ^ (12 * (ck + 4 * d + 20) + 40) := le_self_pow₀ (by linarith [h.big.J2]) (by omega)
    linarith [h.big.ρJ]
  exact ⟨h.region.ceil hρ, rfl, rfl, fun z hz => h.region.V_eq_of hz.1 hz.2.1⟩

end Lvl

end UniverseBirth
