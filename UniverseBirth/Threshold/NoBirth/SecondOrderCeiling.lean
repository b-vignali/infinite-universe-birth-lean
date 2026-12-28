/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.CeilingHypotheses
public import UniverseBirth.Threshold.NoBirth.SecondOrderSupersolution

/-!
# Ceilings with errors of the second order

The same construction as in `Supersolution/CeilingRegularity.lean`, for `Jet.Fine` in place of `Jet.Good`, on a convex open set `O`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

variable {d : ℕ}

open Mink

/-- A supersolution on a convex region, with bounds. -/
structure JCfg (d : ℕ) where
  U : Uni d
  F : Jet d
  M : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  P : Set (ℝ × EuclideanSpace ℝ (Fin d))
  O : Set (Mink d)
  (v₁ q ω δ J y : ℝ)
  l : ℝ → ℝ
  (m₀ : ℝ)
  k : ℕ
  s : Set (Mink d)
  openO : IsOpen O
  convO : Convex ℝ O
  OP : ∀ z ∈ O, (U.v z.t, z.x) ∈ P
  O_lt : ∀ z ∈ O, U.v z.t < v₁
  m₀_pos : 0 < m₀
  f_low : ∀ z ∈ O, m₀ ≤ F.f (U.v z.t) z.x
  conv : Convex ℝ s
  good : F.Fine M P q l ω δ
  hq : 1 ≤ q
  hδ : q ^ 2 * δ ≤ 1 / 10000
  hδ1 : δ ≤ 1
  hℓ : ∀ z ∈ O, ((U.g z.t)⁻¹) ^ 2 = l (U.v z.t)
  hlq : ∀ v, l v ≤ q
  hlip : U.Lg * (U.g₀⁻¹) ^ 2 ≤ ω
  J2 : 2 ≤ J
  g₁J : U.g₁ ≤ J
  g₀J : U.g₀⁻¹ ≤ J
  LJ : U.Lg ≤ J
  lt : ∀ z ∈ s, z ∈ O
  after : ∀ z ∈ s, U.η₁ ≤ z.t
  f_ge : ∀ z ∈ s, (J ^ k)⁻¹ ≤ F.f (U.v z.t) z.x
  f_le : ∀ z ∈ s, F.f (U.v z.t) z.x ≤ J ^ k
  E_ge : ∀ z ∈ s, (J ^ k)⁻¹ ≤ Real.exp (U.v z.t - y)
  E_le : ∀ z ∈ s, Real.exp (U.v z.t - y) ≤ J ^ k
  S_ge : ∀ z ∈ s, (J ^ k)⁻¹ ≤ F.S (U.v z.t) z.x

namespace JCfg

variable (C : JCfg d)

lemma J0 : 0 < C.J := by linarith [C.J2]

lemma g_pos (η : ℝ) : 0 < C.U.g η := C.U.g₀_pos.trans_le (C.U.g_ge η)

lemma Lg0 : 0 ≤ C.U.Lg := by
  have := (abs_nonneg _).trans (C.U.g_lip 1 0); simpa using this

/-- The functions on events. -/
noncomputable def f (z : Mink d) : ℝ := C.F.f (C.U.v z.t) z.x
noncomputable def fv (z : Mink d) : ℝ := C.F.fv (C.U.v z.t) z.x
noncomputable def G (z : Mink d) : EuclideanSpace ℝ (Fin d) := C.F.G (C.U.v z.t) z.x
noncomputable def N (z : Mink d) : ℝ := C.F.N (C.U.v z.t) z.x
noncomputable def Q (z : Mink d) : ℝ := C.F.Q (C.U.g z.t)⁻¹ (C.U.v z.t) z.x
noncomputable def E (z : Mink d) : ℝ := Real.exp (C.U.v z.t - C.y)
noncomputable def W (z : Mink d) : ℝ := C.E z * (C.f z)⁻¹

lemma f_pos' {z : Mink d} (hz : z ∈ C.O) : 0 < C.f z := C.m₀_pos.trans_le (C.f_low _ hz)

lemma f_pos {z : Mink d} (hz : z ∈ C.s) : 0 < C.f z := C.f_pos' (C.lt z hz)

lemma S_le {z : Mink d} (hz : z ∈ C.s) : C.F.S (C.U.v z.t) z.x ≤ C.f z := by
  refine (C.good.hS _ _ (C.OP z (C.lt z hz))).trans ?_
  have := mul_le_mul_of_nonneg_right C.hδ1 (C.f_pos hz).le
  rw [one_mul] at this; exact this

lemma M_le {z : Mink d} (hz : z ∈ C.s) : C.M (C.U.v z.t) z.x ≤ C.f z := by
  have h1 := C.good.hM _ _ (C.OP z (C.lt z hz))
  rw [Real.norm_of_nonneg (C.good.M_nonneg _ _ (C.OP z (C.lt z hz)))] at h1
  refine le_of_sq_le_sq (h1.trans ?_) (C.f_pos hz).le
  rw [one_mul, sq]
  exact mul_le_mul_of_nonneg_right (C.S_le hz) (C.f_pos hz).le

lemma G_le {z : Mink d} (hz : z ∈ C.s) : ‖C.F.G (C.U.v z.t) z.x‖ ≤ C.f z := by
  refine le_of_sq_le_sq ((C.good.hG _ _ (C.OP z (C.lt z hz))).trans ?_) (C.f_pos hz).le
  rw [one_mul, sq]
  exact mul_le_mul_of_nonneg_right (C.M_le hz) (C.f_pos hz).le

lemma Gv_le {z : Mink d} (hz : z ∈ C.s) : ‖C.F.Gv (C.U.v z.t) z.x‖ ≤ C.f z := by
  refine le_of_sq_le_sq ((C.good.hGv _ _ (C.OP z (C.lt z hz))).trans ?_) (C.f_pos hz).le
  rw [one_mul, sq]
  exact mul_le_mul (C.M_le hz) (C.S_le hz) (C.good.S_nonneg _ _ (C.OP z (C.lt z hz))) (C.f_pos hz).le

lemma of_K {a : ℝ} {z : Mink d} (hz : z ∈ C.s) (h : a ≤ C.M (C.U.v z.t) z.x) : a ≤ C.J ^ (C.k + 1) :=
  ((h.trans (C.M_le hz)).trans (C.f_le z hz)).trans
    (pow_le_pow_right₀ (by linarith [C.J2]) (by omega))

lemma pow_le {m n : ℕ} (h : m ≤ n) : C.J ^ m ≤ C.J ^ n := pow_le_pow_right₀ (by linarith [C.J2]) h

lemma g_mul_le {a : ℝ} {m : ℕ} (η : ℝ) (h0 : 0 ≤ a) (h : a ≤ C.J ^ m) : C.U.g η * a ≤ C.J ^ (m + 1) := by
  rw [pow_succ']
  exact mul_le_mul ((C.U.g_le η).trans C.g₁J) h h0 C.J0.le

lemma hasDeriv_f {z : Mink d} (hz : z ∈ C.O) :
    HasFDerivAt C.f (dv (C.U.g z.t * C.fv z) (C.G z)) z :=
  dv_comp (C.U.deriv_v z.t) (C.good.df _ _ (C.OP z hz))

lemma pb_f : Pb C.s C.J (C.k + 3) C.f := by
  refine Pb.of_deriv C.conv (fun z hz => C.hasDeriv_f (C.lt z hz)) (fun z hz => ?_) fun z hz => ?_
  · rw [Real.norm_eq_abs, abs_of_pos (C.f_pos hz)]
    exact (C.f_le z hz).trans (C.pow_le (by omega))
  · refine (norm_dv_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (C.g_pos _)]
    have h1 := C.g_mul_le z.t (abs_nonneg _) (C.of_K hz (C.good.hfv _ _ (C.OP z (C.lt z hz))))
    have h2 := (C.G_le hz).trans (C.f_le z hz)
    have h3 : C.J ^ C.k ≤ C.J ^ (C.k + 1 + 1) := C.pow_le (by omega)
    have h4 : 2 * C.J ^ (C.k + 1 + 1) ≤ C.J ^ (C.k + 3) := by
      rw [show C.k + 3 = C.k + 1 + 1 + 1 by ring, pow_succ _ (C.k + 1 + 1)]
      have := pow_pos C.J0 (C.k + 1 + 1); nlinarith [C.J2]
    change C.U.g z.t * |C.F.fv _ _| + ‖C.F.G _ _‖ ≤ _
    linarith

lemma pb_fv : Pb C.s C.J (C.k + 3) C.fv := by
  refine Pb.of_deriv C.conv (fun z hz => dv_comp (C.U.deriv_v z.t) (C.good.dfv _ _ (C.OP z (C.lt z hz))))
    (fun z hz => ?_) fun z hz => ?_
  · exact (C.of_K hz (C.good.hfv _ _ (C.OP z (C.lt z hz)))).trans (C.pow_le (by omega))
  · refine (norm_dv_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (C.g_pos _)]
    have h0 : |C.F.fvv (C.U.v z.t) z.x| ≤ C.J ^ C.k := by
      exact ((C.good.hfvv _ _ (C.OP z (C.lt z hz))).trans (C.S_le hz)).trans (C.f_le z hz)
    have h1 := C.g_mul_le z.t (abs_nonneg _) h0
    have h2 := (C.Gv_le hz).trans (C.f_le z hz)
    have h3 : C.J ^ C.k ≤ C.J ^ (C.k + 1 + 1) := C.pow_le (by omega)
    have h3' : C.J ^ (C.k + 1) ≤ C.J ^ (C.k + 1 + 1) := C.pow_le (by omega)
    have h4 : 2 * C.J ^ (C.k + 1 + 1) ≤ C.J ^ (C.k + 3) := by
      rw [show C.k + 3 = C.k + 1 + 1 + 1 by ring, pow_succ _ (C.k + 1 + 1)]
      have := pow_pos C.J0 (C.k + 1 + 1); nlinarith [C.J2]
    linarith

lemma pb_G : Pb C.s C.J (C.k + 3) C.G := by
  refine Pb.of_deriv C.conv (fun z hz => dV_comp (C.U.deriv_v z.t) (C.good.dG _ _ (C.OP z (C.lt z hz))))
    (fun z hz => ?_) fun z hz => ?_
  · exact ((C.G_le hz).trans (C.f_le z hz)).trans (C.pow_le (by omega))
  · refine (norm_dV_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (C.g_pos _)]
    have h1 := C.g_mul_le z.t (norm_nonneg _)
      ((C.Gv_le hz).trans (C.f_le z hz))
    have h2 := C.of_K hz (C.good.hL _ _ (C.OP z (C.lt z hz)))
    have h3 : C.J ^ (C.k + 1) ≤ C.J ^ (C.k + 1 + 1) := C.pow_le (by omega)
    have h4 : 2 * C.J ^ (C.k + 1 + 1) ≤ C.J ^ (C.k + 3) := by
      rw [show C.k + 3 = C.k + 1 + 1 + 1 by ring, pow_succ _ (C.k + 1 + 1)]
      have := pow_pos C.J0 (C.k + 1 + 1); nlinarith [C.J2]
    linarith

lemma pb_g : Pb C.s C.J 1 fun z => C.U.g z.t := by
  refine ⟨fun z _ => ?_, fun z _ w _ => ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos (C.g_pos _), pow_one]; exact (C.U.g_le _).trans C.g₁J
  · rw [Real.norm_eq_abs, pow_one]
    refine (C.U.g_lip _ _).trans ?_
    exact mul_le_mul C.LJ (norm_fst_le (z - w : ℝ × EuclideanSpace ℝ (Fin d))) (abs_nonneg _) C.J0.le

lemma pb_E : Pb C.s C.J (C.k + 1) C.E := by
  refine Pb.of_deriv (f' := fun z => dv (C.E z * C.U.g z.t) 0) C.conv (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · have h1 : HasDerivAt (fun η => Real.exp (C.U.v η - C.y)) (C.E z * C.U.g z.t) z.t :=
      ((C.U.deriv_v z.t).sub_const _).exp
    exact dv_time z.x h1
  · rw [Real.norm_eq_abs, E, abs_of_pos (Real.exp_pos _)]
    exact (C.E_le z hz).trans (C.pow_le (by omega))
  · refine (norm_dv_le _ _).trans ?_
    rw [norm_zero, add_zero, abs_mul, E, abs_of_pos (Real.exp_pos _), abs_of_pos (C.g_pos _), mul_comm]
    exact C.g_mul_le _ (Real.exp_pos _).le (C.E_le z hz)

lemma pb_finv : Pb C.s C.J (3 * C.k + 3) fun z => (C.f z)⁻¹ :=
  (C.pb_f.inv C.J2 C.f_ge).mono C.J2 (by omega)

lemma pb_W : Pb C.s C.J (4 * C.k + 5) C.W := (C.pb_E.mul C.pb_finv C.J2).mono C.J2 (by omega)

lemma pb_N : Pb C.s C.J (2 * C.k + 7) C.N := (C.pb_f.sub C.pb_fv C.J2).mono C.J2 (by omega)

lemma pb_ginv : Pb C.s C.J 3 fun z => (C.U.g z.t)⁻¹ := by
  refine (C.pb_g.inv (l := 1) C.J2 fun z _ => ?_).mono C.J2 (by omega)
  rw [pow_one]
  exact (inv_le_of_inv_le₀ C.U.g₀_pos C.g₀J).trans (C.U.g_ge _)

/-- The derivative of the ceiling. -/
noncomputable def W' (z : Mink d) : Mink d →L[ℝ] ℝ :=
  (C.W z * (C.f z)⁻¹) • dv (C.U.g z.t * C.N z) (-C.G z)

lemma pb_W' : Pb C.s C.J (10 * C.k + 25) C.W' :=
  ((C.pb_W.mul C.pb_finv C.J2).smul ((C.pb_g.mul C.pb_N C.J2).dv C.pb_G.neg C.J2) C.J2).mono C.J2
    (by omega)

lemma hasDeriv_W {z : Mink d} (hz : z ∈ C.O) : HasFDerivAt C.W (C.W' z) z := by
  have h1 : HasDerivAt (fun η => Real.exp (C.U.v η - C.y)) (C.E z * C.U.g z.t) z.t :=
    ((C.U.deriv_v z.t).sub_const _).exp
  have h2 : HasFDerivAt C.E (dv (C.E z * C.U.g z.t) 0) z := by
    exact dv_time z.x h1
  have h3 := Jet.dv_mul (q := z) h2 (dv_inv (C.hasDeriv_f hz) (C.f_pos' hz).ne')
  refine HasFDerivAt.congr_fderiv h3 ?_
  have h0 := (C.f_pos' hz).ne'
  have eN : C.N z = C.f z - C.fv z := rfl
  change _ = (C.W z * (C.f z)⁻¹) • dv (C.U.g z.t * C.N z) (-C.G z)
  rw [eN, W]
  refine ContinuousLinearMap.ext fun (w : ℝ × EuclideanSpace ℝ (Fin d)) => ?_
  simp [real_inner_smul_left]; field_simp; ring

lemma bounds' {z : Mink d} (hz : z ∈ C.O) :
    C.f z ^ 2 / 2 ≤ C.Q z ∧ C.Q z ≤ 2 * C.f z ^ 2 ∧ C.f z / 2 ≤ C.N z ∧ C.N z ≤ 2 * C.f z :=
  (Jet.Fine.div_le (g := C.U.g z.t) (ℓ' := 0) C.good C.hq C.hδ z.x (C.OP z hz) (C.f_pos' hz)
    (C.g_pos _) (mul_inv_cancel₀ (C.g_pos _).ne') (C.hℓ z hz) (C.hlq _) (by
      rw [abs_zero]
      exact (mul_nonneg C.Lg0 (sq_nonneg _)).trans C.hlip)).1

lemma Q_pos {z : Mink d} (hz : z ∈ C.O) : 0 < C.Q z := by
  have := (C.bounds' hz).1; have := C.f_pos' hz; nlinarith [pow_pos this 2]

/-- The slope. -/
noncomputable def σ (z : Mink d) : ℝ := C.W z * C.U.g z.t * √(C.Q z) * (C.f z)⁻¹
/-- The direction. -/
noncomputable def p (z : Mink d) : EuclideanSpace ℝ (Fin d) := (C.U.g z.t * √(C.Q z))⁻¹ • C.G z
/-- The density. -/
noncomputable def ϱ (z : Mink d) : ℝ := C.U.g z.t * Real.exp (C.U.v z.t)

/-- The field, divided by `exp y`. -/
noncomputable def Y (z : Mink d) : Mink d :=
  (C.N z * C.F.Θ (C.U.g z.t)⁻¹ (C.U.v z.t) z.x,
    ((C.U.g z.t)⁻¹ * C.F.Θ (C.U.g z.t)⁻¹ (C.U.v z.t) z.x) • C.G z)

lemma W_pos {z : Mink d} (hz : z ∈ C.O) : 0 < C.W z :=
  mul_pos (Real.exp_pos _) (inv_pos.2 (C.f_pos' hz))

lemma lf_p {z : Mink d} (hz : z ∈ C.O) : lf (C.p z) = C.N z / √(C.Q z) := by
  have hQ := C.Q_pos hz
  have hs := Real.sqrt_pos.2 hQ
  have hN : 0 < C.N z := by have := (C.bounds' hz).2.2.1; have := C.f_pos' hz; linarith
  have hg := C.g_pos z.t
  have h1 : lf (C.p z) ^ 2 = (C.N z / √(C.Q z)) ^ 2 := by
    rw [lf_sq, p, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, inv_pow, mul_pow,
      Real.sq_sqrt hQ.le]
    have eQ : C.Q z = C.N z ^ 2 - (C.U.g z.t)⁻¹ ^ 2 * ‖C.G z‖ ^ 2 := rfl
    have eN : C.N z ^ 2 = C.Q z + (C.U.g z.t)⁻¹ ^ 2 * ‖C.G z‖ ^ 2 := by rw [eQ]; ring
    rw [eN]; field_simp
  exact (pow_left_inj₀ (zero_le_one.trans (one_le_lf _)) (by positivity) two_ne_zero).1 h1

lemma W'_apply (z w : Mink d) :
    C.W' z w = C.W z * (C.f z)⁻¹ * (C.U.g z.t * C.N z * w.t - ⟪C.G z, w.x⟫) := by
  change (C.W z * (C.f z)⁻¹) * dv (C.U.g z.t * C.N z) (-C.G z) (w : ℝ × EuclideanSpace ℝ (Fin d)) = _
  have h := dv_apply (C.U.g z.t * C.N z) (-C.G z) (w : ℝ × EuclideanSpace ℝ (Fin d))
  rw [inner_neg_left] at h
  exact congrArg _ h

lemma grad {z : Mink d} (hz : z ∈ C.O) (w : Mink d) :
    C.W' z w = C.σ z * (boost (-(C.p z)) w).t := by
  have hs := Real.sqrt_pos.2 (C.Q_pos hz)
  have hg := C.g_pos z.t
  have hf := C.f_pos' hz
  rw [W'_apply, boost_apply]
  change _ = C.σ z * (lf (-C.p z) * w.t + ⟪-C.p z, w.x⟫)
  rw [lf_neg, C.lf_p hz, inner_neg_left]
  conv_rhs => rw [p, real_inner_smul_left, σ]
  field_simp
  ring

/-- The gradient is timelike. -/
lemma W'_nonneg {z : Mink d} (hz : z ∈ C.O) {w : Mink d} (hw : ‖w.x‖ ≤ w.t) : 0 ≤ C.W' z w := by
  have hf := C.f_pos' hz
  have hg := C.g_pos z.t
  have hN : 0 < C.N z := by have := (C.bounds' hz).2.2.1; linarith
  have h1 : ‖C.G z‖ ≤ C.U.g z.t * C.N z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have eQ : C.Q z = C.N z ^ 2 - (C.U.g z.t)⁻¹ ^ 2 * ‖C.G z‖ ^ 2 := rfl
    have h2 := C.Q_pos hz
    rw [eQ] at h2
    have h3 : (C.U.g z.t)⁻¹ ^ 2 * ‖C.G z‖ ^ 2 ≤ C.N z ^ 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (C.U.g z.t))
    have e : C.U.g z.t ^ 2 * ((C.U.g z.t)⁻¹ ^ 2 * ‖C.G z‖ ^ 2) = ‖C.G z‖ ^ 2 := by field_simp
    rw [e] at h4; rw [mul_pow]; exact h4
  rw [W'_apply]
  refine mul_nonneg (mul_nonneg (C.W_pos hz).le (inv_pos.2 hf).le) ?_
  have h2 := real_inner_le_norm (C.G z) w.x
  have h3 := mul_le_mul h1 hw (norm_nonneg _) (by positivity)
  linarith

lemma field_eq {z : Mink d} (hz : z ∈ C.O) :
    (C.ϱ z / C.σ z) • boost (C.p z) (time 1) = Real.exp C.y • C.Y z := by
  have hQ := C.Q_pos hz
  have hs := Real.sqrt_pos.2 hQ
  have hg := C.g_pos z.t
  have hf := C.f_pos' hz
  have hE : Real.exp (C.U.v z.t) = Real.exp C.y * C.E z := by
    rw [E, ← Real.exp_add]; congr 1; ring
  have hE0 : 0 < C.E z := Real.exp_pos _
  have e1 : C.ϱ z / C.σ z = Real.exp C.y * C.f z ^ 2 / √(C.Q z) := by
    rw [ϱ, σ, W, hE]; field_simp
  have eΘ : C.F.Θ (C.U.g z.t)⁻¹ (C.U.v z.t) z.x = C.f z ^ 2 * (C.Q z)⁻¹ := rfl
  have hsq := Real.sq_sqrt hQ.le
  have eb : boost (C.p z) (time 1) = (lf (C.p z), C.p z) := by
    refine Mink.ext ?_ ?_
    · change lf (C.p z) * 1 + ⟪C.p z, (0 : EuclideanSpace ℝ (Fin d))⟫ = _
      rw [inner_zero_right]; change _ = lf (C.p z); ring
    · change (0 : EuclideanSpace ℝ (Fin d)) + (1 + ⟪C.p z, (0 : EuclideanSpace ℝ (Fin d))⟫ / (lf (C.p z) + 1)) • C.p z = C.p z
      rw [inner_zero_right]; simp
  rw [eb, e1]
  refine Mink.ext ?_ ?_
  · change Real.exp C.y * C.f z ^ 2 / √(C.Q z) * lf (C.p z) = Real.exp C.y * (C.N z * C.F.Θ _ _ _)
    rw [C.lf_p hz, eΘ]
    conv_rhs => rw [← hsq]
    field_simp
  · change (Real.exp C.y * C.f z ^ 2 / √(C.Q z)) • C.p z = Real.exp C.y • (((C.U.g z.t)⁻¹ * C.F.Θ _ _ _) • C.G z)
    rw [eΘ, p, smul_smul, smul_smul]
    congr 1
    conv_rhs => rw [← hsq]
    field_simp

lemma pb_Q : Pb C.s C.J (4 * C.k + 15 + (6 + (2 * C.k + 12))) C.Q := by
  have hG : Pb C.s C.J (2 * C.k + 7) fun z => ‖C.G z‖ ^ 2 := by
    have h : Pb C.s C.J (C.k + 3) fun z => ‖C.G z‖ := ⟨fun z hz => by
      rw [norm_norm]; exact C.pb_G.1 z hz, fun z hz w hw => by
      rw [Real.norm_eq_abs]; exact (abs_norm_sub_norm_le _ _).trans (C.pb_G.2 z hz w hw)⟩
    have := (h.mul h C.J2).mono C.J2 (show _ ≤ 2 * C.k + 7 by omega)
    simp_rw [← sq] at this; exact this
  have h1 := C.pb_N.mul C.pb_N C.J2
  have h2 := (C.pb_ginv.mul C.pb_ginv C.J2).mul hG C.J2
  have h3 := (h1.sub h2 C.J2).mono C.J2 (show _ ≤ 4 * C.k + 15 + (6 + (2 * C.k + 12)) by omega)
  have e : C.Q = fun z => C.N z * C.N z - (C.U.g z.t)⁻¹ * (C.U.g z.t)⁻¹ * ‖C.G z‖ ^ 2 := by
    funext z; simp only [Q, Jet.Q, N, G]; ring
  rw [e]; exact h3

/-- The field is Lipschitz. -/
lemma exists_pb_Y : ∃ m, Pb C.s C.J m C.Y := by
  have hQ : ∀ z ∈ C.s, (C.J ^ (2 * C.k + 1))⁻¹ ≤ C.Q z := fun z hz => by
    have h1 := (C.bounds' (C.lt z hz)).1
    have h2 := C.f_ge z hz
    have h3 : ((C.J ^ C.k)⁻¹) ^ 2 ≤ C.f z ^ 2 := by
      have := C.J0; exact pow_le_pow_left₀ (by positivity) h2 2
    have h4 : (C.J ^ (2 * C.k + 1))⁻¹ = ((C.J ^ C.k)⁻¹) ^ 2 * C.J⁻¹ := by
      rw [pow_succ, mul_inv, inv_pow]; congr 2; ring
    have h5 : C.J⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos C.J2
    rw [h4]
    have h6 : 0 ≤ ((C.J ^ C.k)⁻¹) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left h5 h6
    linarith
  have hΘ := (C.pb_f.mul C.pb_f C.J2).mul (C.pb_Q.inv C.J2 hQ) C.J2
  have h1 := C.pb_N.mul hΘ C.J2
  have h2 := (C.pb_ginv.mul hΘ C.J2).smul C.pb_G C.J2
  obtain ⟨a, ha⟩ : ∃ a, Pb C.s C.J a fun z => C.N z * C.F.Θ (C.U.g z.t)⁻¹ (C.U.v z.t) z.x := by
    have e : (fun z : Mink d => C.N z * C.F.Θ (C.U.g z.t)⁻¹ (C.U.v z.t) z.x) =
      fun z => C.N z * (C.f z * C.f z * (C.Q z)⁻¹) := by
      funext z; rw [Jet.Θ, sq]; rfl
    rw [e]; exact ⟨_, h1⟩
  obtain ⟨b, hb⟩ : ∃ b, Pb C.s C.J b fun z =>
      ((C.U.g z.t)⁻¹ * C.F.Θ (C.U.g z.t)⁻¹ (C.U.v z.t) z.x) • C.G z := by
    have e : (fun z : Mink d => ((C.U.g z.t)⁻¹ * C.F.Θ (C.U.g z.t)⁻¹ (C.U.v z.t) z.x) • C.G z) =
      fun z => ((C.U.g z.t)⁻¹ * (C.f z * C.f z * (C.Q z)⁻¹)) • C.G z := by
      funext z; rw [Jet.Θ, sq]; rfl
    rw [e]; exact ⟨_, h2⟩
  have ha' := ha.mono C.J2 (Nat.le_add_right a b)
  have hb' := hb.mono C.J2 (Nat.le_add_left b a)
  exact ⟨a + b, fun z hz => max_le (ha'.1 z hz) (hb'.1 z hz), fun z hz w hw =>
    max_le (ha'.2 z hz w hw) (hb'.2 z hz w hw)⟩

/-- The divergence, almost everywhere. -/
lemma ae_div : ∀ᵐ z : Mink d, z ∈ C.O → ∃ (α : ℝ) (G₀ a₁ : EuclideanSpace ℝ (Fin d))
      (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (C.Y z).t) (dv α G₀) z ∧
      HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (C.Y z).x) (dV a₁ L₁) z ∧
      α + tr L₁ ≤ -(C.U.g z.t * C.F.S (C.U.v z.t) z.x / 8) := by
  have hL : 0 ≤ C.U.Lg := by
    have := (abs_nonneg _).trans (C.U.g_lip 1 0); simpa using this
  have hg : LipschitzWith (Real.toNNReal C.U.Lg) C.U.g := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact C.U.g_lip a b
  have h1 : ∀ᵐ η : ℝ, DifferentiableAt ℝ C.U.g η := hg.ae_differentiableAt_of_real
  have h2 : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ C.U.g z.1 :=
    MeasureTheory.Measure.quasiMeasurePreserving_fst.ae h1
  have h3 : ∀ᵐ z : Mink d, DifferentiableAt ℝ C.U.g z.t := h2
  filter_upwards [h3] with z hz hv
  have hgp := C.g_pos z.t
  have hd := hz.hasDerivAt
  have hℓ : HasDerivAt (fun η => (C.U.g η)⁻¹) (-deriv C.U.g z.t / C.U.g z.t ^ 2) z.t := hd.fun_inv hgp.ne'
  have hd' : |deriv C.U.g z.t| ≤ C.U.Lg := by
    have := norm_deriv_le_of_lipschitz (x₀ := z.t) hg
    rwa [Real.coe_toNNReal _ hL, Real.norm_eq_abs] at this
  have hℓ' : |(-deriv C.U.g z.t / C.U.g z.t ^ 2)| ≤ C.ω := by
    refine le_trans ?_ C.hlip
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hgp 2), div_eq_mul_inv, ← inv_pow]
    have h4 : (C.U.g z.t)⁻¹ ≤ C.U.g₀⁻¹ := inv_anti₀ C.U.g₀_pos (C.U.g_ge _)
    exact mul_le_mul hd' (pow_le_pow_left₀ (inv_pos.2 hgp).le h4 2) (by positivity) hL
  have hP := C.OP z hv
  obtain ⟨G₀, a₁, L₁, k1, k2, k3⟩ := Jet.field_deriv' (F := C.F) (v := C.U.v) (ℓ := fun η => (C.U.g η)⁻¹)
    z.x (C.good.df _ _ hP) (C.good.dfv _ _ hP) (C.good.dG _ _ hP) (C.U.deriv_v z.t) hℓ (C.Q_pos hv).ne'
  refine ⟨_, G₀, a₁, L₁, k1, k2, ?_⟩
  rw [k3]
  exact (Jet.Fine.div_le C.good C.hq C.hδ z.x hP (C.f_pos' hv) hgp (mul_inv_cancel₀ hgp.ne')
    (C.hℓ z hv) (C.hlq _) hℓ').2

/-- The region where the ceiling is used. -/
structure Reg (C : JCfg d) where
  H : Set (Mink d)
  (vb ρ γ R : ℝ)
  openH : IsOpen H
  upperH : IsUpperSet H
  HO : ∀ z ∈ H, C.U.v z.t < C.v₁ → z ∈ C.O
  hs : ∀ z ∈ H, C.U.v z.t ≤ vb → z ∈ C.s
  γ_pos : 0 < γ
  ρ_pos : 0 < ρ
  vb_lt : vb < C.v₁
  margin : ∀ z ∈ H, C.U.v z.t ≤ vb → γ / 2 < C.W z → ∀ w : Mink d, ‖w - z‖ ≤ ρ → w ∈ H ∩ C.s
  R_nonneg : 0 ≤ R
  bdd : ∀ z ∈ C.s, ‖z‖ ≤ R
  R_le : R + 1 ≤ C.J ^ C.k
  sect : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤ ENNReal.ofReal (C.J ^ C.k)
  vol : volume C.s ≤ ENNReal.ofReal (C.J ^ C.k)

variable {C : JCfg d} (T : C.Reg)

namespace Reg

open Classical in
/-- The ceiling, extended to all the events, and lowered by `γ / 2`. -/
noncomputable def V (z : Mink d) : ℝ :=
  (if z ∈ T.H then (if z ∈ C.O then C.W z else Real.exp (C.v₁ - C.y) / C.m₀) else 0) - T.γ / 2

lemma V_eq {z : Mink d} (hz : z ∈ T.H) (hv : z ∈ C.O) : T.V z = C.W z - T.γ / 2 := by
  rw [V, ite_eq_left hz, ite_eq_left hv]

lemma W_le {z : Mink d} (hv : z ∈ C.O) : C.W z ≤ Real.exp (C.v₁ - C.y) / C.m₀ := by
  rw [W, div_eq_mul_inv]
  refine mul_le_mul (Real.exp_le_exp.2 (by linarith [C.O_lt z hv])) (inv_anti₀ C.m₀_pos (C.f_low _ hv))
    (inv_pos.2 (C.f_pos' hv)).le (Real.exp_pos _).le

lemma isOpen_dom : IsOpen {z : Mink d | z ∈ C.O} :=
  C.openO

lemma W_mono {z w : Mink d} (hzw : z ≤ w) (hz : z ∈ C.O) (hw : w ∈ C.O) : C.W z ≤ C.W w := by
  have hzw' : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
  have ht : 0 ≤ w.t - z.t := (norm_nonneg _).trans hzw'
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → Mink d, γ = fun r => z + r • (w - z) := ⟨_, rfl⟩
  have hv : ∀ r ∈ Icc (0 : ℝ) 1, (γ r) ∈ C.O := fun r hr => by
    have h := C.convO hz hw (sub_nonneg.2 hr.2) hr.1 (by ring)
    rw [hγ]; convert h using 1; module
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => C.W (γ r)) (C.W' (γ r) (w - z)) r := fun r hr => by
    have h1 : HasDerivAt γ (w - z) r := by
      rw [hγ]; simpa using ((hasDerivAt_id r).smul_const (w - z)).const_add z
    exact (C.hasDeriv_W (hv r hr)).comp_hasDerivAt r h1
  have hm : MonotoneOn (fun r => C.W (γ r)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [(hd r (interior_subset hr)).deriv]
    exact C.W'_nonneg (hv r (interior_subset hr)) hzw'
  have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have e0 : γ 0 = z := by rw [hγ]; simp
  have e1 : γ 1 = w := by rw [hγ]; simp
  simpa only [e0, e1] using this

lemma V_mono : Monotone T.V := by
  intro z w hzw
  have hzw' : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
  have ht : z.t ≤ w.t := by linarith [norm_nonneg (w.x - z.x)]
  have hB : 0 < Real.exp (C.v₁ - C.y) / C.m₀ := div_pos (Real.exp_pos _) C.m₀_pos
  rw [V, V]
  refine sub_le_sub_right ?_ _
  by_cases hz : z ∈ T.H
  · have hw := T.upperH hzw hz
    rw [ite_eq_left hz, ite_eq_left hw]
    by_cases hv : w ∈ C.O
    · have hv' := T.HO z hz ((C.U.v_strictMono.monotone ht).trans_lt (C.O_lt w hv))
      rw [ite_eq_left hv, ite_eq_left hv']; exact W_mono hzw hv' hv
    · rw [ite_eq_right hv]; split_ifs with h
      · exact W_le h
      · exact le_rfl
  · rw [ite_eq_right hz]; split_ifs with h h'
    · exact (C.W_pos h').le
    · exact hB.le
    · exact le_rfl

lemma measurable_ind {f : Mink d → ℝ} (hf : ContinuousOn f {z : Mink d | z ∈ C.O}) :
    Measurable ({z : Mink d | z ∈ C.O}.indicator f) := by
  classical
  have h := hf.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const isOpen_dom.measurableSet
  exact (piecewise_eq_indicator (s := {z : Mink d | z ∈ C.O}) (f := f)) ▸ h

lemma continuousOn_W : ContinuousOn C.W {z : Mink d | z ∈ C.O} :=
  fun _ hz => (C.hasDeriv_W hz).continuousAt.continuousWithinAt

lemma V_meas : Measurable T.V := by
  classical
  have h1 := measurable_ind (C := C) continuousOn_W
  have hO := (isOpen_dom (C := C)).measurableSet
  have h2 : Measurable fun z : Mink d => if z ∈ C.O then C.W z else Real.exp (C.v₁ - C.y) / C.m₀ := by
    have e : (fun z : Mink d => if z ∈ C.O then C.W z else Real.exp (C.v₁ - C.y) / C.m₀) =
        fun z => {z : Mink d | z ∈ C.O}.indicator C.W z +
          {z : Mink d | z ∈ C.O}ᶜ.indicator (fun _ => Real.exp (C.v₁ - C.y) / C.m₀) z := by
      funext z
      by_cases h : z ∈ C.O
      · simp [h]
      · simp [h]
    rw [e]; exact h1.add (measurable_const.indicator hO.compl)
  have e : T.V = fun z => T.H.indicator (fun z : Mink d => if z ∈ C.O then C.W z else
      Real.exp (C.v₁ - C.y) / C.m₀) z - T.γ / 2 := by
    funext z; rw [V, indicator_apply]
  rw [e]; exact (h2.indicator T.openH.measurableSet).sub_const _

end Reg

namespace Reg

variable {C : JCfg d} (T : C.Reg)

/-- The large number of `ceil_step`. -/
noncomputable def Λ (_ : C.Reg) : ℝ := C.J ^ (12 * C.k + 40)

/-- Where the ceiling matters. -/
def A : Set (Mink d) := {z | z ∈ T.H ∧ C.U.v z.t ≤ T.vb ∧ T.γ / 2 < C.W z}
/-- Above the ceiling. -/
def 𝒯 : Set (Mink d) := {z | 1 - T.γ / 2 < T.V z} ∪ {z | T.vb < C.U.v z.t}
/-- Below the ceiling. -/
def D : Set (Mink d) := {z | z ∈ T.H ∧ C.U.v z.t ≤ T.vb ∧ C.W z ≤ 1}
/-- The neighbourhood. -/
noncomputable def Nb : Set (Mink d) := Metric.cthickening (1 / T.Λ) T.A

lemma pow_le_Λ {m : ℕ} (h : m ≤ 12 * C.k + 40) : C.J ^ m ≤ T.Λ := C.pow_le h
lemma Λ_pos : 0 < T.Λ := pow_pos C.J0 _
lemma one_le_Λ : 1 ≤ T.Λ := one_le_pow₀ (by linarith [C.J2])

lemma contV : Continuous fun z : Mink d => C.U.v z.t := C.U.v_continuous.comp continuous_fst

lemma measV : Measurable fun z : Mink d => C.U.v z.t := contV.measurable

lemma V_eq_of {z : Mink d} (hz : z ∈ T.H) (hv : C.U.v z.t ≤ T.vb) : T.V z = C.W z - T.γ / 2 :=
  T.V_eq hz (T.HO z hz (hv.trans_lt T.vb_lt))

lemma A_eq : T.A = T.H ∩ {z | C.U.v z.t ≤ T.vb} ∩ {z | 0 < T.V z} := by
  ext z; constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩; change 0 < T.V z; rw [T.V_eq_of h1 h2]; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩; change 0 < T.V z at h3; rw [T.V_eq_of h1 h2] at h3; linarith

lemma D_eq : T.D = T.H ∩ {z | C.U.v z.t ≤ T.vb} ∩ {z | T.V z ≤ 1 - T.γ / 2} := by
  ext z; constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩; change T.V z ≤ _; rw [T.V_eq_of h1 h2]; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩; change T.V z ≤ _ at h3; rw [T.V_eq_of h1 h2] at h3; linarith

lemma meas_vb : MeasurableSet {z : Mink d | C.U.v z.t ≤ T.vb} := measurableSet_le measV measurable_const

lemma measA : MeasurableSet T.A := by
  rw [A_eq]; exact (T.openH.measurableSet.inter T.meas_vb).inter (measurableSet_lt measurable_const T.V_meas)

lemma measD : MeasurableSet T.D := by
  rw [D_eq]; exact (T.openH.measurableSet.inter T.meas_vb).inter (measurableSet_le T.V_meas measurable_const)

lemma A_sub_s : T.A ⊆ C.s := fun z hz => T.hs z hz.1 hz.2.1
lemma D_sub_s : T.D ⊆ C.s := fun z hz => T.hs z hz.1 hz.2.1

section Near

variable (hρ : 4 / T.Λ ≤ T.ρ)
include hρ

lemma near {c : Mink d} (hc : c ∈ T.Nb) {z : Mink d} (hz : ‖z‖ ≤ 2 / T.Λ) : c + z ∈ T.H ∩ C.s := by
  have h1 : (1 : ℝ) / T.Λ < 2 / T.Λ := div_lt_div_of_pos_right one_lt_two T.Λ_pos
  obtain ⟨a, ha, h2⟩ := Metric.mem_thickening_iff.1
    (Metric.cthickening_subset_thickening' (by have := T.Λ_pos; positivity) h1 _ hc)
  refine T.margin a ha.1 ha.2.1 ha.2.2 _ (le_trans ?_ hρ)
  rw [dist_eq_norm] at h2
  have e : c + z - a = (c - a) + z := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have : 4 / T.Λ = 2 / T.Λ + 2 / T.Λ := by ring
  linarith

lemma near' {c : Mink d} (hc : c ∈ T.Nb) : c ∈ T.H ∩ C.s := by
  have := T.near hρ hc (z := 0) (by rw [norm_zero]; have := T.Λ_pos; positivity)
  rwa [add_zero] at this

lemma nhds_s {c : Mink d} (hc : c ∈ T.Nb) : C.s ∈ 𝓝 c := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds c (ε := 2 / T.Λ) (by have := T.Λ_pos; positivity)) ?_
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have := (T.near hρ hc hz.le).2
  rwa [add_sub_cancel] at this

end Near

lemma E_eq (z : Mink d) : Real.exp (C.U.v z.t) = Real.exp C.y * C.E z := by
  rw [E, ← Real.exp_add]; congr 1; ring

lemma continuous_ϱ : Continuous C.ϱ := by
  have hL : 0 ≤ C.U.Lg := by
    have := (abs_nonneg _).trans (C.U.g_lip 1 0); simpa using this
  have hg : LipschitzWith (Real.toNNReal C.U.Lg) C.U.g := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact C.U.g_lip a b
  exact (hg.continuous.comp continuous_fst).mul
    (Real.continuous_exp.comp (C.U.v_continuous.comp continuous_fst))

lemma ϱ_eq (z : Mink d) : C.ϱ z = Real.exp C.y * (C.U.g z.t * C.E z) := by
  rw [ϱ, E_eq]; ring

lemma gE_le {z : Mink d} (hz : z ∈ C.s) : C.U.g z.t * C.E z ≤ C.J ^ (C.k + 1) :=
  C.g_mul_le _ (Real.exp_pos _).le (C.E_le z hz)

lemma dens (S : Set (Mink d)) (hS : MeasurableSet S) (hs : S ⊆ C.s) :
    C.U.μ S = ∫⁻ z in S, ENNReal.ofReal (C.ϱ z) := C.U.dens S hS fun z hz => C.after z (hs hz)

lemma μD_le : C.U.μ T.D ≤ ENNReal.ofReal (T.Λ * Real.exp C.y) := by
  rw [dens _ T.measD T.D_sub_s]
  have hJ := C.J0
  calc ∫⁻ z in T.D, ENNReal.ofReal (C.ϱ z) ≤ ∫⁻ _ in T.D, ENNReal.ofReal (Real.exp C.y * C.J ^ (C.k + 1)) := by
        refine setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal ?_
        rw [ϱ_eq]; exact mul_le_mul_of_nonneg_left (gE_le (T.D_sub_s hz)) (Real.exp_pos _).le
    _ = ENNReal.ofReal (Real.exp C.y * C.J ^ (C.k + 1)) * volume T.D := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Real.exp C.y * C.J ^ (C.k + 1)) * ENNReal.ofReal (C.J ^ C.k) := by
        gcongr; exact (measure_mono T.D_sub_s).trans T.vol
    _ = ENNReal.ofReal (C.J ^ (C.k + 1 + C.k) * Real.exp C.y) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [pow_add]; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (T.pow_le_Λ (by omega)) (Real.exp_pos _).le)

lemma continuousOn_W' : ContinuousOn (fun z => C.σ z) {z : Mink d | z ∈ C.O} ∧
    ContinuousOn (fun z => C.p z) {z : Mink d | z ∈ C.O} := by
  have cg : Continuous fun z : Mink d => C.U.g z.t := by
    have hL : 0 ≤ C.U.Lg := by
      have := (abs_nonneg _).trans (C.U.g_lip 1 0); simpa using this
    have hg : LipschitzWith (Real.toNNReal C.U.Lg) C.U.g := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact C.U.g_lip a b
    exact hg.continuous.comp continuous_fst
  have cf : ContinuousOn C.f {z : Mink d | z ∈ C.O} := fun z hz =>
    (dv_comp (C.U.deriv_v z.t) (C.good.df _ _ (C.OP z hz))).continuousAt.continuousWithinAt
  have cfv : ContinuousOn C.fv {z : Mink d | z ∈ C.O} := fun z hz =>
    (dv_comp (C.U.deriv_v z.t) (C.good.dfv _ _ (C.OP z hz))).continuousAt.continuousWithinAt
  have cG : ContinuousOn C.G {z : Mink d | z ∈ C.O} := fun z hz =>
    (dV_comp (C.U.deriv_v z.t) (C.good.dG _ _ (C.OP z hz))).continuousAt.continuousWithinAt
  have cN : ContinuousOn C.N {z : Mink d | z ∈ C.O} := cf.sub cfv
  have cQ : ContinuousOn C.Q {z : Mink d | z ∈ C.O} :=
    (cN.pow 2).sub (((cg.inv₀ fun z => (C.g_pos _).ne').pow 2).continuousOn.mul (cG.norm.pow 2))
  have cs := cQ.sqrt
  exact ⟨((continuousOn_W.mul cg.continuousOn).mul cs).mul (cf.inv₀ fun z hz => (C.f_pos' hz).ne'),
    ((cg.continuousOn.mul cs).inv₀ fun z hz =>
      (mul_pos (C.g_pos _) (Real.sqrt_pos.2 (C.Q_pos hz))).ne').smul cG⟩

lemma measurable_ind' {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {f : Mink d → E}
    (hf : ContinuousOn f {z : Mink d | z ∈ C.O}) :
    Measurable ({z : Mink d | z ∈ C.O}.indicator f) := by
  classical
  have h := hf.measurable_piecewise (g := fun _ => (0 : E)) continuousOn_const isOpen_dom.measurableSet
  exact (piecewise_eq_indicator (s := {z : Mink d | z ∈ C.O}) (f := f)) ▸ h

/-- The bounds on the slope. -/
lemma σ_bd {z : Mink d} (hz : z ∈ C.s) : (C.J ^ (2 * C.k + 2))⁻¹ ≤ C.σ z ∧ C.σ z ≤ C.J ^ (2 * C.k + 2) ∧
    lf (C.p z) ≤ C.J ^ 2 := by
  have hv := C.lt z hz
  obtain ⟨h1, h2, h3, h4⟩ := C.bounds' hv
  have hf := C.f_pos hz
  have hQ := C.Q_pos hv
  have hg := C.g_pos z.t
  have hJ := C.J0
  have hJ2 := C.J2
  have s1 : C.f z / 2 ≤ √(C.Q z) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hf 2])
  have s2 : √(C.Q z) ≤ 2 * C.f z := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [pow_pos hf 2]⟩
  have hW := C.W_pos hv
  have e : C.σ z = C.W z * C.U.g z.t * (√(C.Q z) * (C.f z)⁻¹) := by rw [σ]; ring
  have r1 : 1 / 2 ≤ √(C.Q z) * (C.f z)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hf]; linarith
  have r2 : √(C.Q z) * (C.f z)⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hf]; exact s2
  have p1 : 0 < C.J ^ C.k := by positivity
  have fi1 : (C.J ^ C.k)⁻¹ ≤ (C.f z)⁻¹ := inv_anti₀ hf (C.f_le z hz)
  have fi2 : (C.f z)⁻¹ ≤ C.J ^ C.k := inv_le_of_inv_le₀ p1 (C.f_ge z hz)
  have W1 : (C.J ^ C.k)⁻¹ * (C.J ^ C.k)⁻¹ ≤ C.W z := mul_le_mul (C.E_ge z hz) fi1 (by positivity) (Real.exp_pos _).le
  have W2 : C.W z ≤ C.J ^ C.k * C.J ^ C.k := mul_le_mul (C.E_le z hz) fi2 (inv_pos.2 hf).le p1.le
  have g1 : C.J⁻¹ ≤ C.U.g z.t := (inv_le_of_inv_le₀ C.U.g₀_pos C.g₀J).trans (C.U.g_ge _)
  have g2 : C.U.g z.t ≤ C.J := (C.U.g_le _).trans C.g₁J
  have eJ : C.J ^ (2 * C.k + 2) = C.J ^ C.k * C.J ^ C.k * C.J * C.J := by ring
  have hJ' : C.J⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hJ2
  refine ⟨?_, ?_, ?_⟩
  · rw [e, eJ, mul_inv, mul_inv, mul_inv]
    exact mul_le_mul (mul_le_mul W1 g1 (by positivity) hW.le) (hJ'.trans r1) (by positivity) (by positivity)
  · rw [e, eJ]
    exact mul_le_mul (mul_le_mul W2 g2 hg.le (by positivity)) (r2.trans hJ2) (by positivity) (by positivity)
  · rw [C.lf_p hv, div_le_iff₀ (Real.sqrt_pos.2 hQ)]
    have : C.J ^ 2 * (C.f z / 2) ≤ C.J ^ 2 * √(C.Q z) := by gcongr
    have : 4 ≤ C.J ^ 2 := by nlinarith
    nlinarith

/-- The weak divergence of the field. -/
lemma div (hρ : 4 / T.Λ ≤ T.ρ) (f : Mink d → ℝ) (f' : Mink d → Mink d →L[ℝ] ℝ) (a b : ℝ)
    (hf : Tame f f' a b) (hN : ∀ z, f z ≠ 0 → z ∈ T.Nb) :
    1 / T.Λ * ∫ c in T.Nb, C.ϱ c * f c ≤ ∫ c in T.Nb, C.ϱ c / C.σ c * f' c (boost (C.p c) (time 1)) := by
  obtain ⟨m, hm⟩ := C.exists_pb_Y
  have hΛ := T.Λ_pos
  have hNs : T.Nb ⊆ C.s := fun z hz => (T.near' hρ hz).2
  have hNm : MeasurableSet T.Nb := Metric.isClosed_cthickening.measurableSet
  have hNb : Bornology.IsBounded T.Nb := by
    refine (Metric.isBounded_closedBall (x := (0 : Mink d)) (r := T.R)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]; exact T.bdd z (hNs hz)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => (hf.deriv z).continuousAt
  have hqc : Continuous fun z => C.ϱ z / Real.exp C.y / T.Λ := (continuous_ϱ.div_const _).div_const _
  have hq : IntegrableOn (fun z => C.ϱ z / Real.exp C.y / T.Λ * f z) T.Nb :=
    ((hqc.mul hfc).continuousOn.integrableOn_compact hNb.isCompact_closure).mono_set subset_closure
  have key := weak_div hf hN hNm hNb (fun z hz => T.nhds_s hρ hz) (hm.lip C.J2) (fun z hz => hm.1 z (hNs hz)) hq
    (by
      filter_upwards [C.ae_div] with z hz hzN
      have hzs := hNs hzN
      obtain ⟨α, G₀, a₁, L₁, h1, h2, h3⟩ := hz (C.lt z hzs)
      refine ⟨α, G₀, a₁, L₁, h1, h2, h3.trans ?_⟩
      have hg := C.g_pos z.t
      have hJ := C.J0
      have e : C.ϱ z / Real.exp C.y / T.Λ = C.U.g z.t * (C.E z / T.Λ) := by
        rw [ϱ_eq]; have := Real.exp_pos C.y; field_simp
      rw [e]
      have h4 : C.E z / T.Λ ≤ C.F.S (C.U.v z.t) z.x / 8 := by
        rw [div_le_iff₀ hΛ]
        have p1 : 0 < C.J ^ C.k := by positivity
        have h5 : C.J ^ (2 * C.k + 3) ≤ T.Λ := T.pow_le_Λ (by omega)
        have h6 : 8 * (C.J ^ C.k * C.J ^ C.k) ≤ C.J ^ (2 * C.k + 3) := by
          have : (8 : ℝ) ≤ C.J ^ 3 := by have := pow_le_pow_left₀ (by norm_num) C.J2 3; norm_num at this; exact this
          have e : C.J ^ (2 * C.k + 3) = C.J ^ 3 * (C.J ^ C.k * C.J ^ C.k) := by ring
          rw [e]; gcongr
        have h7 := C.E_le z hzs
        have h8 := C.S_ge z hzs
        change C.E z ≤ _ at h7
        calc C.E z ≤ C.J ^ C.k := h7
          _ = (C.J ^ C.k)⁻¹ / 8 * (8 * (C.J ^ C.k * C.J ^ C.k)) := by field_simp
          _ ≤ C.F.S (C.U.v z.t) z.x / 8 * T.Λ :=
            mul_le_mul (by linarith) (h6.trans h5) (by positivity)
              (div_nonneg (C.good.S_nonneg _ _ (C.OP z (C.lt z hzs))) (by norm_num))
      have := mul_le_mul_of_nonneg_left h4 hg.le
      have e2 : C.U.g z.t * C.F.S (C.U.v z.t) z.x / 8 = C.U.g z.t * (C.F.S (C.U.v z.t) z.x / 8) := by ring
      rw [e2]; exact neg_le_neg this)
  have hy := Real.exp_pos C.y
  have k1 : ∫ c in T.Nb, C.ϱ c / C.σ c * f' c (boost (C.p c) (time 1)) =
      Real.exp C.y * ∫ z in T.Nb, f' z (C.Y z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hNm fun z hz => ?_
    have h := C.field_eq (C.lt z (hNs hz))
    calc _ = f' z ((C.ϱ z / C.σ z) • boost (C.p z) (time 1)) := by rw [map_smul, smul_eq_mul]
      _ = _ := by rw [h, map_smul, smul_eq_mul]
  have k2 : 1 / T.Λ * ∫ c in T.Nb, C.ϱ c * f c =
      Real.exp C.y * ∫ z in T.Nb, C.ϱ z / Real.exp C.y / T.Λ * f z := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun hNm fun z _ => ?_
    field_simp
  rw [k1, k2]
  exact mul_le_mul_of_nonneg_left key hy.le

/-- **The ceiling.** -/
noncomputable def ceil (hρ : 4 / T.Λ ≤ T.ρ) : Ceil d T.Λ (Real.exp C.y) where
  U := T.V
  U' := C.W'
  μ := C.U.μ
  A := T.A
  N := T.Nb
  𝒯 := T.𝒯
  D := T.D
  ϱ := C.ϱ
  σ := {z : Mink d | z ∈ C.O}.indicator C.σ
  p := {z : Mink d | z ∈ C.O}.indicator C.p
  rA := T.R
  monoU := T.V_mono
  measU := T.V_meas
  meas𝒯 := (measurableSet_lt measurable_const T.V_meas).union (measurableSet_lt measurable_const measV)
  upper𝒯 := fun z w hzw hz => by
    have ht : z.t ≤ w.t := by
      have h : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
      linarith [norm_nonneg (w.x - z.x)]
    rcases hz with hz | hz
    · exact Or.inl (lt_of_lt_of_le hz (T.V_mono hzw))
    · exact Or.inr (lt_of_lt_of_le hz (C.U.v_strictMono.monotone ht))
  measA := T.measA
  volA := ((measure_mono T.A_sub_s).trans T.vol).trans (ENNReal.ofReal_le_ofReal (T.pow_le_Λ (by omega)))
  rA_nonneg := T.R_nonneg
  rA_le := T.R_le.trans (T.pow_le_Λ (by omega))
  A_bdd := fun z hz => T.bdd z (T.A_sub_s hz)
  sect := ENNReal.toReal_le_of_le_ofReal T.Λ_pos.le
    (T.sect.trans (ENNReal.ofReal_le_ofReal (T.pow_le_Λ (by omega))))
  measN := Metric.isClosed_cthickening.measurableSet
  N_bdd := fun z hz => (T.bdd z (T.near' hρ hz).2).trans (by linarith)
  thick := fun v hv c hc => Metric.mem_cthickening_of_dist_le c v _ _ hv (by
    rw [dist_eq_norm, norm_sub_rev]; exact hc)
  measD := T.measD
  A_sub := fun z hz => ⟨hz.1.1, hz.1.2.1, by
    have h : ¬ (1 - T.γ / 2 < T.V z) := fun h => hz.2 (Or.inl h)
    rw [T.V_eq_of hz.1.1 hz.1.2.1] at h; linarith⟩
  D_disj := Set.disjoint_left.2 fun z hz h => by
    rcases h with h | h
    · change 1 - T.γ / 2 < T.V z at h
      rw [T.V_eq_of hz.1 hz.2.1] at h; linarith [hz.2.2]
    · exact absurd hz.2.1 (not_le.2 h)
  U_le := fun z hz => by
    have h : ¬ (1 - T.γ / 2 < T.V z) := fun h => hz (Or.inl h)
    linarith [T.γ_pos]
  hA := fun z hz h => by
    have h1 : C.U.v z.t ≤ T.vb := not_lt.1 fun h => hz (Or.inr h)
    have h2 : 0 < T.V z := lt_trans (by have := T.Λ_pos; positivity) h
    have h3 : z ∈ T.H := by
      by_contra h3
      rw [V, ite_eq_right h3] at h2; linarith [T.γ_pos]
    refine ⟨h3, h1, ?_⟩
    rw [T.V_eq_of h3 h1] at h2; linarith
  hμ := C.U.ac
  μD := T.μD_le
  ϱ_meas := continuous_ϱ.measurable
  σ_meas := measurable_ind' continuousOn_W'.1
  p_meas := measurable_ind' continuousOn_W'.2
  dens := fun S hS h => dens S hS fun z hz => by
    obtain ⟨c, hc, h1⟩ := h z hz
    have := (T.near hρ hc (z := z - c) (h1.trans (by
      have := T.Λ_pos; exact div_le_div_of_nonneg_right one_le_two this.le))).2
    rwa [add_sub_cancel] at this
  ϱ_ge := fun c hc => by
    have hs := (T.near' hρ hc).2
    have hJ := C.J0
    rw [ϱ_eq, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have g1 : C.J⁻¹ ≤ C.U.g c.t := (inv_le_of_inv_le₀ C.U.g₀_pos C.g₀J).trans (C.U.g_ge _)
    have h1 := mul_le_mul g1 (C.E_ge c hs) (by positivity) (C.g_pos _).le
    refine le_trans ?_ h1
    rw [← mul_inv, ← pow_succ']
    exact inv_anti₀ (by positivity) (T.pow_le_Λ (by omega))
  ϱ_le := fun c hc => by
    rw [ϱ_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right ((gE_le (T.near' hρ hc).2).trans (T.pow_le_Λ (by omega)))
      (Real.exp_pos _).le
  ϱ_lip := fun c hc z hz => by
    have h1 := (T.near' hρ hc).2
    have h2 := (T.near hρ hc (z := z) (hz.trans (by
      have := T.Λ_pos; exact div_le_div_of_nonneg_right one_le_two this.le))).2
    have h3 := (C.pb_g.mul C.pb_E C.J2).2 _ h2 _ h1
    rw [ϱ_eq, ϱ_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [Real.norm_eq_abs, add_sub_cancel_left] at h3
    have h4 : C.J ^ (1 + (C.k + 1) + 1) ≤ T.Λ := T.pow_le_Λ (by omega)
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg z)
    have h6 := mul_le_mul_of_nonneg_left (h3.trans h5) (Real.exp_pos C.y).le
    linarith
  σ_ge := fun c hc => by
    have hs := (T.near' hρ hc).2
    have hJ := C.J0
    rw [indicator_of_mem (show c ∈ {z : Mink d | z ∈ C.O} from C.lt c hs), one_div]
    exact (inv_anti₀ (by positivity) (T.pow_le_Λ (by omega))).trans (σ_bd hs).1
  σ_le := fun c hc => by
    have hs := (T.near' hρ hc).2
    rw [indicator_of_mem (show c ∈ {z : Mink d | z ∈ C.O} from C.lt c hs)]
    exact (σ_bd hs).2.1.trans (T.pow_le_Λ (by omega))
  p_le := fun c hc => by
    have hs := (T.near' hρ hc).2
    rw [indicator_of_mem (show c ∈ {z : Mink d | z ∈ C.O} from C.lt c hs)]
    exact (σ_bd hs).2.2.trans (T.pow_le_Λ (by omega))
  deriv := fun c hc z hz => by
    have h2 := T.near hρ hc (z := z) (hz.trans (by
      have := T.Λ_pos; exact div_le_div_of_nonneg_right one_le_two this.le))
    have hv := C.lt _ h2.2
    refine ((C.hasDeriv_W hv).sub_const (T.γ / 2)).congr_of_eventuallyEq ?_
    filter_upwards [(T.openH.inter isOpen_dom).mem_nhds (show c + z ∈ T.H ∩ _ from ⟨h2.1, hv⟩)] with w hw
    exact T.V_eq hw.1 hw.2
  deriv_lip := fun c hc z hz => by
    have h1 := (T.near' hρ hc).2
    have h2 := (T.near hρ hc (z := z) (hz.trans (by
      have := T.Λ_pos; exact div_le_div_of_nonneg_right one_le_two this.le))).2
    have h3 := C.pb_W'.2 _ h2 _ h1
    rw [add_sub_cancel_left] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (T.pow_le_Λ (by omega)) (norm_nonneg _))
  grad := fun c hc z => by
    have hv := C.lt c (T.near' hρ hc).2
    rw [indicator_of_mem (show c ∈ {z : Mink d | z ∈ C.O} from hv),
      indicator_of_mem (show c ∈ {z : Mink d | z ∈ C.O} from hv)]
    exact C.grad hv z
  div := fun f f' a b hf hN => by
    refine (T.div hρ f f' a b hf hN).trans (le_of_eq ?_)
    refine setIntegral_congr_fun Metric.isClosed_cthickening.measurableSet fun c hc => ?_
    have hv := C.lt c (T.near' hρ hc).2
    simp only [indicator_of_mem (show c ∈ {z : Mink d | z ∈ C.O} from hv)]

end Reg

end JCfg

end UniverseBirth
