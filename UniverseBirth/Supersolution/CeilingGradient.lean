/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.CeilingRegularity

/-!
# Slope and direction of the gradient of the ceiling, and the divergence
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

variable {d : ℕ}

open Mink

namespace Cfg

variable (C : Cfg d)

lemma bounds' {z : Mink d} (hz : C.U.v z.t < C.v₁) :
    C.f z ^ 2 / 2 ≤ C.Q z ∧ C.Q z ≤ 2 * C.f z ^ 2 ∧ C.f z / 2 ≤ C.N z ∧ C.N z ≤ 2 * C.f z :=
  (Jet.div_le (g := C.U.g z.t) (ℓ' := 0) C.good C.small z.x hz (C.f_pos' hz) (C.g_pos _)
    (mul_inv_cancel₀ (C.g_pos _).ne') (C.hℓ _) (by
      rw [abs_zero]; exact zero_le_one.trans C.small.one_le)).1

lemma Q_pos {z : Mink d} (hz : C.U.v z.t < C.v₁) : 0 < C.Q z := by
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

lemma W_pos {z : Mink d} (hz : C.U.v z.t < C.v₁) : 0 < C.W z :=
  mul_pos (Real.exp_pos _) (inv_pos.2 (C.f_pos' hz))

lemma lf_p {z : Mink d} (hz : C.U.v z.t < C.v₁) : lf (C.p z) = C.N z / √(C.Q z) := by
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

lemma grad {z : Mink d} (hz : C.U.v z.t < C.v₁) (w : Mink d) :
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
lemma W'_nonneg {z : Mink d} (hz : C.U.v z.t < C.v₁) {w : Mink d} (hw : ‖w.x‖ ≤ w.t) : 0 ≤ C.W' z w := by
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

lemma field_eq {z : Mink d} (hz : C.U.v z.t < C.v₁) :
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
lemma ae_div : ∀ᵐ z : Mink d, C.U.v z.t < C.v₁ → ∃ (α : ℝ) (G₀ a₁ : EuclideanSpace ℝ (Fin d))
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
  have hℓ' : |(-deriv C.U.g z.t / C.U.g z.t ^ 2)| ≤ C.K₁ := by
    refine le_trans ?_ C.hlip
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hgp 2), div_eq_mul_inv, ← inv_pow]
    have h4 : (C.U.g z.t)⁻¹ ≤ C.U.g₀⁻¹ := inv_anti₀ C.U.g₀_pos (C.U.g_ge _)
    exact mul_le_mul hd' (pow_le_pow_left₀ (inv_pos.2 hgp).le h4 2) (by positivity) hL
  obtain ⟨G₀, a₁, L₁, k1, k2, k3⟩ := Jet.field_deriv C.good (v := C.U.v) (ℓ := fun η => (C.U.g η)⁻¹)
    z.x (C.U.deriv_v z.t) hℓ hv (C.Q_pos hv).ne'
  refine ⟨_, G₀, a₁, L₁, k1, k2, ?_⟩
  rw [k3]
  exact (Jet.div_le C.good C.small z.x hv (C.f_pos' hv) hgp (mul_inv_cancel₀ hgp.ne') (C.hℓ _) hℓ').2

end Cfg

end UniverseBirth
