/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.BarrierOutline
public import UniverseBirth.Threshold.NoBirth.BarrierTerm

/-!
# The clock and the exponent of one term of the sinking barrier: derivatives and numerical bounds

`u = log (1 + e^{τ/t₀})` is the clock of the term divided by `t₀`: it is at least `0`, and close to `τ/t₀` where
`τ` is large. The exponent `ε` is explicit.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Sink

variable {d : ℕ}

/-- The data of one clock: `lam` is the diffusion, `lam'` its derivative, `Lam` a primitive, `V` the level of the
center. -/
structure Ck where
  (lam lam' Lam : ℝ → ℝ)
  (V t₀ E₁ E₂ : ℝ)
  p : ℕ

namespace Ck

variable (D : Ck)

/-- The relative time to the level of the center. -/
noncomputable def τ (v : ℝ) : ℝ := (D.Lam D.V - D.Lam v) / D.t₀
noncomputable def u (v : ℝ) : ℝ := Real.log (1 + Real.exp (D.τ v))
/-- The complement of the logistic function. -/
noncomputable def e (v : ℝ) : ℝ := Real.exp (-D.u v)
noncomputable def θ (v : ℝ) : ℝ := D.t₀ * D.u v
noncomputable def μ (v : ℝ) : ℝ := D.lam v * (1 - D.e v)
noncomputable def μ' (v : ℝ) : ℝ := D.lam' v * (1 - D.e v) - D.lam v * (D.e v * (D.μ v / D.t₀))
noncomputable def ε (v : ℝ) : ℝ := -(D.E₁ * (√(1 + D.u v))⁻¹) - D.E₂ * (D.u v - D.τ v) + 2 * (√v)⁻¹
noncomputable def ε₁ (v : ℝ) : ℝ := -(D.E₁ / 2 * (D.μ v / D.t₀ * ((1 + D.u v) * √(1 + D.u v))⁻¹)) -
  D.E₂ * (D.lam v / D.t₀ * D.e v) - (v * √v)⁻¹
noncomputable def ε₂ (v : ℝ) : ℝ := -(D.E₁ / 2 * (D.μ' v / D.t₀ * ((1 + D.u v) * √(1 + D.u v))⁻¹ +
    3 / 2 * (D.μ v / D.t₀) ^ 2 * ((1 + D.u v) ^ 2 * √(1 + D.u v))⁻¹)) -
  D.E₂ * (D.lam' v / D.t₀ * D.e v + D.lam v / D.t₀ * (D.e v * (D.μ v / D.t₀))) + 3 / 2 * (v ^ 2 * √v)⁻¹
noncomputable def c (v : ℝ) : ℝ := (v ^ D.p)⁻¹
noncomputable def c₁ (v : ℝ) : ℝ := -(D.p / v * (v ^ D.p)⁻¹)
noncomputable def c₂ (v : ℝ) : ℝ := D.p * (D.p + 1) / v ^ 2 * (v ^ D.p)⁻¹

lemma u_nonneg (v : ℝ) : 0 ≤ D.u v := Real.log_nonneg (by linarith [Real.exp_pos (D.τ v)])
lemma τ_le (v : ℝ) : D.τ v ≤ D.u v := by
  rw [u, Real.le_log_iff_exp_le (by positivity)]; linarith
lemma u_le {v : ℝ} (h : 0 ≤ D.τ v) : D.u v ≤ D.τ v + Real.log 2 := by
  have h1 : Real.exp (D.τ v + Real.log 2) = 2 * Real.exp (D.τ v) := by
    rw [Real.exp_add, Real.exp_log two_pos, mul_comm]
  rw [u, Real.log_le_iff_le_exp (by positivity), h1]
  linarith [Real.one_le_exp h]
lemma e_pos (v : ℝ) : 0 < D.e v := Real.exp_pos _
lemma e_le (v : ℝ) : D.e v ≤ 1 := Real.exp_le_one_iff.2 (by linarith [D.u_nonneg v])
lemma e_eq (v : ℝ) : D.e v = (1 + Real.exp (D.τ v))⁻¹ := by
  rw [e, u, Real.exp_neg, Real.exp_log (by positivity)]

variable {D} {v : ℝ} (h0 : 0 < D.t₀) (hL : HasDerivAt D.Lam (D.lam v) v) (hl : HasDerivAt D.lam (D.lam' v) v)

include h0 hL in
lemma dτ : HasDerivAt D.τ (-(D.lam v / D.t₀)) v := by
  refine ((hL.const_sub (D.Lam D.V)).div_const D.t₀).congr_deriv ?_; ring

include h0 hL in
lemma du : HasDerivAt D.u (-(D.μ v / D.t₀)) v := by
  have h1 := ((dτ h0 hL).exp.const_add 1).log (by positivity)
  refine h1.congr_deriv ?_
  rw [μ, e_eq]; field_simp; ring

include h0 hL in
lemma de : HasDerivAt D.e (D.e v * (D.μ v / D.t₀)) v := by
  refine (du h0 hL).fun_neg.exp.congr_deriv ?_
  change D.e v * _ = _; ring

include h0 hL in
lemma dθ : HasDerivAt D.θ (-D.μ v) v := by
  refine ((du h0 hL).const_mul D.t₀).congr_deriv ?_; field_simp

include h0 hL hl in
lemma dμ : HasDerivAt D.μ (D.μ' v) v := by
  refine (hl.mul ((de h0 hL).const_sub 1)).congr_deriv ?_
  rw [μ']; ring

lemma d_sqrt_inv {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : 0 < f x) :
    HasDerivAt (fun x => (√(f x))⁻¹) (-(f' / 2 * (f x * √(f x))⁻¹)) x := by
  have h1 := (hf.sqrt h.ne').fun_inv (Real.sqrt_pos.2 h).ne'
  refine h1.congr_deriv ?_
  have := Real.sqrt_pos.2 h
  rw [Real.sq_sqrt h.le]; field_simp

lemma d_sqrt_inv2 {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : 0 < f x) :
    HasDerivAt (fun x => (f x * √(f x))⁻¹) (-(3 / 2 * f' * (f x ^ 2 * √(f x))⁻¹)) x := by
  have hs := Real.sqrt_pos.2 h
  have h1 := (hf.fun_mul (hf.sqrt h.ne')).fun_inv (mul_pos h hs).ne'
  refine h1.congr_deriv ?_
  have e : √(f x) ^ 2 = f x := Real.sq_sqrt h.le
  generalize √(f x) = s at hs e ⊢
  rw [← e]; field_simp; ring

include h0 hL in
lemma dε (hv : 0 < v) : HasDerivAt D.ε (D.ε₁ v) v := by
  have hu := D.u_nonneg v
  have h1 := d_sqrt_inv ((du h0 hL).const_add 1) (by linarith)
  have h2 := (du h0 hL).fun_sub (dτ h0 hL)
  have h3 := d_sqrt_inv (hasDerivAt_id v) hv
  refine (((h1.const_mul D.E₁).fun_neg.fun_sub (h2.const_mul D.E₂)).fun_add (h3.const_mul 2)).congr_deriv ?_
  rw [ε₁]
  have e : D.μ v / D.t₀ = D.lam v / D.t₀ - D.lam v / D.t₀ * D.e v := by rw [μ]; ring
  have e' : D.E₂ * (-(D.μ v / D.t₀) - -(D.lam v / D.t₀)) = D.E₂ * (D.lam v / D.t₀ * D.e v) := by rw [e]; ring
  rw [e']; simp only [id]; ring

include h0 hL hl in
lemma dε₁ (hv : 0 < v) : HasDerivAt D.ε₁ (D.ε₂ v) v := by
  have hu := D.u_nonneg v
  have h1 := d_sqrt_inv2 ((du h0 hL).const_add 1) (by linarith)
  have h2 := ((dμ h0 hL hl).div_const D.t₀).fun_mul h1
  have h3 := (hl.div_const D.t₀).fun_mul (de h0 hL)
  have h4 := d_sqrt_inv2 (hasDerivAt_id v) hv
  refine (((h2.const_mul (D.E₁ / 2)).fun_neg.fun_sub (h3.const_mul D.E₂)).fun_sub h4).congr_deriv ?_
  rw [ε₂]; simp only [id]; ring

lemma dc (hv : 0 < v) : HasDerivAt D.c (D.c₁ v) v := by
  refine ((hasDerivAt_pow D.p v).fun_inv (pow_pos hv _).ne').congr_deriv ?_
  rw [c₁]
  rcases D.p with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; field_simp

lemma dc₁ (hv : 0 < v) : HasDerivAt D.c₁ (D.c₂ v) v := by
  have h1 := ((hasDerivAt_id v).fun_inv hv.ne').const_mul (D.p : ℝ)
  have h2 := (h1.fun_mul (dc (D := D) hv)).fun_neg
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  · simp only [id, c, c₁, c₂]; field_simp; ring
  · simp only [id, c, c₁]; ring

end Ck

/-! ### The bounds -/

lemma exp_mul_le {u : ℝ} (hu : 0 ≤ u) : (1 + u) * Real.exp (-u) ≤ 1 ∧ (1 + u) ^ 2 * Real.exp (-u) ≤ 2 := by
  have h := Real.exp_pos (-u)
  have e : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h1 := Real.add_one_le_exp u
  have h2 := Real.quadratic_le_exp_of_nonneg hu
  constructor
  · rw [← e]; exact mul_le_mul_of_nonneg_right (by linarith) h.le
  · have : (1 + u) ^ 2 ≤ 2 * Real.exp u := by nlinarith
    calc _ ≤ 2 * Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right this h.le
      _ = 2 := by rw [mul_assoc, e, mul_one]

/-- `(1 + log r)² ≤ 16 √r`. -/
lemma log_sq_le {r : ℝ} (hr : 1 ≤ r) : 0 ≤ Real.log r ∧ (1 + Real.log r) ^ 2 ≤ 16 * √r := by
  have h0 : 0 < r := by linarith
  have h1 := Real.log_nonneg hr
  refine ⟨h1, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = √(√r) := ⟨_, rfl⟩
  have hsr : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have hs1 : 1 ≤ s := hs ▸ Real.one_le_sqrt.2 hsr
  have e1 : s ^ 2 = √r := by rw [hs, Real.sq_sqrt (by linarith)]
  have e2 : r = s ^ 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, e1, Real.sq_sqrt h0.le]
  have h2 := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
  have h3 : Real.log r = 4 * Real.log s := by rw [e2, Real.log_pow]; norm_num
  rw [← e1]
  have h4 : 1 + Real.log r ≤ 4 * s := by linarith
  nlinarith

end Sink

end UniverseBirth
