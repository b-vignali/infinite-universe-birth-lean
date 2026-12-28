/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.FieldDivergence

/-!
# Radial supersolutions

The functions `e^{A(v) + φ(|x|²)}`. They contain the explicit ceiling, with
`φ(u) = -(d+1) log (1 + ℓ² u)`, and a radial wall, with `φ(u) = λ √(1 + u)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

namespace Stat

variable {d : ℕ}

/-- The function `e^{A(v) + φ(|x|²)}`, with the gain `κ` times the function. -/
noncomputable def rad (A A₁ A₂ φ φ₁ φ₂ : ℝ → ℝ) (κ : ℝ) : Jet d where
  f v x := Real.exp (A v + φ (‖x‖ ^ 2))
  fv v x := A₁ v * Real.exp (A v + φ (‖x‖ ^ 2))
  fvv v x := (A₁ v ^ 2 + A₂ v) * Real.exp (A v + φ (‖x‖ ^ 2))
  G v x := (2 * φ₁ (‖x‖ ^ 2) * Real.exp (A v + φ (‖x‖ ^ 2))) • x
  Gv v x := (A₁ v * (2 * φ₁ (‖x‖ ^ 2) * Real.exp (A v + φ (‖x‖ ^ 2)))) • x
  L v x := (2 * φ₁ (‖x‖ ^ 2) * Real.exp (A v + φ (‖x‖ ^ 2))) • ContinuousLinearMap.id ℝ _ +
    ((4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * φ₂ (‖x‖ ^ 2)) * Real.exp (A v + φ (‖x‖ ^ 2))) • proj x
  S v x := κ * Real.exp (A v + φ (‖x‖ ^ 2))

lemma dv_of_v {h : ℝ → ℝ} {a v : ℝ} (x : EuclideanSpace ℝ (Fin d)) (hh : HasDerivAt h a v) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => h q.1) (dv a 0) (v, x) := by
  refine (hh.hasFDerivAt.comp (v, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (v, x)))).congr_fderiv ?_
  ext w <;> simp

lemma dv_of_sq {h : ℝ → ℝ} {a : ℝ} (v : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hh : HasDerivAt h a (‖x‖ ^ 2)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => h (‖q.2‖ ^ 2)) (dv 0 ((2 * a) • x)) (v, x) := by
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (v, x))).norm_sq
  refine (hh.comp_hasFDerivAt (v, x) h2).congr_fderiv ?_
  ext w
  · simp
  · simp [real_inner_smul_left]; ring

/-- The conditions of a supersolution, for a radial function. -/
lemma good_rad {A A₁ A₂ φ φ₁ φ₂ : ℝ → ℝ} {κ v₁ s₀ s₁ K δ p q : ℝ}
    (hA : ∀ v, HasDerivAt A (A₁ v) v) (hA₁ : ∀ v, HasDerivAt A₁ (A₂ v) v)
    (hφ : ∀ u, 0 ≤ u → HasDerivAt φ (φ₁ u) u) (hφ₁ : ∀ u, 0 ≤ u → HasDerivAt φ₁ (φ₂ u) u)
    (h1 : ∀ u, 0 ≤ u → 4 * φ₁ u ^ 2 * u ≤ p)
    (h2 : ∀ u, 0 ≤ u → 2 * |φ₁ u| + (4 * φ₁ u ^ 2 + 4 * |φ₂ u|) * u ≤ q)
    (hs₀ : 0 ≤ s₀) (hκ : 0 ≤ κ) (gain : ∀ v, A₁ v + s₁ * (d * q) ≤ -κ)
    (hK : ∀ v, |A₁ v| ≤ K * κ) (hp : p ≤ δ * κ) (hvv : ∀ v, A₁ v ^ 2 + |A₂ v| ≤ δ * κ)
    (hq : q ≤ K * κ) (h1' : ∀ v, |A₁ v| ≤ 1) (hκδ : κ ≤ δ) :
    (rad A A₁ A₂ φ φ₁ φ₂ κ : Jet d).Good v₁ s₀ s₁ K δ := by
  have hu : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ ‖x‖ ^ 2 := fun x => sq_nonneg _
  have hq0 : 0 ≤ q := by have := h2 0 le_rfl; have := abs_nonneg (φ₁ 0); linarith
  have hf : ∀ v (x : EuclideanSpace ℝ (Fin d)), HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      Real.exp (A q.1 + φ (‖q.2‖ ^ 2))) (dv (A₁ v * Real.exp (A v + φ (‖x‖ ^ 2)))
        ((2 * φ₁ (‖x‖ ^ 2) * Real.exp (A v + φ (‖x‖ ^ 2))) • x)) (v, x) := fun v x => by
    refine (dv_add (dv_of_v x (hA v)) (dv_of_sq v x (hφ _ (hu x)))).exp.congr_fderiv ?_
    ext w
    · simp; ring
    · simp [real_inner_smul_left]; ring
  have hL : ∀ v (x : EuclideanSpace ℝ (Fin d)), ‖(rad A A₁ A₂ φ φ₁ φ₂ κ : Jet d).L v x‖ ≤
      q * Real.exp (A v + φ (‖x‖ ^ 2)) := fun v x => by
    have he := Real.exp_pos (A v + φ (‖x‖ ^ 2))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos he, abs_two]
    have h3 : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h4 : |4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * φ₂ (‖x‖ ^ 2)| ≤ 4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * |φ₂ (‖x‖ ^ 2)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc _ ≤ 2 * |φ₁ (‖x‖ ^ 2)| * Real.exp (A v + φ (‖x‖ ^ 2)) * 1 +
          (4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * |φ₂ (‖x‖ ^ 2)|) * Real.exp (A v + φ (‖x‖ ^ 2)) * ‖x‖ ^ 2 := by
          gcongr; exact norm_proj_le x
      _ = (2 * |φ₁ (‖x‖ ^ 2)| + (4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * |φ₂ (‖x‖ ^ 2)|) * ‖x‖ ^ 2) *
          Real.exp (A v + φ (‖x‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h2 _ (hu x)) he.le
  have hG : ∀ v (x : EuclideanSpace ℝ (Fin d)), ‖(rad A A₁ A₂ φ φ₁ φ₂ κ : Jet d).G v x‖ ^ 2 ≤
      p * Real.exp (A v + φ (‖x‖ ^ 2)) ^ 2 := fun v x => by
    change ‖(2 * φ₁ (‖x‖ ^ 2) * Real.exp (A v + φ (‖x‖ ^ 2))) • x‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have := mul_le_mul_of_nonneg_right (h1 _ (hu x)) (sq_nonneg (Real.exp (A v + φ (‖x‖ ^ 2))))
    linarith
  refine ⟨fun v _ x => hf v x, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => (Real.exp_pos _).le,
    fun v _ x => mul_nonneg hκ (Real.exp_pos _).le, fun v _ x s hs => ?_, fun v _ x => ?_,
    fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_⟩
  · refine (Jet.dv_mul (dv_of_v x (hA₁ v)) (hf v x)).congr_fderiv ?_
    change _ = dv ((A₁ v ^ 2 + A₂ v) * _) ((A₁ v * _) • x)
    ext w
    · simp; ring
    · simp [real_inner_smul_left]; ring
  · have e2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => q.2)
        (dV 0 (ContinuousLinearMap.id ℝ _)) (v, x) := by
      refine (hasFDerivAt_snd (𝕜 := ℝ) (p := (v, x))).congr_fderiv ?_
      ext w <;> simp
    have h4 := dV_smul (Jet.dv_mul (dv_of_sq v x ((hφ₁ _ (hu x)).const_mul 2)) (hf v x)) e2
    refine h4.congr_fderiv ?_
    change _ = dV ((A₁ v * _) • x) (_ • _ + (_ * _) • proj x)
    ext w j
    · simp; left; ring
    · simp [real_inner_smul_left, inner_add_left]; ring
  · change A₁ v * _ + s * tr ((rad A A₁ A₂ φ φ₁ φ₂ κ : Jet d).L v x) ≤ -(κ * _)
    have he := Real.exp_pos (A v + φ (‖x‖ ^ 2))
    have h3 := (le_abs_self _).trans (abs_tr_le ((rad A A₁ A₂ φ φ₁ φ₂ κ : Jet d).L v x))
    have h4 : tr ((rad A A₁ A₂ φ φ₁ φ₂ κ : Jet d).L v x) ≤ d * (q * Real.exp (A v + φ (‖x‖ ^ 2))) :=
      h3.trans (mul_le_mul_of_nonneg_left (hL v x) (Nat.cast_nonneg d))
    have h5 := mul_le_mul_of_nonneg_left h4 (hs₀.trans hs.1)
    have h6 : s * (d * (q * Real.exp (A v + φ (‖x‖ ^ 2)))) ≤
        s₁ * (d * (q * Real.exp (A v + φ (‖x‖ ^ 2)))) :=
      mul_le_mul_of_nonneg_right hs.2 (by positivity)
    have h7 := mul_le_mul_of_nonneg_right (gain v) he.le
    linarith
  · change |A₁ v * _| ≤ K * (κ * _)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK v) (Real.exp_pos _).le
  · refine (hG v x).trans ?_
    change _ ≤ δ * (κ * Real.exp (A v + φ (‖x‖ ^ 2))) * Real.exp (A v + φ (‖x‖ ^ 2))
    have := mul_le_mul_of_nonneg_right hp (sq_nonneg (Real.exp (A v + φ (‖x‖ ^ 2))))
    linarith
  · change |(A₁ v ^ 2 + A₂ v) * _| ≤ δ * (κ * _)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hvv v)) (Real.exp_pos _).le
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _)]
  · refine (hL v x).trans ?_
    change _ ≤ K * (κ * _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
  · have e : (rad A A₁ A₂ φ φ₁ φ₂ κ : Jet d).Gv v x = A₁ v • (rad A A₁ A₂ φ φ₁ φ₂ κ : Jet d).G v x := by
      change (A₁ v * _) • x = A₁ v • (_ • x); rw [smul_smul]
    have h3 : A₁ v ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h1' v)
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h4 := (mul_le_of_le_one_left (sq_nonneg _) h3).trans (hG v x)
    refine h4.trans ?_
    change _ ≤ δ * (κ * Real.exp (A v + φ (‖x‖ ^ 2))) * Real.exp (A v + φ (‖x‖ ^ 2))
    have := mul_le_mul_of_nonneg_right hp (sq_nonneg (Real.exp (A v + φ (‖x‖ ^ 2))))
    linarith
  · exact mul_le_mul_of_nonneg_right hκδ (Real.exp_pos _).le

/-- The profile of the explicit ceiling. -/
lemma prof_poly {a l : ℝ} (ha : 0 ≤ a) (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun u => -(a * Real.log (1 + l ^ 2 * u))) (-(a * l ^ 2) / (1 + l ^ 2 * u)) u ∧
    HasDerivAt (fun u => -(a * l ^ 2) / (1 + l ^ 2 * u)) (a * l ^ 4 / (1 + l ^ 2 * u) ^ 2) u ∧
    4 * (-(a * l ^ 2) / (1 + l ^ 2 * u)) ^ 2 * u ≤ a ^ 2 * l ^ 2 ∧
    2 * |-(a * l ^ 2) / (1 + l ^ 2 * u)| + (4 * (-(a * l ^ 2) / (1 + l ^ 2 * u)) ^ 2 +
      4 * |a * l ^ 4 / (1 + l ^ 2 * u) ^ 2|) * u ≤ (a ^ 2 + 3 * a) * l ^ 2 := by
  have hR : 0 < 1 + l ^ 2 * u := by positivity
  have h0 : HasDerivAt (fun u => 1 + l ^ 2 * u) (l ^ 2) u := by
    simpa using ((hasDerivAt_id u).const_mul (l ^ 2)).const_add 1
  have h3 : 4 * (l ^ 2 * u) / (1 + l ^ 2 * u) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - l ^ 2 * u)]
  have h4 : 4 * (-(a * l ^ 2) / (1 + l ^ 2 * u)) ^ 2 * u ≤ a ^ 2 * l ^ 2 := by
    have e : 4 * (-(a * l ^ 2) / (1 + l ^ 2 * u)) ^ 2 * u =
        a ^ 2 * l ^ 2 * (4 * (l ^ 2 * u) / (1 + l ^ 2 * u) ^ 2) := by field_simp
    rw [e]; exact mul_le_of_le_one_right (by positivity) h3
  refine ⟨?_, ?_, h4, ?_⟩
  · refine ((h0.log hR.ne').const_mul a).fun_neg.congr_deriv ?_; ring
  · refine ((h0.fun_inv hR.ne').const_mul (-(a * l ^ 2))).congr_deriv ?_
    field_simp
  · have h5 : |-(a * l ^ 2) / (1 + l ^ 2 * u)| ≤ a * l ^ 2 := by
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a * l ^ 2), abs_of_pos hR]
      exact div_le_self (by positivity) (by nlinarith [mul_nonneg (sq_nonneg l) hu])
    have h6 : 4 * |a * l ^ 4 / (1 + l ^ 2 * u) ^ 2| * u ≤ a * l ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have e : 4 * (a * l ^ 4 / (1 + l ^ 2 * u) ^ 2) * u =
          a * l ^ 2 * (4 * (l ^ 2 * u) / (1 + l ^ 2 * u) ^ 2) := by ring
      rw [e]; exact mul_le_of_le_one_right (by positivity) h3
    linarith

/-- The profile of the wall. -/
lemma prof_wall {l : ℝ} (hl : 0 ≤ l) (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun u => l * √(1 + u)) (l / (2 * √(1 + u))) u ∧
    HasDerivAt (fun u => l / (2 * √(1 + u))) (-(l / (4 * (1 + u) * √(1 + u)))) u ∧
    4 * (l / (2 * √(1 + u))) ^ 2 * u ≤ l ^ 2 ∧
    2 * |l / (2 * √(1 + u))| + (4 * (l / (2 * √(1 + u))) ^ 2 +
      4 * |-(l / (4 * (1 + u) * √(1 + u)))|) * u ≤ l ^ 2 + 2 * l := by
  have hR : 0 < 1 + u := by positivity
  have hs : 0 < √(1 + u) := Real.sqrt_pos.2 hR
  have hs1 : 1 ≤ √(1 + u) := Real.one_le_sqrt.2 (by linarith)
  have hsq : √(1 + u) ^ 2 = 1 + u := Real.sq_sqrt hR.le
  have h0 : HasDerivAt (fun u => 1 + u) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have h1 := h0.sqrt hR.ne'
  have h4 : 4 * (l / (2 * √(1 + u))) ^ 2 * u ≤ l ^ 2 := by
    have e : 4 * (l / (2 * √(1 + u))) ^ 2 * u = l ^ 2 * (u / (1 + u)) := by
      rw [div_pow, mul_pow, hsq]; field_simp; ring
    rw [e]; exact mul_le_of_le_one_right (by positivity) ((div_le_one hR).2 (by linarith))
  refine ⟨?_, ?_, h4, ?_⟩
  · refine (h1.const_mul l).congr_deriv ?_; ring
  · refine (((h1.const_mul 2).fun_inv (by positivity)).const_mul l).congr_deriv ?_
    rw [mul_pow, hsq]; field_simp; ring
  · have h5 : 2 * |l / (2 * √(1 + u))| ≤ l := by
      rw [abs_of_nonneg (by positivity)]
      have e : 2 * (l / (2 * √(1 + u))) = l / √(1 + u) := by field_simp
      rw [e]; exact div_le_self hl hs1
    have h6 : 4 * |-(l / (4 * (1 + u) * √(1 + u)))| * u ≤ l := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have e : 4 * (l / (4 * (1 + u) * √(1 + u))) * u = l * (u / ((1 + u) * √(1 + u))) := by field_simp
      rw [e]; refine mul_le_of_le_one_right hl ((div_le_one (by positivity)).2 ?_)
      nlinarith
    linarith

end Stat

end UniverseBirth
