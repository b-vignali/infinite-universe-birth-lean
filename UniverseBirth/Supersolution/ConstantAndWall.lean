/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.Cone

/-!
# The constant and the wall
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

lemma tr_zero : tr (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := by simp [tr]

lemma tr_id : tr (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = d := by simp [tr]

/-- The map `w ↦ ⟪u, w⟫ u`. -/
noncomputable def proj (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := (innerSL ℝ u).smulRight u

@[simp] lemma proj_apply (u w : EuclideanSpace ℝ (Fin d)) : proj u w = ⟪u, w⟫ • u := rfl

lemma norm_proj_le (u : EuclideanSpace ℝ (Fin d)) : ‖proj u‖ ≤ ‖u‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [proj_apply, norm_smul, Real.norm_eq_abs]
  have := abs_real_inner_le_norm u w
  have h := mul_le_mul_of_nonneg_right this (norm_nonneg u)
  linarith

lemma tr_proj (u : EuclideanSpace ℝ (Fin d)) : tr (proj u) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [tr, sq, EuclideanSpace.inner_single_right]

namespace Jet

/-- The constant component. -/
noncomputable def const (ε V : ℝ) : Jet d where
  f v _ := Real.exp (ε * (V - v))
  fv v _ := -ε * Real.exp (ε * (V - v))
  fvv v _ := ε ^ 2 * Real.exp (ε * (V - v))
  G _ _ := 0
  Gv _ _ := 0
  L _ _ := 0
  S v _ := ε * Real.exp (ε * (V - v))

lemma hasFDerivAt_exp (a c σ V v : ℝ) (x : EuclideanSpace ℝ (Fin d)) (h : c = a * -σ) :
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => a * Real.exp (σ * (V - z.1)))
      (dv (c * Real.exp (σ * (V - v))) 0) (v, x) := by
  have h1 : HasDerivAt (fun v => a * Real.exp (σ * (V - v))) (a * (Real.exp (σ * (V - v)) * (σ * -1))) v :=
    ((((hasDerivAt_id v).const_sub V).const_mul σ).exp).const_mul a
  have h2 := h1.hasFDerivAt.comp (v, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (v, x)))
  refine h2.congr_fderiv ?_
  ext z <;> simp [h]; ring

lemma good_const {v₁ s₀ s₁ K δ ε : ℝ} (V : ℝ) (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (hK : 1 ≤ K) :
    (const ε V : Jet d).Good v₁ s₀ s₁ K δ := by
  have hp : ∀ v, 0 < Real.exp (ε * (V - v)) := fun v => Real.exp_pos _
  refine ⟨fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => (hp v).le,
    fun v _ x => mul_nonneg hε (hp v).le,
    fun v _ x s _ => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_,
    fun v _ x => ?_, fun v _ x => ?_⟩
  · have := hasFDerivAt_exp 1 (-ε) ε V v x (by ring)
    simp only [one_mul] at this; exact this
  · exact hasFDerivAt_exp (-ε) (ε ^ 2) ε V v x (by ring)
  · have e2 : dV (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by ext <;> simp [dV]
    change HasFDerivAt (fun _ => (0 : EuclideanSpace ℝ (Fin d))) (dV 0 0) _
    rw [e2]; exact hasFDerivAt_const _ _
  · change -ε * _ + s * tr 0 ≤ -(ε * _); rw [tr_zero]; linarith
  · change |-ε * _| ≤ K * (ε * _)
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hε (hp v).le)]
    exact le_mul_of_one_le_left (mul_nonneg hε (hp v).le) hK
  · change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ δ * (ε * _) * _
    rw [norm_zero]
    have := hε.trans hεδ
    exact (by norm_num : (0 : ℝ) ^ 2 = 0).le.trans
      (mul_nonneg (mul_nonneg this (mul_nonneg hε (hp v).le)) (hp v).le)
  · change |ε ^ 2 * _| ≤ δ * (ε * _)
    have := hp v
    rw [abs_of_nonneg (by positivity), sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hεδ (by positivity)
  · change ‖(0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ K * (ε * _)
    rw [norm_zero]; have := hp v; positivity
  · change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ δ * (ε * _) * _
    rw [norm_zero]
    have := hε.trans hεδ
    exact (by norm_num : (0 : ℝ) ^ 2 = 0).le.trans
      (mul_nonneg (mul_nonneg this (mul_nonneg hε (hp v).le)) (hp v).le)
  · exact mul_le_mul_of_nonneg_right hεδ (hp v).le

/-- The wall, in the direction of the coordinate `i`. -/
noncomputable def wall (lam σ V : ℝ) (i : Fin d) : Jet d where
  f v x := Real.exp (σ * (V - v)) * Real.cosh (lam * x i)
  fv v x := -σ * (Real.exp (σ * (V - v)) * Real.cosh (lam * x i))
  fvv v x := σ ^ 2 * (Real.exp (σ * (V - v)) * Real.cosh (lam * x i))
  G v x := (lam * (Real.exp (σ * (V - v)) * Real.sinh (lam * x i))) • EuclideanSpace.single i 1
  Gv v x := (-σ * (lam * (Real.exp (σ * (V - v)) * Real.sinh (lam * x i)))) • EuclideanSpace.single i 1
  L v x := (lam ^ 2 * (Real.exp (σ * (V - v)) * Real.cosh (lam * x i))) • proj (EuclideanSpace.single i 1)
  S v x := σ / 2 * (Real.exp (σ * (V - v)) * Real.cosh (lam * x i))

lemma hasFDerivAt_wall {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y) (lam σ V v : ℝ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        c * (Real.exp (σ * (V - z.1)) * g (lam * z.2 i)))
      (dv (-σ * (c * (Real.exp (σ * (V - v)) * g (lam * x i))))
        ((c * lam * (Real.exp (σ * (V - v)) * g' (lam * x i))) • EuclideanSpace.single i 1)) (v, x) := by
  have h1 : HasDerivAt (fun v => Real.exp (σ * (V - v))) (Real.exp (σ * (V - v)) * (σ * -1)) v :=
    (((hasDerivAt_id v).const_sub V).const_mul σ).exp
  have h2 := h1.hasFDerivAt.comp (v, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (v, x)))
  have h3 : HasDerivAt (fun y => g (lam * y)) (g' (lam * x i) * lam) (x i) :=
    (hg _).comp (x i) (by simpa using (hasDerivAt_id (x i)).const_mul lam)
  have h4 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 i)
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ _)) (v, x) :=
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ _) :
      ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
  have h5 := h3.hasFDerivAt.comp (v, x) h4
  refine ((h2.mul h5).const_mul c).congr_fderiv ?_
  ext z
  · simp; ring
  · simp [real_inner_smul_left, EuclideanSpace.inner_single_left]; ring

lemma good_wall {v₁ s₀ s₁ K δ lam σ : ℝ} (V : ℝ) (i : Fin d) (hs₀ : 0 ≤ s₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 2 ≤ K) (h1 : lam ^ 2 = δ * σ / 2) (h2 : 2 * σ ≤ δ) (h3 : 2 * s₁ * lam ^ 2 ≤ σ) (hσ : 0 ≤ σ) :
    (wall lam σ V i).Good v₁ s₀ s₁ K δ := by
  have hp : ∀ v (x : EuclideanSpace ℝ (Fin d)),
      0 < Real.exp (σ * (V - v)) * Real.cosh (lam * x i) := fun v x =>
    mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have hq : ∀ v (x : EuclideanSpace ℝ (Fin d)), (Real.exp (σ * (V - v)) * Real.sinh (lam * x i)) ^ 2 ≤
      (Real.exp (σ * (V - v)) * Real.cosh (lam * x i)) ^ 2 := fun v x => by
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.cosh_sq]; linarith
  have hn : ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hsm : ∀ c : ℝ, ‖c • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = c ^ 2 :=
    fun c => by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  refine ⟨fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => (hp v x).le,
    fun v _ x => mul_nonneg (by linarith) (hp v x).le,
    fun v _ x s hs => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_,
    fun v _ x => ?_, fun v _ x => ?_⟩
  · have := hasFDerivAt_wall Real.hasDerivAt_cosh lam σ V v i x 1
    simp only [one_mul] at this; exact this
  · refine (hasFDerivAt_wall Real.hasDerivAt_cosh lam σ V v i x (-σ)).congr_fderiv ?_
    change _ = dv (σ ^ 2 * _) ((-σ * (lam * _)) • _)
    congr 1
    · ring
    · congr 1; ring
  · have h := (hasFDerivAt_wall Real.hasDerivAt_sinh lam σ V v i x lam).smul_const
      (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))
    refine h.congr_fderiv ?_
    change _ = dV ((-σ * (lam * _)) • _) ((lam ^ 2 * _) • _)
    ext z j
    · simp
    · simp [real_inner_smul_left, EuclideanSpace.inner_single_left]; ring
  · change -σ * _ + s * tr ((lam ^ 2 * _) • proj _) ≤ -(σ / 2 * _)
    rw [tr_smul, tr_proj, hn, one_pow, mul_one]
    have h4 : s * lam ^ 2 ≤ σ / 2 := by
      have := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg lam); linarith
    have := mul_le_mul_of_nonneg_right h4 (hp v x).le
    linarith
  · change |-σ * _| ≤ K * (σ / 2 * _)
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hσ (hp v x).le)]
    have := mul_le_mul_of_nonneg_right hK (mul_nonneg hσ (hp v x).le); linarith
  · change ‖(lam * _) • _‖ ^ 2 ≤ δ * (σ / 2 * _) *
      (Real.exp (σ * (V - v)) * Real.cosh (lam * x i))
    rw [hsm, mul_pow, h1]
    have := mul_le_mul_of_nonneg_left (hq v x) (show 0 ≤ δ * σ / 2 by positivity)
    linarith
  · change |σ ^ 2 * _| ≤ δ * (σ / 2 * _)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp v x).le)]
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hσ (hp v x).le); linarith
  · change ‖(lam ^ 2 * _) • proj _‖ ≤ K * (σ / 2 * _)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp v x).le)]
    have h4 := norm_proj_le (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))
    rw [hn, one_pow] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg lam) (hp v x).le)
    refine h5.trans ?_
    rw [mul_one, h1]
    have h6 : δ * σ / 2 ≤ K * (σ / 2) := by nlinarith
    have := mul_le_mul_of_nonneg_right h6 (hp v x).le; linarith
  · change ‖(-σ * (lam * _)) • _‖ ^ 2 ≤ δ * (σ / 2 * _) *
      (Real.exp (σ * (V - v)) * Real.cosh (lam * x i))
    rw [hsm, mul_pow, mul_pow, h1]
    have h6 : (-σ) ^ 2 ≤ 1 := by rw [neg_sq]; nlinarith
    have h7 := mul_le_mul_of_nonneg_left (hq v x) (show 0 ≤ δ * σ / 2 by positivity)
    have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ δ * σ / 2 *
      (Real.exp (σ * (V - v)) * Real.sinh (lam * x i)) ^ 2 by positivity)
    linarith
  · exact (mul_le_mul_of_nonneg_right (by linarith) (hp v x).le)

end Jet

end UniverseBirth
