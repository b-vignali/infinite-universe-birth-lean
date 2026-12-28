/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Statements

/-!
# Minkowski space, dilations and Lorentz boosts

The boost of momentum `p` is an automorphism of the causal order, preserves the volume, and
brings to rest an affine function whose gradient is timelike.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

/-- Minkowski space with `d` dimensions of space and the coordinates `(time, position)`. -/
def Mink (d : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin d)

namespace Mink

variable {d : ℕ}

noncomputable instance : NormedAddCommGroup (Mink d) :=
  inferInstanceAs (NormedAddCommGroup (ℝ × EuclideanSpace ℝ (Fin d)))
noncomputable instance : NormedSpace ℝ (Mink d) :=
  inferInstanceAs (NormedSpace ℝ (ℝ × EuclideanSpace ℝ (Fin d)))
instance : FiniteDimensional ℝ (Mink d) :=
  inferInstanceAs (FiniteDimensional ℝ (ℝ × EuclideanSpace ℝ (Fin d)))
noncomputable instance : MeasureSpace (Mink d) :=
  inferInstanceAs (MeasureSpace (ℝ × EuclideanSpace ℝ (Fin d)))
instance : BorelSpace (Mink d) := inferInstanceAs (BorelSpace (ℝ × EuclideanSpace ℝ (Fin d)))
instance : StandardBorelSpace (Mink d) :=
  inferInstanceAs (StandardBorelSpace (ℝ × EuclideanSpace ℝ (Fin d)))
instance : (volume : Measure (Mink d)).IsAddHaarMeasure :=
  inferInstanceAs (Measure.prod (volume : Measure ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin d)))).IsAddHaarMeasure

/-- The time coordinate. -/
def t (z : Mink d) : ℝ := z.1
/-- The position. -/
def x (z : Mink d) : EuclideanSpace ℝ (Fin d) := z.2

@[ext] lemma ext {z z' : Mink d} (h : z.t = z'.t) (h' : z.x = z'.x) : z = z' := Prod.ext h h'
@[simp] lemma t_add (z z' : Mink d) : (z + z').t = z.t + z'.t := rfl
@[simp] lemma x_add (z z' : Mink d) : (z + z').x = z.x + z'.x := rfl
@[simp] lemma t_sub (z z' : Mink d) : (z - z').t = z.t - z'.t := rfl
@[simp] lemma x_sub (z z' : Mink d) : (z - z').x = z.x - z'.x := rfl
@[simp] lemma t_smul (c : ℝ) (z : Mink d) : (c • z).t = c * z.t := rfl
@[simp] lemma x_smul (c : ℝ) (z : Mink d) : (c • z).x = c • z.x := rfl

lemma continuous_t : Continuous (t : Mink d → ℝ) := continuous_fst
lemma continuous_x : Continuous (x : Mink d → _) := continuous_snd

/-- The causal order. -/
instance : PartialOrder (Mink d) where
  le z z' := ‖z'.x - z.x‖ ≤ z'.t - z.t
  le_refl z := by simp
  le_trans z z' z'' h h' := by
    have := norm_sub_le_norm_sub_add_norm_sub z''.x z'.x z.x
    linarith
  le_antisymm z z' h h' := by
    have h1 := norm_nonneg (z'.x - z.x)
    have h2 := norm_nonneg (z.x - z'.x)
    refine ext (by linarith) ?_
    have : ‖z'.x - z.x‖ = 0 := by linarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

lemma le_def {z z' : Mink d} : z ≤ z' ↔ ‖z'.x - z.x‖ ≤ z'.t - z.t := Iff.rfl

lemma measurableSet_le' : MeasurableSet {q : Mink d × Mink d | q.1 ≤ q.2} := by
  have h1 : Continuous fun q : Mink d × Mink d => ‖q.2.x - q.1.x‖ :=
    ((continuous_x.comp continuous_snd).sub (continuous_x.comp continuous_fst)).norm
  have h2 : Continuous fun q : Mink d × Mink d => q.2.t - q.1.t :=
    (continuous_t.comp continuous_snd).sub (continuous_t.comp continuous_fst)
  exact (isClosed_le h1 h2).measurableSet

lemma finrank_eq : Module.finrank ℝ (Mink d) = d + 1 := by
  have : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]
  exact this

/-- The Lorentz factor of the momentum `p`. -/
noncomputable def lf (p : EuclideanSpace ℝ (Fin d)) : ℝ := √(1 + ‖p‖ ^ 2)

lemma lf_sq (p : EuclideanSpace ℝ (Fin d)) : lf p ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
lemma one_le_lf (p : EuclideanSpace ℝ (Fin d)) : 1 ≤ lf p := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖p‖])
lemma lf_neg (p : EuclideanSpace ℝ (Fin d)) : lf (-p) = lf p := by rw [lf, lf, norm_neg]
lemma norm_lt_lf (p : EuclideanSpace ℝ (Fin d)) : ‖p‖ < lf p := by
  have := lf_sq p; have := one_le_lf p; nlinarith [norm_nonneg p]

/-- The boost, as a linear map. -/
noncomputable def boostL (p : EuclideanSpace ℝ (Fin d)) : Mink d →ₗ[ℝ] Mink d where
  toFun z := (lf p * z.t + ⟪p, z.x⟫, z.x + (z.t + ⟪p, z.x⟫ / (lf p + 1)) • p)
  map_add' z z' := by
    apply Mink.ext
    · change lf p * (z.t + z'.t) + ⟪p, z.x + z'.x⟫ = (lf p * z.t + ⟪p, z.x⟫) + (lf p * z'.t + ⟪p, z'.x⟫)
      rw [inner_add_right]; ring
    · change (z.x + z'.x) + (z.t + z'.t + ⟪p, z.x + z'.x⟫ / (lf p + 1)) • p =
        (z.x + (z.t + ⟪p, z.x⟫ / (lf p + 1)) • p) + (z'.x + (z'.t + ⟪p, z'.x⟫ / (lf p + 1)) • p)
      rw [inner_add_right]; module
  map_smul' c z := by
    apply Mink.ext
    · change lf p * (c * z.t) + ⟪p, c • z.x⟫ = c * (lf p * z.t + ⟪p, z.x⟫)
      rw [inner_smul_right]; ring
    · change c • z.x + (c * z.t + ⟪p, c • z.x⟫ / (lf p + 1)) • p
        = c • (z.x + (z.t + ⟪p, z.x⟫ / (lf p + 1)) • p)
      rw [inner_smul_right]; module

lemma boostL_t (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) :
    (boostL p z).t = lf p * z.t + ⟪p, z.x⟫ := rfl
lemma boostL_x (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) :
    (boostL p z).x = z.x + (z.t + ⟪p, z.x⟫ / (lf p + 1)) • p := rfl

lemma boostL_neg (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) : boostL (-p) (boostL p z) = z := by
  have h1 := lf_sq p
  have h2 := one_le_lf p
  have h3 : lf p + 1 ≠ 0 := by linarith
  have h4 : ⟪p, p⟫ = lf p ^ 2 - 1 := by rw [real_inner_self_eq_norm_sq]; linarith
  apply Mink.ext
  · rw [boostL_t, boostL_t, boostL_x, lf_neg, inner_neg_left, inner_add_right, inner_smul_right, h4]
    field_simp; ring
  · rw [boostL_x, boostL_t, boostL_x, lf_neg, inner_neg_left, inner_add_right, inner_smul_right, h4,
      add_assoc, smul_neg, ← sub_eq_add_neg, ← sub_smul]
    have : z.t + ⟪p, z.x⟫ / (lf p + 1) - (lf p * z.t + ⟪p, z.x⟫ +
        -(⟪p, z.x⟫ + (z.t + ⟪p, z.x⟫ / (lf p + 1)) * (lf p ^ 2 - 1)) / (lf p + 1)) = 0 := by
      field_simp; ring
    rw [this, zero_smul, add_zero]

/-- The boost, as a linear equivalence. -/
noncomputable def boost (p : EuclideanSpace ℝ (Fin d)) : Mink d ≃ₗ[ℝ] Mink d :=
  LinearEquiv.ofLinearMap (boostL p) (boostL (-p))
    (LinearMap.ext fun z => by have := boostL_neg (-p) z; rwa [neg_neg] at this)
    (LinearMap.ext fun z => boostL_neg p z)

lemma boost_apply (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) : boost p z = boostL p z := rfl

/-- The boost preserves the quadratic form. -/
lemma boostL_form (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) :
    (boostL p z).t ^ 2 - ‖(boostL p z).x‖ ^ 2 = z.t ^ 2 - ‖z.x‖ ^ 2 := by
  have h1 := lf_sq p
  have h2 := one_le_lf p
  have h3 : lf p + 1 ≠ 0 := by linarith
  have h4 : ‖p‖ ^ 2 = lf p ^ 2 - 1 := by linarith
  rw [boostL_t, boostL_x, norm_add_sq_real, norm_smul, mul_pow, h4, inner_smul_right,
    real_inner_comm p z.x, Real.norm_eq_abs, sq_abs]
  field_simp; ring

lemma boostL_mono (p : EuclideanSpace ℝ (Fin d)) {z z' : Mink d} (h : z ≤ z') :
    boostL p z ≤ boostL p z' := by
  rw [le_def, ← t_sub, ← x_sub] at h
  rw [le_def, ← t_sub, ← x_sub, ← map_sub]
  set w := z' - z
  have h1 := boostL_form p w
  have h2 : 0 ≤ (boostL p w).t := by
    rw [boostL_t]
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm p w.x)
    have h4 := norm_lt_lf p
    nlinarith [norm_nonneg p, norm_nonneg w.x]
  refine abs_le_of_sq_le_sq' ?_ h2 |>.2
  nlinarith [norm_nonneg w.x]

/-- The boost is an automorphism of the causal order. -/
lemma boost_le_iff (p : EuclideanSpace ℝ (Fin d)) {z z' : Mink d} :
    boost p z ≤ boost p z' ↔ z ≤ z' := by
  refine ⟨fun h => ?_, fun h => boostL_mono p h⟩
  have := boostL_mono (-p) h
  rwa [boost_apply, boost_apply, boostL_neg, boostL_neg] at this

/-- Reflection of space. -/
noncomputable def refl : Mink d →ₗ[ℝ] Mink d where
  toFun z := (z.t, -z.x)
  map_add' z z' := Mink.ext rfl (neg_add _ _)
  map_smul' c z := Mink.ext rfl (smul_neg _ _).symm

/-- The boost preserves the volume. -/
lemma abs_det_boost (p : EuclideanSpace ℝ (Fin d)) : |LinearMap.det (boostL p)| = 1 := by
  have h1 : (refl ∘ₗ refl : Mink d →ₗ[ℝ] Mink d) = LinearMap.id :=
    LinearMap.ext fun z => Mink.ext rfl (neg_neg _)
  have h2 : boostL (-p) = refl ∘ₗ boostL p ∘ₗ refl := by
    refine LinearMap.ext fun z => Mink.ext ?_ ?_
    · change lf (-p) * z.t + ⟪-p, z.x⟫ = lf p * z.t + ⟪p, -z.x⟫
      rw [lf_neg, inner_neg_left, inner_neg_right]
    · change z.x + (z.t + ⟪-p, z.x⟫ / (lf (-p) + 1)) • (-p)
        = -(-z.x + (z.t + ⟪p, -z.x⟫ / (lf p + 1)) • p)
      rw [lf_neg, inner_neg_left, inner_neg_right]; module
  have h3 : boostL (-p) ∘ₗ boostL p = LinearMap.id := LinearMap.ext fun z => boostL_neg p z
  have h4 := congrArg LinearMap.det h3
  have h5 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_id] at h4 h5
  rw [h2, LinearMap.det_comp, LinearMap.det_comp] at h4
  have h6 : LinearMap.det (boostL p) ^ 2 = 1 := by
    calc _ = (LinearMap.det (refl : Mink d →ₗ[ℝ] Mink d) * LinearMap.det (refl : Mink d →ₗ[ℝ] Mink d))
          * LinearMap.det (boostL p) ^ 2 := by rw [h5, one_mul]
      _ = 1 := by rw [← h4]; ring
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h6, one_pow]

end Mink

end UniverseBirth
