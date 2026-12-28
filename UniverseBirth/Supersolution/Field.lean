/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.Divergence

/-!
# The field `ϱ Y_W` and its divergence

With `N = Φ - Φ_v`, `Q = N² - |G|² / g²` and `Θ = Φ² / Q`, the field `e^{-y} ϱ Y_W` is
`(N Θ, Θ G / g)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

/-- From `(v, x)` to `(η, x)`. -/
lemma dv_comp {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ → ℝ} {η g α : ℝ}
    {x G : EuclideanSpace ℝ (Fin d)} (hv : HasDerivAt v g η) (hf : HasFDerivAt f (dv α G) (v η, x)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => f (v q.1, q.2)) (dv (g * α) G) (η, x) := by
  have h1 := hv.hasFDerivAt.comp (η, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (η, x)))
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (v q.1, q.2)) _ (η, x) :=
    h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (η, x)))
  refine (HasFDerivAt.comp (η, x) (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) => (v q.1, q.2)) hf h2).congr_fderiv ?_
  ext w
  · simp; ring
  · simp

lemma dV_comp {f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {v : ℝ → ℝ} {η g : ℝ}
    {x α : EuclideanSpace ℝ (Fin d)} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hv : HasDerivAt v g η) (hf : HasFDerivAt f (dV α L) (v η, x)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => f (v q.1, q.2)) (dV (g • α) L) (η, x) := by
  have h1 := hv.hasFDerivAt.comp (η, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (η, x)))
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (v q.1, q.2)) _ (η, x) :=
    h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (η, x)))
  refine (HasFDerivAt.comp (η, x) (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) => (v q.1, q.2)) hf h2).congr_fderiv ?_
  ext w j
  · simp
  · simp

lemma dv_add {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {α β : ℝ} {G H : EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f (dv α G) q) (hg : HasFDerivAt g (dv β H) q) :
    HasFDerivAt (fun q => f q + g q) (dv (α + β) (G + H)) q :=
  (hf.add hg).congr_fderiv (by ext w <;> simp [inner_add_left])

lemma dv_sub {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {α β : ℝ} {G H : EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f (dv α G) q) (hg : HasFDerivAt g (dv β H) q) :
    HasFDerivAt (fun q => f q - g q) (dv (α - β) (G - H)) q :=
  (hf.sub hg).congr_fderiv (by ext w <;> simp [inner_sub_left])

lemma dv_inv {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} {G : EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f (dv α G) q) (h0 : f q ≠ 0) :
    HasFDerivAt (fun q => (f q)⁻¹) (dv (-α / f q ^ 2) ((-1 / f q ^ 2) • G)) q := by
  refine ((hasDerivAt_inv h0).comp_hasFDerivAt q hf).congr_fderiv ?_
  ext w
  · simp; ring
  · simp [real_inner_smul_left]; ring

lemma dv_norm_sq {f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α : EuclideanSpace ℝ (Fin d)} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f (dV α L) q) :
    HasFDerivAt (fun q => ‖f q‖ ^ 2) (dv (2 * ⟪f q, α⟫) ((2 : ℝ) • L.adjoint (f q))) q := by
  refine hf.norm_sq.congr_fderiv ?_
  ext w
  · simp
  · simp [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

lemma dV_smul {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ}
    {G β : EuclideanSpace ℝ (Fin d)} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f (dv α G) q) (hg : HasFDerivAt g (dV β L) q) :
    HasFDerivAt (fun q => f q • g q)
      (dV (α • g q + f q • β) (f q • L + (innerSL ℝ G).smulRight (g q))) q := by
  refine (hf.smul hg).congr_fderiv ?_
  ext w j
  · simp; ring
  · simp

lemma tr_smulRight (G H : EuclideanSpace ℝ (Fin d)) : tr ((innerSL ℝ G).smulRight H) = ⟪G, H⟫ := by
  rw [tr, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.inner_single_right]; ring

namespace Jet

/-- `N = Φ - Φ_v`. -/
noncomputable def N (F : Jet d) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := F.f v x - F.fv v x
/-- `Q = N² - ℓ² |G|²`. -/
noncomputable def Q (F : Jet d) (ℓ v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F.N v x ^ 2 - ℓ ^ 2 * ‖F.G v x‖ ^ 2
/-- `Θ = Φ² / Q`. -/
noncomputable def Θ (F : Jet d) (ℓ v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F.f v x ^ 2 * (F.Q ℓ v x)⁻¹

/-- Derivative of `Q` in time. -/
noncomputable def Qη (F : Jet d) (g ℓ ℓ' v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * F.N v x * (g * (F.fv v x - F.fvv v x)) - (2 * ℓ * ℓ' * ‖F.G v x‖ ^ 2 +
    ℓ ^ 2 * (2 * (g * ⟪F.G v x, F.Gv v x⟫)))
/-- Derivative of `Q` in space. -/
noncomputable def Qx (F : Jet d) (ℓ v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * F.N v x) • (F.G v x - F.Gv v x) - (2 * ℓ ^ 2) • (F.L v x).adjoint (F.G v x)

/-- **The derivatives of the field.** -/
lemma field_deriv {F : Jet d} {v₁ s₀ s₁ K δ : ℝ} (hF : F.Good v₁ s₀ s₁ K δ) {v ℓ : ℝ → ℝ} {η g ℓ' : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (hv : HasDerivAt v g η) (hℓ : HasDerivAt ℓ ℓ' η) (hη : v η < v₁)
    (hQ : F.Q (ℓ η) (v η) x ≠ 0) :
    ∃ (G₀ a₁ : EuclideanSpace ℝ (Fin d)) (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => F.N (v q.1) q.2 * F.Θ (ℓ q.1) (v q.1) q.2)
      (dv (g * (F.fv (v η) x - F.fvv (v η) x) * F.Θ (ℓ η) (v η) x + F.N (v η) x *
        (2 * F.f (v η) x * (g * F.fv (v η) x) * (F.Q (ℓ η) (v η) x)⁻¹ +
          F.f (v η) x ^ 2 * (-(F.Qη g (ℓ η) ℓ' (v η) x) / F.Q (ℓ η) (v η) x ^ 2))) G₀) (η, x) ∧
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        (ℓ q.1 * F.Θ (ℓ q.1) (v q.1) q.2) • F.G (v q.1) q.2) (dV a₁ L₁) (η, x) ∧
    tr L₁ = ℓ η * (F.Θ (ℓ η) (v η) x * tr (F.L (v η) x) +
      (2 * F.f (v η) x * ‖F.G (v η) x‖ ^ 2 * (F.Q (ℓ η) (v η) x)⁻¹ -
        F.f (v η) x ^ 2 * ⟪F.Qx (ℓ η) (v η) x, F.G (v η) x⟫ / F.Q (ℓ η) (v η) x ^ 2)) := by
  have hf := dv_comp hv (hF.df _ hη x)
  have hfv := dv_comp hv (hF.dfv _ hη x)
  have hG := dV_comp hv (hF.dG _ hη x)
  have hl : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => ℓ q.1) (dv ℓ' 0) (η, x) := by
    refine (hℓ.hasFDerivAt.comp (η, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (η, x)))).congr_fderiv ?_
    ext w <;> simp
  have hN := dv_sub hf hfv
  have hNN := dv_mul hN hN
  have hll := dv_mul hl hl
  have hGG := dv_norm_sq hG
  have hQ1 := dv_sub hNN (dv_mul hll hGG)
  have eQ : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), F.Q (ℓ q.1) (v q.1) q.2 =
      (F.f (v q.1) q.2 - F.fv (v q.1) q.2) * (F.f (v q.1) q.2 - F.fv (v q.1) q.2) -
        ℓ q.1 * ℓ q.1 * ‖F.G (v q.1) q.2‖ ^ 2 := fun q => by simp only [Q, N]; ring
  have hQ2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => F.Q (ℓ q.1) (v q.1) q.2)
      (dv (F.Qη g (ℓ η) ℓ' (v η) x) (F.Qx (ℓ η) (v η) x)) (η, x) := by
    have e : (fun q : ℝ × EuclideanSpace ℝ (Fin d) => F.Q (ℓ q.1) (v q.1) q.2) = _ := funext eQ
    rw [e]
    refine hQ1.congr_fderiv ?_
    congr 1
    · simp only [Qη, N, inner_smul_right]; ring
    · ext i; simp [Qx, N]; ring
  have hΘ := dv_mul (dv_mul hf hf) (dv_inv hQ2 hQ)
  have eΘ : (fun q : ℝ × EuclideanSpace ℝ (Fin d) => F.Θ (ℓ q.1) (v q.1) q.2) =
      fun q => F.f (v q.1) q.2 * F.f (v q.1) q.2 * (F.Q (ℓ q.1) (v q.1) q.2)⁻¹ := by
    funext q; rw [Θ, sq]
  have hΘ' := hΘ.congr_of_eventuallyEq
    (f₁ := fun q : ℝ × EuclideanSpace ℝ (Fin d) => F.Θ (ℓ q.1) (v q.1) q.2)
    (Filter.Eventually.of_forall fun q => congrFun eΘ q)
  have h1 := dv_mul hN hΘ'
  have h2 := dV_smul (dv_mul hl hΘ') hG
  have h3 := h1.congr_fderiv (congrArg (fun a => dv a _) (show _ = g * (F.fv (v η) x - F.fvv (v η) x) *
    F.Θ (ℓ η) (v η) x + F.N (v η) x *
        (2 * F.f (v η) x * (g * F.fv (v η) x) * (F.Q (ℓ η) (v η) x)⁻¹ +
          F.f (v η) x ^ 2 * (-(F.Qη g (ℓ η) ℓ' (v η) x) / F.Q (ℓ η) (v η) x ^ 2)) by
      simp only [N]; ring))
  refine ⟨_, _, _, h3, h2, ?_⟩
  rw [tr_add, tr_smul, tr_smulRight]
  simp only [smul_add, smul_zero, inner_add_left, real_inner_smul_left, inner_zero_left,
    real_inner_self_eq_norm_sq]
  ring

end Jet

end UniverseBirth
