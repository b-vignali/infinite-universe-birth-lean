/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.Minkowski

/-!
# Supersolutions, as a convex cone

A ceiling at the level `v` is `e^{v - y} / Φ(v, x)`. The conditions on `Φ` are stable under
addition and multiplication by a positive number, so it is enough to check them on simple
functions: a constant, a slowly decaying kernel, a wall.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

/-- A function of `(v, x)` with its derivatives, and its gain `S`. -/
structure Jet (d : ℕ) where
  f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  fv : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  fvv : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  Gv : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  S : ℝ → EuclideanSpace ℝ (Fin d) → ℝ

/-- The trace. -/
noncomputable def tr (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, L (EuclideanSpace.single i 1) i

/-- The derivative in `(v, x)` of a number. -/
noncomputable def dv (a : ℝ) (G : EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ _ + (innerSL ℝ G).comp (ContinuousLinearMap.snd ℝ ℝ _)

/-- The derivative in `(v, x)` of a vector. -/
noncomputable def dV (a : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ ℝ _).smulRight a + L.comp (ContinuousLinearMap.snd ℝ ℝ _)

@[simp] lemma dv_apply (a : ℝ) (G : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    dv a G z = a * z.1 + ⟪G, z.2⟫ := by simp [dv]

@[simp] lemma dV_apply (a : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : dV a L z = z.1 • a + L z.2 := by simp [dV]

lemma tr_add (L L' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    tr (L + L') = tr L + tr L' := by simp [tr, Finset.sum_add_distrib]

lemma tr_smul (c : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    tr (c • L) = c * tr L := by simp [tr, Finset.mul_sum]

namespace Jet

/-- The conditions, at the levels below `v₁`, for diffusion constants between `s₀` and `s₁`. -/
structure Good (F : Jet d) (v₁ s₀ s₁ K δ : ℝ) : Prop where
  df : ∀ v < v₁, ∀ x, HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.f z.1 z.2)
    (dv (F.fv v x) (F.G v x)) (v, x)
  dfv : ∀ v < v₁, ∀ x, HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.fv z.1 z.2)
    (dv (F.fvv v x) (F.Gv v x)) (v, x)
  dG : ∀ v < v₁, ∀ x, HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.G z.1 z.2)
    (dV (F.Gv v x) (F.L v x)) (v, x)
  f_nonneg : ∀ v < v₁, ∀ x, 0 ≤ F.f v x
  S_nonneg : ∀ v < v₁, ∀ x, 0 ≤ F.S v x
  gain : ∀ v < v₁, ∀ x, ∀ s ∈ Icc s₀ s₁, F.fv v x + s * tr (F.L v x) ≤ -F.S v x
  hfv : ∀ v < v₁, ∀ x, |F.fv v x| ≤ K * F.S v x
  hG : ∀ v < v₁, ∀ x, ‖F.G v x‖ ^ 2 ≤ δ * F.S v x * F.f v x
  hfvv : ∀ v < v₁, ∀ x, |F.fvv v x| ≤ δ * F.S v x
  hL : ∀ v < v₁, ∀ x, ‖F.L v x‖ ≤ K * F.S v x
  hGv : ∀ v < v₁, ∀ x, ‖F.Gv v x‖ ^ 2 ≤ δ * F.S v x * F.f v x
  hS : ∀ v < v₁, ∀ x, F.S v x ≤ δ * F.f v x

instance : Zero (Jet d) := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add (Jet d) :=
  ⟨fun F H => ⟨F.f + H.f, F.fv + H.fv, F.fvv + H.fvv, F.G + H.G, F.Gv + H.Gv, F.L + H.L, F.S + H.S⟩⟩
noncomputable instance : SMul ℝ (Jet d) :=
  ⟨fun c F => ⟨c • F.f, c • F.fv, c • F.fvv, c • F.G, c • F.Gv, c • F.L, c • F.S⟩⟩

lemma smul_f (c : ℝ) (F : Jet d) (v : ℝ) (x) : (c • F).f v x = c * F.f v x := rfl
variable {F H : Jet d} {v₁ s₀ s₁ K δ : ℝ}

/-- Cauchy–Schwarz. -/
lemma sq_add_le {E : Type*} [SeminormedAddCommGroup E] {a b : E} {δ s f s' f' : ℝ} (hδ : 0 ≤ δ)
    (hs : 0 ≤ s) (hf : 0 ≤ f) (hs' : 0 ≤ s') (hf' : 0 ≤ f') (h : ‖a‖ ^ 2 ≤ δ * s * f)
    (h' : ‖b‖ ^ 2 ≤ δ * s' * f') : ‖a + b‖ ^ 2 ≤ δ * (s + s') * (f + f') := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by gcongr; exact norm_add_le _ _
  have h2 : 2 * (‖a‖ * ‖b‖) ≤ δ * s * f' + δ * s' * f := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h3 : (‖a‖ * ‖b‖) ^ 2 ≤ (δ * s * f) * (δ * s' * f') := by
      rw [mul_pow]; exact mul_le_mul h h' (by positivity) (by positivity)
    nlinarith [sq_nonneg (δ * s * f' - δ * s' * f)]
  nlinarith

lemma good_zero : (0 : Jet d).Good v₁ s₀ s₁ K δ := by
  have e1 : dv (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext <;> simp [dv]
  have e2 : dV (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by ext <;> simp [dV]
  have e3 : tr (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := by simp [tr]
  refine ⟨fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => le_rfl, fun v _ x => le_rfl,
    fun v _ x s _ => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_, fun v _ x => ?_,
    fun v _ x => ?_, fun v _ x => ?_⟩
  · change HasFDerivAt (fun _ => (0 : ℝ)) (dv 0 0) _; rw [e1]; exact hasFDerivAt_const _ _
  · change HasFDerivAt (fun _ => (0 : ℝ)) (dv 0 0) _; rw [e1]; exact hasFDerivAt_const _ _
  · change HasFDerivAt (fun _ => (0 : EuclideanSpace ℝ (Fin d))) (dV 0 0) _
    rw [e2]; exact hasFDerivAt_const _ _
  · change (0 : ℝ) + s * tr 0 ≤ -0; rw [e3]; simp
  · change |(0 : ℝ)| ≤ K * 0; simp
  · change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ δ * 0 * 0; simp
  · change |(0 : ℝ)| ≤ δ * 0; simp
  · change ‖(0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ K * 0; simp
  · change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ δ * 0 * 0; simp
  · change (0 : ℝ) ≤ δ * 0; simp

lemma Good.add (hδ : 0 ≤ δ) (hF : F.Good v₁ s₀ s₁ K δ) (hH : H.Good v₁ s₀ s₁ K δ) :
    (F + H).Good v₁ s₀ s₁ K δ := by
  have e1 : ∀ a b (G G' : EuclideanSpace ℝ (Fin d)), dv (a + b) (G + G') = dv a G + dv b G' :=
    fun a b G G' => by ext z <;> simp [inner_add_left]
  have e2 : ∀ a b (L L' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      dV (a + b) (L + L') = dV a L + dV b L' := fun a b L L' => by ext z <;> simp
  refine ⟨fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_,
    fun v hv x s hs => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_,
    fun v hv x => ?_, fun v hv x => ?_⟩
  · exact ((hF.df v hv x).add (hH.df v hv x)).congr_fderiv (e1 _ _ _ _).symm
  · exact ((hF.dfv v hv x).add (hH.dfv v hv x)).congr_fderiv (e1 _ _ _ _).symm
  · exact ((hF.dG v hv x).add (hH.dG v hv x)).congr_fderiv (e2 _ _ _ _).symm
  · exact add_nonneg (hF.f_nonneg v hv x) (hH.f_nonneg v hv x)
  · exact add_nonneg (hF.S_nonneg v hv x) (hH.S_nonneg v hv x)
  · change (F.fv v x + H.fv v x) + s * tr (F.L v x + H.L v x) ≤ -(F.S v x + H.S v x)
    rw [tr_add]; have := hF.gain v hv x s hs; have := hH.gain v hv x s hs; linarith
  · change |F.fv v x + H.fv v x| ≤ K * (F.S v x + H.S v x)
    have := abs_add_le (F.fv v x) (H.fv v x); have := hF.hfv v hv x; have := hH.hfv v hv x; linarith
  · exact sq_add_le hδ (hF.S_nonneg v hv x) (hF.f_nonneg v hv x) (hH.S_nonneg v hv x)
      (hH.f_nonneg v hv x) (hF.hG v hv x) (hH.hG v hv x)
  · change |F.fvv v x + H.fvv v x| ≤ δ * (F.S v x + H.S v x)
    have := abs_add_le (F.fvv v x) (H.fvv v x); have := hF.hfvv v hv x; have := hH.hfvv v hv x
    linarith
  · change ‖F.L v x + H.L v x‖ ≤ K * (F.S v x + H.S v x)
    have := norm_add_le (F.L v x) (H.L v x); have := hF.hL v hv x; have := hH.hL v hv x; linarith
  · exact sq_add_le hδ (hF.S_nonneg v hv x) (hF.f_nonneg v hv x) (hH.S_nonneg v hv x)
      (hH.f_nonneg v hv x) (hF.hGv v hv x) (hH.hGv v hv x)
  · change F.S v x + H.S v x ≤ δ * (F.f v x + H.f v x)
    have := hF.hS v hv x; have := hH.hS v hv x; linarith

lemma Good.smul (hF : F.Good v₁ s₀ s₁ K δ) {c : ℝ} (hc : 0 ≤ c) : (c • F).Good v₁ s₀ s₁ K δ := by
  have e1 : ∀ a (G : EuclideanSpace ℝ (Fin d)), dv (c * a) (c • G) = c • dv a G :=
    fun a G => by ext z <;> simp [real_inner_smul_left]
  have e2 : ∀ a (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      dV (c • a) (c • L) = c • dV a L := fun a L => by ext z <;> simp
  refine ⟨fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_,
    fun v hv x s hs => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_,
    fun v hv x => ?_, fun v hv x => ?_⟩
  · exact ((hF.df v hv x).const_smul c).congr_fderiv (e1 _ _).symm
  · exact ((hF.dfv v hv x).const_smul c).congr_fderiv (e1 _ _).symm
  · exact ((hF.dG v hv x).const_smul c).congr_fderiv (e2 _ _).symm
  · exact mul_nonneg hc (hF.f_nonneg v hv x)
  · exact mul_nonneg hc (hF.S_nonneg v hv x)
  · change c * F.fv v x + s * tr (c • F.L v x) ≤ -(c * F.S v x)
    rw [tr_smul]; have := mul_le_mul_of_nonneg_left (hF.gain v hv x s hs) hc; linarith
  · change |c * F.fv v x| ≤ K * (c * F.S v x)
    rw [abs_mul, abs_of_nonneg hc]
    have := mul_le_mul_of_nonneg_left (hF.hfv v hv x) hc; linarith
  · change ‖c • F.G v x‖ ^ 2 ≤ δ * (c * F.S v x) * (c * F.f v x)
    rw [norm_smul, Real.norm_of_nonneg hc, mul_pow]
    have := mul_le_mul_of_nonneg_left (hF.hG v hv x) (sq_nonneg c); linarith
  · change |c * F.fvv v x| ≤ δ * (c * F.S v x)
    rw [abs_mul, abs_of_nonneg hc]
    have := mul_le_mul_of_nonneg_left (hF.hfvv v hv x) hc; linarith
  · change ‖c • F.L v x‖ ≤ K * (c * F.S v x)
    rw [norm_smul, Real.norm_of_nonneg hc]
    have := mul_le_mul_of_nonneg_left (hF.hL v hv x) hc; linarith
  · change ‖c • F.Gv v x‖ ^ 2 ≤ δ * (c * F.S v x) * (c * F.f v x)
    rw [norm_smul, Real.norm_of_nonneg hc, mul_pow]
    have := mul_le_mul_of_nonneg_left (hF.hGv v hv x) (sq_nonneg c); linarith
  · change c * F.S v x ≤ δ * (c * F.f v x)
    have := mul_le_mul_of_nonneg_left (hF.hS v hv x) hc; linarith

/-- A finite sum. -/
noncomputable def sum {ι : Type*} (s : List ι) (F : ι → Jet d) : Jet d := (s.map F).foldr (· + ·) 0

lemma good_sum {ι : Type*} (s : List ι) (F : ι → Jet d) (hδ : 0 ≤ δ)
    (h : ∀ i ∈ s, (F i).Good v₁ s₀ s₁ K δ) : (sum s F).Good v₁ s₀ s₁ K δ := by
  induction s with
  | nil => exact good_zero
  | cons i s ih =>
    exact (h i List.mem_cons_self).add hδ (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma sum_f {ι : Type*} (s : List ι) (F : ι → Jet d) (v : ℝ) (x) :
    (sum s F).f v x = (s.map fun i => (F i).f v x).sum := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

end Jet

end UniverseBirth
