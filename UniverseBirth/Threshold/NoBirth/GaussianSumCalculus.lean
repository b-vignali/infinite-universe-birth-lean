/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.BarrierOutline
public import UniverseBirth.Threshold.NoBirth.HeatEquation

/-!
# Calculus of the sums of Gaussian functions

`mix t₀ N` is jointly smooth for `t > -t₀` and solves `∂_t u = Δ u`. As the derivatives in time and in space
commute, `∂_t ∇u = ∇Δu` and `∂_t Δu = Δ²u`. The norms are those of the iterated derivatives, up to one
factor `d` for each trace.
-/

@[expose] public section

open Finset InnerProductSpace Laplacian
open scoped RealInnerProductSpace

namespace UniverseBirth.JMix

open Mix

section general

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth functions of `(t, x)` for `t > -t₀`. -/
def Sm (t₀ : ℝ) (F : ℝ × E → V) : Prop := ∀ p : ℝ × E, 0 < p.1 + t₀ → ∀ n : ℕ, ContDiffAt ℝ n F p

/-- The derivative in space. -/
noncomputable def dx (F : ℝ × E → V) (p : ℝ × E) : E →L[ℝ] V := fderiv ℝ (fun y => F (p.1, y)) p.2

lemma Sm.dx {t₀ : ℝ} {F : ℝ × E → V} (hF : Sm t₀ F) : Sm t₀ (dx F) := by
  intro p hp n
  have h1 : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry fun (q : ℝ × E) (y : E) => F (q.1, y)) (p, p.2) :=
    ContDiffAt.comp (p, p.2) (g := F) (f := fun z : (ℝ × E) × E => (z.1.1, z.2)) (hF p hp (n + 1))
      ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (m := (n : WithTop ℕ∞)) h1 contDiffAt_snd (by norm_cast)

lemma Sm.differentiableAt {t₀ : ℝ} {F : ℝ × E → V} (hF : Sm t₀ F) {p : ℝ × E} (hp : 0 < p.1 + t₀) :
    DifferentiableAt ℝ F p := (hF p hp 1).differentiableAt (by norm_num)

lemma hasDerivAt_left (t : ℝ) (x : E) : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

lemma hasFDerivAt_right (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := hasFDerivAt_prodMk_right t x

/-- The space derivative is a partial derivative. -/
lemma dx_eq {F : ℝ × E → V} {p : ℝ × E} (hF : DifferentiableAt ℝ F p) :
    dx F p = (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  (HasFDerivAt.comp p.2 (f := fun y => (p.1, y)) hF.hasFDerivAt (hasFDerivAt_right p.1 p.2)).fderiv

/-- The derivative in `(t, x)` from the two partial derivatives. -/
lemma hasFDerivAt_of_partial {F : ℝ × E → V} {t : ℝ} {x : E} (hF : DifferentiableAt ℝ F (t, x)) {a : V}
    (ha : HasDerivAt (fun s => F (s, x)) a t) :
    HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ E).smulRight a
      + (dx F (t, x)).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) := by
  have h1 : a = fderiv ℝ F (t, x) (1, 0) :=
    ha.unique (HasFDerivAt.comp_hasDerivAt t (f := fun s => (s, x)) hF.hasFDerivAt (hasDerivAt_left t x))
  refine hF.hasFDerivAt.congr_fderiv ?_
  rw [dx_eq hF, h1]
  have h0 : fderiv ℝ F (t, x) (0, 0) = 0 := map_zero _
  ext <;> simp [h0]

/-- **The derivatives in time and in space commute.** -/
lemma hasDerivAt_dx {t₀ : ℝ} {F Ft : ℝ × E → V} (hF : Sm t₀ F)
    (hFt : ∀ s y, 0 < s + t₀ → HasDerivAt (fun s => F (s, y)) (Ft (s, y)) s) {t : ℝ} (ht : 0 < t + t₀)
    (x : E) : HasDerivAt (fun s => dx F (s, x)) (dx Ft (t, x)) t := by
  let p : ℝ × E := (t, x)
  have h2 : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF p ht 2).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ F p := (hF p ht 2).isSymmSndFDerivAt (by simp)
  have e : (fun s => dx F (s, x)) =ᶠ[nhds t]
      fun s => (fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    filter_upwards [Ioi_mem_nhds (show -t₀ < t by linarith)] with s hs
    exact dx_eq (hF.differentiableAt (p := (s, x)) (by have := Set.mem_Ioi.1 hs; simp only; linarith))
  have h3 : HasDerivAt (fun s => fderiv ℝ F (s, x)) (fderiv ℝ (fderiv ℝ F) p (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun s => (s, x)) h2.hasFDerivAt (hasDerivAt_left t x)
  have h4 := (((ContinuousLinearMap.compL ℝ E (ℝ × E) V).flip
    (ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt).comp_hasDerivAt t h3
  refine (HasDerivAt.congr_of_eventuallyEq h4 e).congr_deriv ?_
  have h5 : (fun y => Ft (t, y)) = fun y => fderiv ℝ F (t, y) (1, 0) := funext fun y =>
    (hFt t y ht).unique (HasFDerivAt.comp_hasDerivAt t (f := fun s => (s, y))
      (hF.differentiableAt (p := (t, y)) ht).hasFDerivAt (hasDerivAt_left t y))
  have h6 : HasFDerivAt (fun y => fderiv ℝ F (t, y))
      ((fderiv ℝ (fderiv ℝ F) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    HasFDerivAt.comp x (f := fun y => (t, y)) h2.hasFDerivAt (hasFDerivAt_right t x)
  have h7 := h6.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) x)
  change _ = fderiv ℝ (fun y => Ft (t, y)) x
  rw [h5, h7.fderiv]
  ext v
  simpa using hs (1, 0) (0, v)

lemma Sm.eval {t₀ : ℝ} {F : ℝ × E → E →L[ℝ] V} (hF : Sm t₀ F) (v : E) : Sm t₀ fun p => F p v :=
  fun p hp n => (hF p hp n).clm_apply contDiffAt_const

lemma hasDerivAt_eval {f : ℝ → E →L[ℝ] V} {f' : E →L[ℝ] V} {t : ℝ} (hf : HasDerivAt f f' t) (v : E) :
    HasDerivAt (fun s => f s v) (f' v) t :=
  (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt t hf

lemma norm_iteratedFDeriv_eval {f : E → E →L[ℝ] V} {x : E} {i : ℕ} (hf : ContDiffAt ℝ i f x) {v : E}
    (hv : ‖v‖ = 1) : ‖iteratedFDeriv ℝ i (fun y => f y v) x‖ ≤ ‖iteratedFDeriv ℝ i f x‖ := by
  have h1 : ‖ContinuousLinearMap.apply ℝ V v‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
      have := φ.le_opNorm v
      rw [hv] at this
      rw [one_mul]; simpa using this
  exact ((ContinuousLinearMap.apply ℝ V v).norm_iteratedFDeriv_comp_left hf le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) h1)

end general

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The basis vectors. -/
noncomputable abbrev e (i : Fin d) : 𝔼 := EuclideanSpace.single i 1

lemma norm_e (i : Fin d) : ‖(e i : 𝔼)‖ = 1 := by simp [e]

/-- The vector of a linear form. -/
noncomputable def R : (𝔼 →L[ℝ] ℝ) →L[ℝ] 𝔼 :=
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (e i)).smulRight (e i)

lemma R_apply (φ : 𝔼 →L[ℝ] ℝ) (i : Fin d) : R φ i = φ (e i) := by
  simp [R, e, Finset.sum_apply, Pi.single_apply]

lemma inner_R (φ : 𝔼 →L[ℝ] ℝ) (v : 𝔼) : ⟪R φ, v⟫ = φ v := by
  have hv : v = ∑ i, v i • (e i : 𝔼) := by
    ext j; simp [e, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [R_apply, map_smul]; simp

lemma norm_R_le (φ : 𝔼 →L[ℝ] ℝ) : ‖R φ‖ ≤ ‖φ‖ := by
  rcases (norm_nonneg (R φ)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · have h1 : ‖R φ‖ * ‖R φ‖ ≤ ‖φ‖ * ‖R φ‖ := by
      rw [← real_inner_self_eq_norm_mul_norm, inner_R]
      exact (le_abs_self _).trans (φ.le_opNorm _)
    exact le_of_mul_le_mul_right h1 h

/-- The Laplacian in space, as a function of `(t, x)`. -/
noncomputable def lap (F : ℝ × 𝔼 → ℝ) (p : ℝ × 𝔼) : ℝ := ∑ i, dx (dx F) p (e i) (e i)

lemma lap_eq (F : ℝ × 𝔼 → ℝ) (t : ℝ) (x : 𝔼) : lap F (t, x) = (Δ (fun y => F (t, y))) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ), lap]
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [EuclideanSpace.basisFun_apply]
  rfl

lemma Sm.lap {t₀ : ℝ} {F : ℝ × 𝔼 → ℝ} (hF : Sm t₀ F) : Sm t₀ (lap F) := fun p hp n =>
  ContDiffAt.sum fun i _ => (hF.dx.dx.eval (e i)).eval (e i) p hp n

/-- A solution of the heat equation: the Laplacian is one too. -/
lemma hasDerivAt_lap {t₀ : ℝ} {F : ℝ × 𝔼 → ℝ} (hF : Sm t₀ F)
    (hh : ∀ s y, 0 < s + t₀ → HasDerivAt (fun s => F (s, y)) (lap F (s, y)) s) {t : ℝ} (ht : 0 < t + t₀)
    (x : 𝔼) : HasDerivAt (fun s => lap F (s, x)) (lap (lap F) (t, x)) t := by
  have h := hasDerivAt_dx (Ft := dx (lap F)) hF.dx (fun _ y hs => hasDerivAt_dx hF hh hs y) ht x
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_eval (hasDerivAt_eval h (e i)) (e i)

/-- One trace costs a factor `d`. -/
lemma norm_iteratedFDeriv_lap {t₀ : ℝ} {F : ℝ × 𝔼 → ℝ} (hF : Sm t₀ F) {t : ℝ} (ht : 0 < t + t₀) (x : 𝔼)
    (i : ℕ) : ‖iteratedFDeriv ℝ i (fun y => lap F (t, y)) x‖
      ≤ d * ‖iteratedFDeriv ℝ (i + 2) (fun y => F (t, y)) x‖ := by
  have hy : ContDiffAt ℝ i (fun y : 𝔼 => (t, y)) x := contDiffAt_const.prodMk contDiffAt_id
  have h1 : ContDiffAt ℝ i (fun y => dx (dx F) (t, y)) x := ContDiffAt.comp x (hF.dx.dx (t, x) ht i) hy
  have h2 : ∀ j, ContDiffAt ℝ i (fun y => dx (dx F) (t, y) (e j)) x := fun j =>
    h1.clm_apply contDiffAt_const
  have h3 : ∀ j, ContDiffAt ℝ i (fun y => dx (dx F) (t, y) (e j) (e j)) x := fun j =>
    (h2 j).clm_apply contDiffAt_const
  have h4 : ‖iteratedFDeriv ℝ i (fun y => dx (dx F) (t, y)) x‖
      = ‖iteratedFDeriv ℝ (i + 2) (fun y => F (t, y)) x‖ := by
    rw [show i + 2 = i + 1 + 1 by ring, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
    rfl
  unfold lap
  rw [iteratedFDeriv_fun_sum_apply fun j _ => h3 j]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j : Fin d, ‖iteratedFDeriv ℝ (i + 2) (fun y => F (t, y)) x‖ :=
        sum_le_sum fun j _ => ((norm_iteratedFDeriv_eval (h2 j) (norm_e j)).trans
          (norm_iteratedFDeriv_eval h1 (norm_e j))).trans h4.le
    _ = _ := by simp

/-- **Calculus of the sums of Gaussian functions.** -/
theorem mixJet (d : ℕ) : MixJet d := by
  intro t₀ N h0
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => mix t₀ N p.1 p.2
  have hF : Sm t₀ F := fun p hp n => contDiffAt_mix_uncurry h0 N hp
  have hh : ∀ s y, 0 < s + t₀ → HasDerivAt (fun s => F (s, y)) (lap F (s, y)) s := fun s y hs => by
    rw [lap_eq]; exact hasDerivAt_mix h0 hs N y
  refine ⟨fun t x => R (dx F (t, x)), fun t x => R (dx (lap F) (t, x)),
    fun t x => R.comp (dx (dx F) (t, x)), fun t x => lap F (t, x), fun t x => lap (lap F) (t, x),
    fun t x ht => ?_⟩
  have ht : 0 < t + t₀ := by linarith
  have hdv : ∀ (a : ℝ) (φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      (ContinuousLinearMap.fst ℝ ℝ _).smulRight a + φ.comp (ContinuousLinearMap.snd ℝ ℝ _) = dv a (R φ) := by
    intro a φ
    ext z <;> simp [inner_R]
  refine ⟨?_, ?_, ?_, sum_congr rfl fun i _ => R_apply _ i, ?_, ?_, ?_, ?_⟩
  · rw [← hdv]
    exact hasFDerivAt_of_partial (hF.differentiableAt (p := (t, x)) ht) (hh t x ht)
  · have h := R.hasFDerivAt.comp (t, x) (hasFDerivAt_of_partial (hF.dx.differentiableAt (p := (t, x)) ht)
      (hasDerivAt_dx hF hh ht x))
    refine h.congr_fderiv ?_
    ext z <;> simp
  · rw [← hdv]
    exact hasFDerivAt_of_partial (hF.lap.differentiableAt (p := (t, x)) ht) (hasDerivAt_lap hF hh ht x)
  · refine (norm_R_le _).trans (le_of_eq ?_)
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]; rfl
  · refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (dx (dx F) (t, x))) fun v =>
      (norm_R_le _).trans ((dx (dx F) (t, x)).le_opNorm v)) (le_of_eq ?_)
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]; rfl
  · refine (norm_R_le _).trans (le_trans (le_of_eq ?_) (norm_iteratedFDeriv_lap hF ht x 1))
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]; rfl
  · have h1 := norm_iteratedFDeriv_lap hF.lap ht x 0
    rw [norm_iteratedFDeriv_zero] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_lap hF ht x 2)
      (Nat.cast_nonneg d)).trans (le_of_eq ?_))
    rw [sq, mul_assoc]

end UniverseBirth.JMix
