/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.FieldDivergence

/-!
# Supersolutions with errors of the second order

`Jet.Good` asks for `|G|² ≤ δ S Φ`, where `S` is the gain. This is too strong for sums of Gaussian functions.
Here `M` bounds the derivatives of the first order, and the gain is of the size `M² / Φ`. The terms of
the first order cancel in the divergence of the field. All the conditions are stable under sums.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

namespace Jet

/-- The conditions, on a set `P` of pairs `(v, x)`, for the diffusion constant `l v`, at most `q`. Here
`ω` bounds the relative variation of `ℓ`. -/
structure Fine (F : Jet d) (M : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (P : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (q : ℝ) (l : ℝ → ℝ) (ω δ : ℝ) : Prop where
  df : ∀ v x, (v, x) ∈ P → HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.f z.1 z.2)
    (dv (F.fv v x) (F.G v x)) (v, x)
  dfv : ∀ v x, (v, x) ∈ P → HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.fv z.1 z.2)
    (dv (F.fvv v x) (F.Gv v x)) (v, x)
  dG : ∀ v x, (v, x) ∈ P → HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.G z.1 z.2)
    (dV (F.Gv v x) (F.L v x)) (v, x)
  f_nonneg : ∀ v x, (v, x) ∈ P → 0 ≤ F.f v x
  S_nonneg : ∀ v x, (v, x) ∈ P → 0 ≤ F.S v x
  M_nonneg : ∀ v x, (v, x) ∈ P → 0 ≤ M v x
  gain : ∀ v x, (v, x) ∈ P → F.fv v x + l v * tr (F.L v x) ≤ -(100 * q ^ 2 * (1 + d) * F.S v x)
  hfv : ∀ v x, (v, x) ∈ P → |F.fv v x| ≤ M v x
  hG : ∀ v x, (v, x) ∈ P → ‖F.G v x‖ ^ 2 ≤ 1 * M v x * F.f v x
  hfvv : ∀ v x, (v, x) ∈ P → |F.fvv v x| ≤ F.S v x
  hL : ∀ v x, (v, x) ∈ P → ‖F.L v x‖ ≤ M v x
  hGv : ∀ v x, (v, x) ∈ P → ‖F.Gv v x‖ ^ 2 ≤ 1 * M v x * F.S v x
  hM : ∀ v x, (v, x) ∈ P → ‖M v x‖ ^ 2 ≤ 1 * F.S v x * F.f v x
  hω : ∀ v x, (v, x) ∈ P → ω * M v x ≤ F.S v x
  hS : ∀ v x, (v, x) ∈ P → F.S v x ≤ δ * F.f v x

variable {F H : Jet d} {M M' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {P : Set (ℝ × EuclideanSpace ℝ (Fin d))} {q : ℝ} {l : ℝ → ℝ} {ω δ : ℝ}

lemma Fine.mono (hF : F.Fine M P q l ω δ) {P' : Set (ℝ × EuclideanSpace ℝ (Fin d))} (h : P' ⊆ P) :
    F.Fine M P' q l ω δ :=
  ⟨fun v x hv => hF.df v x (h hv), fun v x hv => hF.dfv v x (h hv), fun v x hv => hF.dG v x (h hv),
    fun v x hv => hF.f_nonneg v x (h hv), fun v x hv => hF.S_nonneg v x (h hv),
    fun v x hv => hF.M_nonneg v x (h hv), fun v x hv => hF.gain v x (h hv), fun v x hv => hF.hfv v x (h hv),
    fun v x hv => hF.hG v x (h hv), fun v x hv => hF.hfvv v x (h hv), fun v x hv => hF.hL v x (h hv),
    fun v x hv => hF.hGv v x (h hv), fun v x hv => hF.hM v x (h hv), fun v x hv => hF.hω v x (h hv),
    fun v x hv => hF.hS v x (h hv)⟩

lemma fine_zero : (0 : Jet d).Fine (fun _ _ => 0) P q l ω δ := by
  have e1 : dv (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext <;> simp [dv]
  have e2 : dV (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by ext <;> simp [dV]
  have e3 : tr (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := by simp [tr]
  refine ⟨fun v x _ => ?_, fun v x _ => ?_, fun v x _ => ?_, fun v x _ => le_rfl, fun v x _ => le_rfl,
    fun v x _ => le_rfl, fun v x _ => ?_, fun v x _ => ?_, fun v x _ => ?_, fun v x _ => ?_,
    fun v x _ => ?_, fun v x _ => ?_, fun v x _ => ?_, fun v x _ => ?_, fun v x _ => ?_⟩
  · change HasFDerivAt (fun _ => (0 : ℝ)) (dv 0 0) _; rw [e1]; exact hasFDerivAt_const _ _
  · change HasFDerivAt (fun _ => (0 : ℝ)) (dv 0 0) _; rw [e1]; exact hasFDerivAt_const _ _
  · change HasFDerivAt (fun _ => (0 : EuclideanSpace ℝ (Fin d))) (dV 0 0) _
    rw [e2]; exact hasFDerivAt_const _ _
  · change (0 : ℝ) + l v * tr 0 ≤ -(100 * q ^ 2 * (1 + d) * 0); rw [e3]; simp
  · change |(0 : ℝ)| ≤ 0; simp
  · change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ 1 * 0 * 0; simp
  · change |(0 : ℝ)| ≤ 0; simp
  · change ‖(0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ 0; simp
  · change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ 1 * 0 * 0; simp
  · change ‖(0 : ℝ)‖ ^ 2 ≤ 1 * 0 * 0; simp
  · change ω * 0 ≤ 0; simp
  · change (0 : ℝ) ≤ δ * 0; simp

lemma Fine.add (hF : F.Fine M P q l ω δ) (hH : H.Fine M' P q l ω δ) :
    (F + H).Fine (fun v x => M v x + M' v x) P q l ω δ := by
  have e1 : ∀ a b (G G' : EuclideanSpace ℝ (Fin d)), dv (a + b) (G + G') = dv a G + dv b G' :=
    fun a b G G' => by ext z <;> simp [inner_add_left]
  have e2 : ∀ a b (L L' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      dV (a + b) (L + L') = dV a L + dV b L' := fun a b L L' => by ext z <;> simp
  refine ⟨fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_,
    fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_,
    fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_⟩
  · exact ((hF.df v x hv).add (hH.df v x hv)).congr_fderiv (e1 _ _ _ _).symm
  · exact ((hF.dfv v x hv).add (hH.dfv v x hv)).congr_fderiv (e1 _ _ _ _).symm
  · exact ((hF.dG v x hv).add (hH.dG v x hv)).congr_fderiv (e2 _ _ _ _).symm
  · exact add_nonneg (hF.f_nonneg v x hv) (hH.f_nonneg v x hv)
  · exact add_nonneg (hF.S_nonneg v x hv) (hH.S_nonneg v x hv)
  · exact add_nonneg (hF.M_nonneg v x hv) (hH.M_nonneg v x hv)
  · change (F.fv v x + H.fv v x) + l v * tr (F.L v x + H.L v x) ≤ -(100 * q ^ 2 * (1 + d) * (F.S v x + H.S v x))
    rw [tr_add]; have := hF.gain v x hv; have := hH.gain v x hv; linarith
  · change |F.fv v x + H.fv v x| ≤ _
    exact (abs_add_le _ _).trans (add_le_add (hF.hfv v x hv) (hH.hfv v x hv))
  · exact sq_add_le zero_le_one (hF.M_nonneg v x hv) (hF.f_nonneg v x hv) (hH.M_nonneg v x hv)
      (hH.f_nonneg v x hv) (hF.hG v x hv) (hH.hG v x hv)
  · change |F.fvv v x + H.fvv v x| ≤ F.S v x + H.S v x
    exact (abs_add_le _ _).trans (add_le_add (hF.hfvv v x hv) (hH.hfvv v x hv))
  · change ‖F.L v x + H.L v x‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (hF.hL v x hv) (hH.hL v x hv))
  · exact sq_add_le zero_le_one (hF.M_nonneg v x hv) (hF.S_nonneg v x hv) (hH.M_nonneg v x hv)
      (hH.S_nonneg v x hv) (hF.hGv v x hv) (hH.hGv v x hv)
  · exact sq_add_le zero_le_one (hF.S_nonneg v x hv) (hF.f_nonneg v x hv) (hH.S_nonneg v x hv)
      (hH.f_nonneg v x hv) (hF.hM v x hv) (hH.hM v x hv)
  · change ω * (M v x + M' v x) ≤ F.S v x + H.S v x
    have := hF.hω v x hv; have := hH.hω v x hv; linarith
  · change F.S v x + H.S v x ≤ δ * (F.f v x + H.f v x)
    have := hF.hS v x hv; have := hH.hS v x hv; linarith

lemma Fine.smul (hF : F.Fine M P q l ω δ) {c : ℝ} (hc : 0 ≤ c) :
    (c • F).Fine (fun v x => c * M v x) P q l ω δ := by
  have e1 : ∀ a (G : EuclideanSpace ℝ (Fin d)), dv (c * a) (c • G) = c • dv a G :=
    fun a G => by ext z <;> simp [real_inner_smul_left]
  have e2 : ∀ a (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      dV (c • a) (c • L) = c • dV a L := fun a L => by ext z <;> simp
  refine ⟨fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_,
    fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_,
    fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_⟩
  · exact ((hF.df v x hv).const_smul c).congr_fderiv (e1 _ _).symm
  · exact ((hF.dfv v x hv).const_smul c).congr_fderiv (e1 _ _).symm
  · exact ((hF.dG v x hv).const_smul c).congr_fderiv (e2 _ _).symm
  · exact mul_nonneg hc (hF.f_nonneg v x hv)
  · exact mul_nonneg hc (hF.S_nonneg v x hv)
  · exact mul_nonneg hc (hF.M_nonneg v x hv)
  · change c * F.fv v x + l v * tr (c • F.L v x) ≤ -(100 * q ^ 2 * (1 + d) * (c * F.S v x))
    rw [tr_smul]; have := mul_le_mul_of_nonneg_left (hF.gain v x hv) hc; linarith
  · change |c * F.fv v x| ≤ _
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hF.hfv v x hv) hc
  · change ‖c • F.G v x‖ ^ 2 ≤ 1 * (c * M v x) * (c * F.f v x)
    rw [norm_smul, Real.norm_of_nonneg hc, mul_pow]
    have := mul_le_mul_of_nonneg_left (hF.hG v x hv) (sq_nonneg c); linarith
  · change |c * F.fvv v x| ≤ c * F.S v x
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hF.hfvv v x hv) hc
  · change ‖c • F.L v x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hF.hL v x hv) hc
  · change ‖c • F.Gv v x‖ ^ 2 ≤ 1 * (c * M v x) * (c * F.S v x)
    rw [norm_smul, Real.norm_of_nonneg hc, mul_pow]
    have := mul_le_mul_of_nonneg_left (hF.hGv v x hv) (sq_nonneg c); linarith
  · change ‖c * M v x‖ ^ 2 ≤ 1 * (c * F.S v x) * (c * F.f v x)
    rw [norm_mul, Real.norm_of_nonneg hc, mul_pow]
    have := mul_le_mul_of_nonneg_left (hF.hM v x hv) (sq_nonneg c); linarith
  · change ω * (c * M v x) ≤ c * F.S v x
    have := mul_le_mul_of_nonneg_left (hF.hω v x hv) hc; linarith
  · change c * F.S v x ≤ δ * (c * F.f v x)
    have := mul_le_mul_of_nonneg_left (hF.hS v x hv) hc; linarith

/-- The bounds of a finite sum. -/
noncomputable def sumM {ι : Type*} (s : List ι) (M : ι → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (s.map fun i => M i v x).sum

lemma fine_sum {ι : Type*} (s : List ι) (F : ι → Jet d) (M : ι → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ∀ i ∈ s, (F i).Fine (M i) P q l ω δ) : (sum s F).Fine (sumM s M) P q l ω δ := by
  induction s with
  | nil => exact fine_zero
  | cons i s ih =>
    have e : sumM (i :: s) M = fun v x => M i v x + sumM s M v x := by
      funext v x; simp [sumM]
    rw [e]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

set_option maxHeartbeats 1000000 in
-- many error terms
/-- The numerical inequality, with errors of the second order. -/
lemma fine_num {D q μ s a β τ u m r c : ℝ} (hD : 0 ≤ D) (hq : 1 ≤ q) (hμ : 0 ≤ μ) (hμ1 : q * μ ≤ 1 / 100) (hμs : μ ^ 2 ≤ s)
    (ha : |a| ≤ μ) (hτ : |τ| ≤ q * D * μ) (hβ : |β| ≤ s)
    (hu0 : 0 ≤ u) (hu : u ≤ q * μ) (hm : |m| ≤ q * s) (hr : |r| ≤ q ^ 2 * s) (hc : |c * u| ≤ q * s)
    (hg : a + τ ≤ -(100 * q ^ 2 * (1 + D) * s)) :
    (1 / 2 ≤ (1 - a) ^ 2 - u ∧ (1 - a) ^ 2 - u ≤ 2 ∧ 1 / 2 ≤ 1 - a ∧ 1 - a ≤ 2) ∧
    (a - β) * ((1 - a) ^ 2 - u) + (1 - a) * (2 * a * ((1 - a) ^ 2 - u) -
      (2 * (1 - a) * (a - β) - 2 * c * u - 2 * m)) + τ * ((1 - a) ^ 2 - u) +
      2 * u * ((1 - a) ^ 2 - u) - 2 * (1 - a) * (u - m) + 2 * r ≤ -(s / 2) := by
  have hs : 0 ≤ s := (sq_nonneg μ).trans hμs
  have hμq : μ ≤ q * μ := le_mul_of_one_le_left hμ hq
  have hq0 : 0 < q := by linarith
  have a1 := abs_le.1 (ha.trans (hμq.trans hμ1))
  have h2 : |a - 2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have h3 : |(1 - a) ^ 2 - 1| ≤ 3 * μ := by
    have e : (1 - a) ^ 2 - 1 = a * (a - 2) := by ring
    rw [e, abs_mul]
    have := mul_le_mul ha h2 (abs_nonneg _) hμ; linarith
  have h4 : |(1 - a) ^ 2 - u - 1| ≤ (3 + q) * μ := by
    have e : (1 - a) ^ 2 - u - 1 = ((1 - a) ^ 2 - 1) - u := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hu0]; linarith
  have q1 := abs_le.1 h4
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  have hN : |1 - a| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨X, hX⟩ : ∃ X, X = a + 2 * a * (1 - a) + τ + 2 * u := ⟨_, rfl⟩
  have hXb : |X| ≤ (5 + q * D + 2 * q) * μ := by
    have h1 : |2 * a * (1 - a)| ≤ 4 * μ := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul ha hN (abs_nonneg _) hμ; linarith
    have := abs_le.1 h1; have := abs_le.1 ha; have := abs_le.1 hτ
    rw [hX, abs_le]; constructor <;> nlinarith
  have e : (a - β) * ((1 - a) ^ 2 - u) + (1 - a) * (2 * a * ((1 - a) ^ 2 - u) -
      (2 * (1 - a) * (a - β) - 2 * c * u - 2 * m)) + τ * ((1 - a) ^ 2 - u) +
      2 * u * ((1 - a) ^ 2 - u) - 2 * (1 - a) * (u - m) + 2 * r =
      (a + τ) + β - 2 * (a * a) + 2 * (a * u) + X * ((1 - a) ^ 2 - u - 1) - β * ((1 - a) ^ 2 - u - 1) -
        2 * (((1 - a) ^ 2 - 1) * a) + 2 * (((1 - a) ^ 2 - 1) * β) +
        2 * ((1 - a) * (c * u)) + 4 * ((1 - a) * m) + 2 * r := by
    rw [hX]; ring
  have hμμ : μ * μ ≤ s := by rw [← sq]; exact hμs
  have hDs : 0 ≤ D * s := mul_nonneg hD hs
  have t1 := abs_le.1 (show |a * a| ≤ μ * μ by
    rw [abs_mul]; exact mul_le_mul ha ha (abs_nonneg _) hμ)
  have t2 := abs_le.1 (show |a * u| ≤ μ * (q * μ) by
    rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_mul ha hu hu0 hμ)
  have t3 := abs_le.1 (show |X * ((1 - a) ^ 2 - u - 1)| ≤ ((5 + q * D + 2 * q) * μ) * ((3 + q) * μ) by
    rw [abs_mul]; exact mul_le_mul hXb h4 (abs_nonneg _) (by positivity))
  have t4 := abs_le.1 (show |β * ((1 - a) ^ 2 - u - 1)| ≤ s * 1 by
    rw [abs_mul]; exact mul_le_mul hβ (h4.trans (by linarith)) (abs_nonneg _) hs)
  have t5 := abs_le.1 (show |((1 - a) ^ 2 - 1) * a| ≤ (3 * μ) * μ by
    rw [abs_mul]; exact mul_le_mul h3 ha (abs_nonneg _) (by positivity))
  have t6 := abs_le.1 (show |((1 - a) ^ 2 - 1) * β| ≤ 1 * s by
    rw [abs_mul]; exact mul_le_mul (h3.trans (by linarith)) hβ (abs_nonneg _) zero_le_one)
  have t7 := abs_le.1 (show |(1 - a) * (c * u)| ≤ 2 * (q * s) by
    rw [abs_mul]; exact mul_le_mul hN hc (abs_nonneg _) (by norm_num))
  have t8 := abs_le.1 (show |(1 - a) * m| ≤ 2 * (q * s) by
    rw [abs_mul]; exact mul_le_mul hN hm (abs_nonneg _) (by norm_num))
  have t9 := abs_le.1 hr
  have t10 := abs_le.1 hβ
  have q1 : q ≤ q ^ 2 := by nlinarith
  have q2 : 1 ≤ q ^ 2 := by nlinarith
  have hDq : 0 ≤ q ^ 2 * D := by positivity
  have t11 : ((5 + q * D + 2 * q) * μ) * ((3 + q) * μ) ≤ (28 * q ^ 2 + 4 * q ^ 2 * D) * s := by
    have h1 : (5 + q * D + 2 * q) * (3 + q) ≤ 28 * q ^ 2 + 4 * q ^ 2 * D := by
      have : q * D ≤ q ^ 2 * D := mul_le_mul_of_nonneg_right q1 hD
      nlinarith
    have h2 := mul_le_mul h1 hμμ (by positivity) (by positivity)
    linarith
  have t12 : μ * (q * μ) ≤ q ^ 2 * s := by
    have := mul_le_mul q1 hμμ (by positivity) (by positivity); linarith
  have t13 := mul_le_mul_of_nonneg_right q1 hs
  have t14 := mul_le_mul_of_nonneg_right q2 hs
  have t15 := mul_nonneg hDq hs
  rw [e]
  linarith

/-- **The derivatives of the field** (as `Jet.field_deriv`, from the derivatives at one point). -/
lemma field_deriv' {F : Jet d} {v ℓ : ℝ → ℝ} {η g ℓ' : ℝ} (x : EuclideanSpace ℝ (Fin d))
    (h1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.f z.1 z.2)
      (dv (F.fv (v η) x) (F.G (v η) x)) (v η, x))
    (h2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.fv z.1 z.2)
      (dv (F.fvv (v η) x) (F.Gv (v η) x)) (v η, x))
    (h3 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.G z.1 z.2)
      (dV (F.Gv (v η) x) (F.L (v η) x)) (v η, x))
    (hv : HasDerivAt v g η) (hℓ : HasDerivAt ℓ ℓ' η) (hQ : F.Q (ℓ η) (v η) x ≠ 0) :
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
  have hf := dv_comp hv h1
  have hfv := dv_comp hv h2
  have hG := dV_comp hv h3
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
  have k1 := dv_mul hN hΘ'
  have k2 := dV_smul (dv_mul hl hΘ') hG
  have k3 := k1.congr_fderiv (congrArg (fun a => dv a _) (show _ = g * (F.fv (v η) x - F.fvv (v η) x) *
    F.Θ (ℓ η) (v η) x + F.N (v η) x *
        (2 * F.f (v η) x * (g * F.fv (v η) x) * (F.Q (ℓ η) (v η) x)⁻¹ +
          F.f (v η) x ^ 2 * (-(F.Qη g (ℓ η) ℓ' (v η) x) / F.Q (ℓ η) (v η) x ^ 2)) by
      simp only [N]; ring))
  refine ⟨_, _, _, k3, k2, ?_⟩
  rw [tr_add, tr_smul, tr_smulRight]
  simp only [smul_add, smul_zero, inner_add_left, real_inner_smul_left, inner_zero_left,
    real_inner_self_eq_norm_sq]
  ring

/-- **The divergence.** -/
lemma Fine.div_le (hF : F.Fine M P q l ω δ) (hq : 1 ≤ q) (hδ : q ^ 2 * δ ≤ 1 / 10000)
    {v g ℓ ℓ' : ℝ} (x : EuclideanSpace ℝ (Fin d)) (hv : (v, x) ∈ P) (hf : 0 < F.f v x) (hg : 0 < g)
    (hgℓ : g * ℓ = 1) (hℓ : ℓ ^ 2 = l v) (hlq : l v ≤ q) (hℓ' : |ℓ'| ≤ ω) :
    (F.f v x ^ 2 / 2 ≤ F.Q ℓ v x ∧ F.Q ℓ v x ≤ 2 * F.f v x ^ 2 ∧ F.f v x / 2 ≤ F.N v x ∧
      F.N v x ≤ 2 * F.f v x) ∧
    (g * (F.fv v x - F.fvv v x) * F.Θ ℓ v x + F.N v x *
        (2 * F.f v x * (g * F.fv v x) * (F.Q ℓ v x)⁻¹ +
          F.f v x ^ 2 * (-(F.Qη g ℓ ℓ' v x) / F.Q ℓ v x ^ 2))) +
      ℓ * (F.Θ ℓ v x * tr (F.L v x) +
      (2 * F.f v x * ‖F.G v x‖ ^ 2 * (F.Q ℓ v x)⁻¹ -
        F.f v x ^ 2 * ⟪F.Qx ℓ v x, F.G v x⟫ / F.Q ℓ v x ^ 2)) ≤ -(g * F.S v x / 8) := by
  have hS := hF.S_nonneg v x hv
  have hM0 := hF.M_nonneg v x hv
  have hG := hF.hG v x hv
  have hGv := hF.hGv v x hv
  have hM := hF.hM v x hv
  have hL := hF.hL v x hv
  have hSf := hF.hS v x hv
  have hω := hF.hω v x hv
  rw [Real.norm_of_nonneg hM0] at hM
  obtain ⟨f, ef⟩ : ∃ f, f = F.f v x := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = M v x / f := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = F.S v x / f := ⟨_, rfl⟩
  rw [← ef] at hf hG hM hSf
  have eM : M v x = μ * f := by rw [hμ]; field_simp
  have eS : F.S v x = s * f := by rw [hs]; field_simp
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rw [eM] at hG hGv hM hL hω
  rw [eS] at hGv hM hSf hω
  have hf2 : 0 < f ^ 2 := by positivity
  have hμs : μ ^ 2 ≤ s := by
    refine le_of_mul_le_mul_right ?_ hf2; linarith
  have hsδ : q ^ 2 * s ≤ 1 / 10000 :=
    (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hSf hf) (sq_nonneg q)).trans hδ
  have hq0 : 0 < q := by linarith
  have hμ1 : q * μ ≤ 1 / 100 := by
    refine le_of_sq_le_sq ?_ (by norm_num); rw [mul_pow]
    exact ((mul_le_mul_of_nonneg_left hμs (sq_nonneg q)).trans hsδ).trans (by norm_num)
  have hωμ : ω * μ ≤ s := le_of_mul_le_mul_right (by linarith) hf
  have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg _
  have hℓ3 : ℓ ^ 2 ≤ q := hℓ.trans_le hlq
  have hu : ℓ ^ 2 * ‖F.G v x‖ ^ 2 / f ^ 2 ≤ q * μ := by
    rw [div_le_iff₀ hf2]
    have := mul_le_mul hℓ3 hG (sq_nonneg _) hq0.le; linarith
  have hinner : |⟪F.G v x, F.Gv v x⟫| ≤ s * f ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow]
    have h1 := mul_le_mul hG hGv (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hμs (show 0 ≤ s * f ^ 4 by positivity)
    linarith
  have key := fine_num (D := d) (q := q) (μ := μ) (s := s) (a := F.fv v x / f) (β := F.fvv v x / f)
    (τ := ℓ ^ 2 * tr (F.L v x) / f) (u := ℓ ^ 2 * ‖F.G v x‖ ^ 2 / f ^ 2)
    (m := ℓ ^ 2 * ⟪F.G v x, F.Gv v x⟫ / f ^ 2)
    (r := ℓ ^ 4 * ⟪(F.L v x).adjoint (F.G v x), F.G v x⟫ / f ^ 3) (c := ℓ') (Nat.cast_nonneg d) hq hμ0 hμ1 hμs
    (by rw [abs_div, abs_of_pos hf, div_le_iff₀ hf, ← eM]; exact hF.hfv v x hv)
    (by
      rw [abs_div, abs_of_pos hf, div_le_iff₀ hf, abs_mul, abs_of_nonneg hℓ2]
      have h1 := (abs_tr_le (F.L v x)).trans (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg d))
      have := mul_le_mul hℓ3 h1 (abs_nonneg _) hq0.le; linarith)
    (by rw [abs_div, abs_of_pos hf, div_le_iff₀ hf, ← eS]; exact hF.hfvv v x hv)
    (by positivity) hu
    (by
      rw [abs_div, abs_of_pos hf2, div_le_iff₀ hf2, abs_mul, abs_of_nonneg hℓ2]
      have := mul_le_mul hℓ3 hinner (abs_nonneg _) hq0.le; linarith)
    (by
      rw [abs_div, abs_of_pos (show 0 < f ^ 3 by positivity), div_le_iff₀ (by positivity), abs_mul,
        abs_of_nonneg (show 0 ≤ ℓ ^ 4 by positivity)]
      have h2 : |⟪(F.L v x).adjoint (F.G v x), F.G v x⟫| ≤ (μ * f) * (1 * (μ * f) * f) := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        refine (abs_real_inner_le_norm _ _).trans ?_
        calc ‖F.G v x‖ * ‖F.L v x (F.G v x)‖ ≤ ‖F.G v x‖ * (‖F.L v x‖ * ‖F.G v x‖) := by
              gcongr; exact (F.L v x).le_opNorm _
          _ = ‖F.L v x‖ * ‖F.G v x‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      have h3 : ℓ ^ 4 ≤ q ^ 2 := by
        rw [show ℓ ^ 4 = (ℓ ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ hℓ2 hℓ3 2
      have h4 := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      have h5 := mul_le_mul_of_nonneg_right hμs (show 0 ≤ q ^ 2 * f ^ 3 by positivity)
      linarith)
    (by
      have h0 : 0 ≤ ℓ ^ 2 * ‖F.G v x‖ ^ 2 / f ^ 2 := by positivity
      rw [abs_mul, abs_of_nonneg h0]
      have h1 := mul_le_mul hℓ' hu h0 ((abs_nonneg _).trans hℓ')
      have h6 := mul_le_mul_of_nonneg_left hωμ hq0.le
      linarith)
    (by
      have h2 := hF.gain v x hv
      rw [← hℓ] at h2
      have e : F.fv v x / f + ℓ ^ 2 * tr (F.L v x) / f = (F.fv v x + ℓ ^ 2 * tr (F.L v x)) / f := by ring
      rw [e, div_le_iff₀ hf]; rw [eS] at h2; linarith)
  subst ef
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := key
  exact div_alg hf hg hgℓ rfl rfl rfl rfl rfl rfl hs rfl
    (by rw [Qx, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (F.G v x) (F.Gv v x)]) rfl rfl rfl h1 h2 h3 h4 hs0 h5

end Jet

end UniverseBirth
