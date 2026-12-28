/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.LowCeilingGeometry
public import UniverseBirth.Supersolution.CeilingGradient

/-!
# The ceiling, as an instance of `Ceil`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

variable {d : ℕ}

open Mink

namespace Cfg

/-- The region where the ceiling is used. -/
structure Reg (C : Cfg d) where
  H : Set (Mink d)
  (vb ρ γ R : ℝ)
  openH : IsOpen H
  upperH : IsUpperSet H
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

variable {C : Cfg d} (T : C.Reg)

namespace Reg

open Classical in
/-- The ceiling, extended to all the events, and lowered by `γ / 2`. -/
noncomputable def V (z : Mink d) : ℝ :=
  (if z ∈ T.H then (if C.U.v z.t < C.v₁ then C.W z else Real.exp (C.v₁ - C.y) / C.m₀) else 0) - T.γ / 2

lemma V_eq {z : Mink d} (hz : z ∈ T.H) (hv : C.U.v z.t < C.v₁) : T.V z = C.W z - T.γ / 2 := by
  rw [V, ite_eq_left hz, ite_eq_left hv]

lemma W_le {z : Mink d} (hv : C.U.v z.t < C.v₁) : C.W z ≤ Real.exp (C.v₁ - C.y) / C.m₀ := by
  rw [W, div_eq_mul_inv]
  refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) (inv_anti₀ C.m₀_pos (C.f_low _ hv _))
    (inv_pos.2 (C.f_pos' hv)).le (Real.exp_pos _).le

lemma isOpen_dom : IsOpen {z : Mink d | C.U.v z.t < C.v₁} :=
  isOpen_lt (C.U.v_continuous.comp continuous_fst) continuous_const

lemma W_mono {z w : Mink d} (hzw : z ≤ w) (hw : C.U.v w.t < C.v₁) : C.W z ≤ C.W w := by
  have hzw' : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
  have ht : 0 ≤ w.t - z.t := (norm_nonneg _).trans hzw'
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → Mink d, γ = fun r => z + r • (w - z) := ⟨_, rfl⟩
  have hv : ∀ r ∈ Icc (0 : ℝ) 1, C.U.v (γ r).t < C.v₁ := fun r hr => by
    refine lt_of_le_of_lt (C.U.v_strictMono.monotone ?_) hw
    rw [hγ]; change z.t + r * (w.t - z.t) ≤ w.t
    nlinarith [hr.2]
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
    by_cases hv : C.U.v w.t < C.v₁
    · have hv' := (C.U.v_strictMono.monotone ht).trans_lt hv
      rw [ite_eq_left hv, ite_eq_left hv']; exact W_mono hzw hv
    · rw [ite_eq_right hv]; split_ifs with h
      · exact W_le h
      · exact le_rfl
  · rw [ite_eq_right hz]; split_ifs with h h'
    · exact (C.W_pos h').le
    · exact hB.le
    · exact le_rfl

lemma measurable_ind {f : Mink d → ℝ} (hf : ContinuousOn f {z : Mink d | C.U.v z.t < C.v₁}) :
    Measurable ({z : Mink d | C.U.v z.t < C.v₁}.indicator f) := by
  classical
  have h := hf.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const isOpen_dom.measurableSet
  exact (piecewise_eq_indicator (s := {z : Mink d | C.U.v z.t < C.v₁}) (f := f)) ▸ h

lemma continuousOn_W : ContinuousOn C.W {z : Mink d | C.U.v z.t < C.v₁} :=
  fun _ hz => (C.hasDeriv_W hz).continuousAt.continuousWithinAt

lemma V_meas : Measurable T.V := by
  classical
  have h1 := measurable_ind (C := C) continuousOn_W
  have hO := (isOpen_dom (C := C)).measurableSet
  have h2 : Measurable fun z : Mink d => if C.U.v z.t < C.v₁ then C.W z else Real.exp (C.v₁ - C.y) / C.m₀ := by
    have e : (fun z : Mink d => if C.U.v z.t < C.v₁ then C.W z else Real.exp (C.v₁ - C.y) / C.m₀) =
        fun z => {z : Mink d | C.U.v z.t < C.v₁}.indicator C.W z +
          {z : Mink d | C.U.v z.t < C.v₁}ᶜ.indicator (fun _ => Real.exp (C.v₁ - C.y) / C.m₀) z := by
      funext z
      by_cases h : C.U.v z.t < C.v₁
      · simp [h]
      · simp [h]
    rw [e]; exact h1.add (measurable_const.indicator hO.compl)
  have e : T.V = fun z => T.H.indicator (fun z : Mink d => if C.U.v z.t < C.v₁ then C.W z else
      Real.exp (C.v₁ - C.y) / C.m₀) z - T.γ / 2 := by
    funext z; rw [V, indicator_apply]
  rw [e]; exact (h2.indicator T.openH.measurableSet).sub_const _

end Reg

end Cfg

end UniverseBirth
