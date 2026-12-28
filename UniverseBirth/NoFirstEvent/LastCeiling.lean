/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.FirstCeiling

/-!
# The last ceiling is low
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {U : Uni d} {P : Par U}

/-- The supersolution at the end is at most this number, in the region of size `J ^ 2`. -/
noncomputable def φe (k : KPar P) (C : ℝ) (J : ℕ) : ℝ :=
  3 / J + Cw P C * ((J : ℝ) ^ (k.b / 2) * (8 * (U.g₀⁻¹) ^ 2 * (J / 10)) ^ (-k.b)) +
    d * Real.exp (P.l * J - P.l * (J : ℝ) ^ 2 / 2)

/-- The height of the last ceiling. -/
noncomputable def θe (k : KPar P) (C : ℝ) (J : ℕ) : ℝ := 2 * (φe k C J + ((J : ℝ) ^ 4)⁻¹)

/-- The number of elements at the end. -/
noncomputable def Ke (J : ℕ) : ℕ := ⌈Real.exp (lev J (J / 2)) / 2⌉₊

lemma Cw_nonneg {C : ℝ} (hC : 0 < C) : 0 ≤ Cw P C := by rw [Cw]; positivity

lemma φe_nonneg (k : KPar P) {C : ℝ} (hC : 0 < C) (J : ℕ) : 0 ≤ φe k C J := by
  have := Cw_nonneg (P := P) hC
  have h1 : 0 ≤ (8 * (U.g₀⁻¹) ^ 2 * ((J : ℝ) / 10)) ^ (-k.b) := Real.rpow_nonneg (by positivity) _
  rw [φe]; positivity

namespace Sit

variable {k : KPar P} {C L₀ : ℝ} {J : ℕ} {S : Set (Mink d)} (h : Sit k C L₀ J S)
include h

lemma phi_up (q : Wts d J) (hw : ∑ j, ((q j : ℕ) : ℝ) / J ≤ Cw P C) {z : Mink d} (h0 : 0 ≤ U.v z.t)
    (hv : U.v z.t ≤ 9 / 10 * J + P.c₂) (hx : ‖z.x‖ ≤ (J : ℝ) ^ 2) : Phi k J q z ≤ φe k C J := by
  have hJ := h.Jr
  have hJ0 : (0 : ℝ) < J := by linarith
  have hM : 0 < 8 * (U.g₀⁻¹) ^ 2 := by have := U.g₀_pos; positivity
  have hvV : U.v z.t < J + P.c₂ + 1 := by linarith
  have hl := P.l_pos
  rw [Phi, P.jet_f, φe]
  have h1 : (J : ℝ)⁻¹ * Real.exp ((J : ℝ)⁻¹ * (J - U.v z.t)) ≤ 3 / J := by
    have h2 : (J : ℝ)⁻¹ * (J - U.v z.t) ≤ 1 := by rw [inv_mul_le_iff₀ hJ0]; linarith
    have h3 := Real.exp_le_exp.2 h2
    have h4 := Real.exp_one_lt_d9
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (kpart k J q).f (U.v z.t) z.x ≤
      Cw P C * ((J : ℝ) ^ (k.b / 2) * (8 * (U.g₀⁻¹) ^ 2 * (J / 10)) ^ (-k.b)) := by
    rw [kpart_f]
    have h3 : ∀ j ∈ (Finset.univ : Finset (cells d J)), (J : ℝ) ^ (k.b / 2) * ((q j : ℕ) : ℝ) / J *
        (Jet.ker k.a k.b k.A (8 * (U.g₀⁻¹) ^ 2) ((U.g₁⁻¹) ^ 2) (J + P.c₂ + 1) (ctr j)).f (U.v z.t) z.x ≤
        ((q j : ℕ) : ℝ) / J * ((J : ℝ) ^ (k.b / 2) * (8 * (U.g₀⁻¹) ^ 2 * (J / 10)) ^ (-k.b)) := fun j _ => by
      have h4 := ker_le k z.x (ctr (j : Fin d → ℤ)) (c := (U.g₁⁻¹) ^ 2) hM.le hvV.le
      have h5 : (k.A + 8 * (U.g₀⁻¹) ^ 2 * (J + P.c₂ + 1 - U.v z.t)) ^ (-k.b) ≤
          (8 * (U.g₀⁻¹) ^ 2 * (J / 10)) ^ (-k.b) := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith [k.b_pos])
        have := mul_le_mul_of_nonneg_left (show (J : ℝ) / 10 ≤ J + P.c₂ + 1 - U.v z.t by linarith) hM.le
        linarith [k.A1]
      refine (mul_le_mul_of_nonneg_left (h4.trans h5) (coef_nonneg k q j)).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hw (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
  have h3 : (P.walls J).f (U.v z.t) z.x ≤ d * Real.exp (P.l * J - P.l * (J : ℝ) ^ 2 / 2) := by
    rw [P.walls_f]
    have h4 : ∀ i ∈ Finset.univ, Real.exp (P.l * (J - U.v z.t)) * Real.cosh (P.l * z.x i) ≤
        Real.exp (P.l * J + P.l * (J : ℝ) ^ 2) := fun i _ => by
      have h5 : |z.x i| ≤ (J : ℝ) ^ 2 := by
        refine le_trans ?_ hx
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z.x i
      have h6 : Real.cosh (P.l * z.x i) ≤ Real.exp (P.l * |z.x i|) := by
        rw [← Real.cosh_abs, abs_mul, abs_of_pos hl, Real.cosh_eq]
        have : Real.exp (-(P.l * |z.x i|)) ≤ Real.exp (P.l * |z.x i|) :=
          Real.exp_le_exp.2 (by have := mul_nonneg hl.le (abs_nonneg (z.x i)); linarith)
        linarith
      refine (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h7 := mul_le_mul_of_nonneg_left h5 hl.le
      have h8 := mul_nonneg hl.le h0
      linarith
    have h5 := Finset.sum_le_card_nsmul _ _ _ h4
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  linarith

/-- **The end of the descent.** -/
lemma end_low (q : Wts d J) (hw : ∑ j, ((q j : ℕ) : ℝ) / J ≤ Cw P C) {m : ℕ} (hm : m + 1 = J / 2)
    {A : Finset S} (hA : Inv k J q S (m + 1) A) (hU : Under k J q S m A) :
    0 < Ke J ∧ Ke J ≤ A.card ∧ ∀ x ∈ A, (x : Mink d) ∈ U.low (1 + P.c₂) (Ke J) (θe k C J) := by
  have hJ := h.Jr
  have hJ0 : (0 : ℝ) < J := by linarith
  have h2 := h.two_le
  obtain ⟨y, hy⟩ : ∃ y, y = lev J (J / 2) := ⟨_, rfl⟩
  obtain ⟨y1, y2⟩ := lev_mem h2 (le_refl (J / 2))
  have y3 := lev_end (by have := h.J2; omega : 4 ≤ J)
  have hyp := Real.exp_pos y
  have hKe : Real.exp y / 2 ≤ Ke J := by rw [Ke, ← hy]; exact Nat.le_ceil _
  have hK0 : 0 < Ke J := by rw [Ke]; exact Nat.ceil_pos.2 (by positivity)
  have hlo := hA.lo
  have hhi := hA.hi
  have h4 := h.four_i_gap hm.le
  rw [hm] at hlo hhi h4
  have hKA : Ke J ≤ A.card := by
    rw [Ke]
    refine Nat.ceil_le.2 (le_trans ?_ hlo)
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - 4 * ((J / 2 : ℕ) : ℝ) * gap J by linarith)
      (Real.exp_pos (lev J (J / 2))).le
    linarith
  have hKup : Real.log (Ke J) ≤ J := by
    have h5 : (Ke J : ℝ) ≤ Real.exp y := by
      have h6 : 2 ≤ Real.exp y := by
        have := Real.add_one_le_exp y; rw [← hy] at y1; linarith
      rw [Ke, ← hy]; linarith [(Nat.ceil_lt_add_one (show 0 ≤ Real.exp y / 2 by positivity)).le]
    have h6 := Real.log_le_log (by exact_mod_cast hK0) h5
    rw [Real.log_exp, hy] at h6; linarith
  have hKl : 0 ≤ Real.log (Ke J) := Real.log_nonneg (by exact_mod_cast hK0)
  have hφ := φe_nonneg k h.C_pos J
  refine ⟨hK0, hKA, fun x hx => ?_⟩
  have hc := P.hc
  by_cases hv : U.v (x : Mink d).t ≤ y - 4 * Real.log J
  · refine Or.inl ?_
    change Real.exp (U.v (x : Mink d).t) ≤ θe k C J * Ke J
    have h5 : Real.exp (U.v (x : Mink d).t) ≤ Real.exp y * ((J : ℝ) ^ 4)⁻¹ := by
      have e : ((J : ℝ) ^ 4)⁻¹ = Real.exp (-(4 * Real.log J)) := by
        rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hJ0]; norm_cast
      rw [e, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    refine h5.trans ?_
    have h6 : 0 < ((J : ℝ) ^ 4)⁻¹ := by positivity
    calc Real.exp y * ((J : ℝ) ^ 4)⁻¹ ≤ (2 * Ke J) * (φe k C J + ((J : ℝ) ^ 4)⁻¹) :=
          mul_le_mul (by linarith) (by linarith) h6.le (by positivity)
      _ = _ := by rw [θe]; ring
  push Not at hv
  have hv4 : J / 4 ≤ U.v (x : Mink d).t := by have := h.num1; rw [hy] at hv; linarith
  by_cases hxJ : (J : ℝ) ^ 2 < ‖(x : Mink d).x‖
  · refine Or.inr ⟨?_, ?_⟩
    · exact (pow_le_pow_left₀ hKl hKup 2).trans hxJ.le
    · by_cases hx4 : ‖(x : Mink d).x‖ ≤ U.v (x : Mink d).t ^ 4
      · have h5 := h.dep_one hA.lower hx hhi hv4 hx4
        have h6 : (J : ℝ) ≤ √‖(x : Mink d).x‖ := Real.le_sqrt_of_sq_le hxJ.le
        have h7 : 0 ≤ P.c₂ * √‖(x : Mink d).x‖ := by positivity
        nlinarith
      · push Not at hx4
        have h5 : U.v (x : Mink d).t ^ 2 ≤ √‖(x : Mink d).x‖ := Real.le_sqrt_of_sq_le (by
          rw [← pow_mul]; exact hx4.le)
        have h6 : U.v (x : Mink d).t ≤ U.v (x : Mink d).t ^ 2 := by nlinarith
        have h7 : 0 ≤ P.c₂ * (1 + √‖(x : Mink d).x‖) := by positivity
        nlinarith
  · push Not at hxJ
    refine Or.inl ?_
    change Real.exp (U.v (x : Mink d).t) ≤ θe k C J * Ke J
    have h5 : ‖(x : Mink d).x‖ ≤ U.v (x : Mink d).t ^ 4 := by
      refine hxJ.trans ?_
      have h6 := pow_le_pow_left₀ (by positivity) hv4 4
      refine le_trans ?_ h6
      have e : ((J : ℝ) / 4) ^ 4 = J ^ 2 * (J ^ 2 / 256) := by ring
      rw [e]
      exact le_mul_of_one_le_right (by positivity) (by rw [le_div_iff₀ (by norm_num)]; nlinarith)
    have h6 := h.dep_one hA.lower hx hhi hv4 h5
    have h7 : lev J (J / 2) ≤ lev J m := by rw [← hm, lev_succ]; linarith [(log_gap h2).2]
    have h8 := hU x hx (h6.trans (by linarith))
    have hvV : U.v (x : Mink d).t < J + P.c₂ + 1 := by linarith
    have hP0 : 0 < Phi k J q x := by
      have l := lvl k h2 h.big q (Nat.zero_le _)
      have := l.J0
      exact (show 0 < (J : ℝ)⁻¹ * Real.exp (-(P.c₂ + 1)) by positivity).trans_le (l.f_low hvV _)
    have h9 := h.phi_up q hw (by linarith) (by linarith) hxJ
    rw [div_le_iff₀ hP0, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at h8
    have e : (1 / 2 + gap J) * Phi k J q x * Real.exp (lev J m) = Real.exp y * Phi k J q x := by
      rw [hy, ← hm, exp_lev_succ h2]; ring
    rw [e] at h8
    refine h8.trans ?_
    have h10 : 0 < ((J : ℝ) ^ 4)⁻¹ := by positivity
    calc Real.exp y * Phi k J q x ≤ (2 * Ke J) * (φe k C J + ((J : ℝ) ^ 4)⁻¹) :=
          mul_le_mul (by linarith) (by linarith) hP0.le (by positivity)
      _ = _ := by rw [θe]; ring

end Sit

end UniverseBirth
