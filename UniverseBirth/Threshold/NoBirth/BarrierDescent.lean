/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.RegularBasics

/-!
# Numerical bounds for the descent under a barrier
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth.LowB

variable {d : ℕ} {U : Reg d} {S : Set (Mink d)}

lemma exp_num {y : ℝ} (hy : 300 ≤ y) :
    Real.exp (3 / 4 * y) ≤ 1 / 30 * Real.exp (7 / 8 * y) ∧ Real.exp (7 / 8 * y) ≤ 1 / 30 * Real.exp y := by
  have h : 30 ≤ Real.exp (1 / 8 * y) := by linarith [Real.add_one_le_exp (1 / 8 * y)]
  constructor
  · rw [show 7 / 8 * y = 3 / 4 * y + 1 / 8 * y by ring, Real.exp_add]
    nlinarith [Real.exp_pos (3 / 4 * y)]
  · have e : Real.exp y = Real.exp (7 / 8 * y) * Real.exp (1 / 8 * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    nlinarith [Real.exp_pos (7 / 8 * y)]

lemma exp_num2 (y : ℝ) : 4 * Real.exp (-(y / 2)) ≤ 3 * Real.exp (-((y - Real.log 2) / 2)) ∧
    54 / 100 * Real.exp (7 / 8 * y) ≤ Real.exp (7 / 8 * (y - Real.log 2)) ∧
    Real.exp (y - Real.log 2) = Real.exp y / 2 := by
  have hl := Real.log_two_gt_d9
  have h3 : Real.exp (y - Real.log 2) = Real.exp y / 2 := by rw [Real.exp_sub, Real.exp_log two_pos]
  refine ⟨?_, ?_, h3⟩
  · rw [show -((y - Real.log 2) / 2) = -(y / 2) + Real.log 2 / 2 by ring, Real.exp_add]
    have := Real.add_one_le_exp (Real.log 2 / 2)
    nlinarith [Real.exp_pos (-(y / 2))]
  · have e : Real.exp (7 / 8 * (y - Real.log 2)) = Real.exp (7 / 8 * y) * (Real.exp (Real.log 2 / 8) / 2) := by
      rw [show 7 / 8 * (y - Real.log 2) = 7 / 8 * y + (Real.log 2 / 8 - Real.log 2) by ring, Real.exp_add,
        Real.exp_sub, Real.exp_log two_pos]
    rw [e, mul_comm]
    have := Real.add_one_le_exp (Real.log 2 / 8)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

end UniverseBirth.LowB
