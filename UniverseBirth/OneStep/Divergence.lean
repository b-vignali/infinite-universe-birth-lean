/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.SlowKernel

/-!
# The divergence of the field `ϱ Y_W`, pointwise
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
-- many error terms
/-- The numerical inequality. -/
lemma div_num {K δ s a β τ u m r c : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδK : 200 * K ^ 3 * δ ≤ 1)
    (hs : 0 ≤ s) (hsδ : s ≤ δ) (ha : |a| ≤ K * s) (hτ : |τ| ≤ K * s) (hβ : |β| ≤ δ * s)
    (hu : |u| ≤ K * δ * s) (hm : |m| ≤ K * δ * s) (hr : |r| ≤ K * δ * s) (hc : |c| ≤ K)
    (hg : a + τ ≤ -s) :
    (1 / 2 ≤ (1 - a) ^ 2 - u ∧ (1 - a) ^ 2 - u ≤ 2 ∧ 1 / 2 ≤ 1 - a ∧ 1 - a ≤ 2) ∧
    (a - β) * ((1 - a) ^ 2 - u) + (1 - a) * (2 * a * ((1 - a) ^ 2 - u) -
      (2 * (1 - a) * (a - β) - 2 * c * u - 2 * m)) + τ * ((1 - a) ^ 2 - u) +
      2 * u * ((1 - a) ^ 2 - u) - 2 * (1 - a) * (u - m) + 2 * r ≤ -(s / 2) := by
  have hK0 : 0 < K := by linarith
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have hKδ : 200 * (K * δ) ≤ 1 := by nlinarith
  have hKδ0 : 0 < K * δ := by positivity
  have hKs : K * s ≤ K * δ := by gcongr
  have hKs0 : 0 ≤ K * s := by positivity
  have hs1 : s ≤ 1 := by nlinarith
  have hδs : δ * s ≤ K * δ * s := by nlinarith [mul_nonneg hδ.le hs]
  have hKδs : K * δ * s ≤ K * s / 200 := by nlinarith
  have hβ' := hβ.trans hδs
  have ha1 : |a| ≤ 1 / 200 := by linarith
  have hu1 : |u| ≤ 1 / 200 := by nlinarith
  have a1 := abs_le.1 ha1
  have u1 := abs_le.1 hu1
  have hN : |1 - a| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hQ : |(1 - a) ^ 2 - u - 1| ≤ 4 * (K * s) := by
    have e : (1 - a) ^ 2 - u - 1 = a * (a - 2) - u := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have : |a - 2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have := mul_le_mul ha this (abs_nonneg _) hKs0
    linarith
  have hN2 : |(1 - a) ^ 2 - 1| ≤ 4 * (K * s) := by
    have e : (1 - a) ^ 2 - 1 = a * (a - 2) := by ring
    rw [e, abs_mul]
    have : |a - 2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have := mul_le_mul ha this (abs_nonneg _) hKs0
    linarith
  have hQ' := abs_le.1 (hQ.trans (by linarith : 4 * (K * s) ≤ 1 / 50))
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  set X := a - β + 2 * a * (1 - a) + τ + 2 * u with hX
  have hXb : |X| ≤ 10 * (K * s) := by
    have h1 : |2 * a * (1 - a)| ≤ 4 * (K * s) := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul ha hN (abs_nonneg _) hKs0
      linarith
    have := abs_le.1 h1; have := abs_le.1 ha; have := abs_le.1 hβ'; have := abs_le.1 hτ
    have := abs_le.1 hu
    rw [hX, abs_le]; constructor <;> linarith
  have e : (a - β) * ((1 - a) ^ 2 - u) + (1 - a) * (2 * a * ((1 - a) ^ 2 - u) -
      (2 * (1 - a) * (a - β) - 2 * c * u - 2 * m)) + τ * ((1 - a) ^ 2 - u) +
      2 * u * ((1 - a) ^ 2 - u) - 2 * (1 - a) * (u - m) + 2 * r =
      (a + τ) + β - 2 * a * a + 2 * u + X * ((1 - a) ^ 2 - u - 1) - 2 * (((1 - a) ^ 2 - 1) * (a - β)) +
        2 * ((1 - a) * (c * u)) + 4 * ((1 - a) * m) - 2 * ((1 - a) * u) + 2 * r := by
    rw [hX]; ring
  have hKss : (K * s) * (K * s) ≤ K ^ 3 * δ * s := by
    calc (K * s) * (K * s) = K ^ 2 * (s * s) := by ring
      _ ≤ K ^ 3 * (δ * s) := by gcongr
      _ = _ := by ring
  have hKδs3 : K * δ * s ≤ K ^ 3 * δ * s := by
    have : K ≤ K ^ 3 := hK2.trans hK3
    gcongr
  have t1 := abs_le.1 (show |a * a| ≤ (K * s) * (K * s) by
    rw [abs_mul]; exact mul_le_mul ha ha (abs_nonneg _) hKs0)
  have t2 := abs_le.1 (show |X * ((1 - a) ^ 2 - u - 1)| ≤ (10 * (K * s)) * (4 * (K * s)) by
    rw [abs_mul]; exact mul_le_mul hXb hQ (abs_nonneg _) (by positivity))
  have t3 := abs_le.1 (show |((1 - a) ^ 2 - 1) * (a - β)| ≤ (4 * (K * s)) * (2 * (K * s)) by
    rw [abs_mul]; refine mul_le_mul hN2 ?_ (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_; linarith)
  have t4 := abs_le.1 (show |(1 - a) * (c * u)| ≤ 2 * (K * (K * δ * s)) by
    rw [abs_mul, abs_mul]; gcongr)
  have t5 := abs_le.1 (show |(1 - a) * m| ≤ 2 * (K * δ * s) by rw [abs_mul]; gcongr)
  have t6 := abs_le.1 (show |(1 - a) * u| ≤ 2 * (K * δ * s) by rw [abs_mul]; gcongr)
  have t7 := abs_le.1 hr; have t8 := abs_le.1 hβ; have t9 := abs_le.1 hu
  have h4 : K * (K * δ * s) ≤ K ^ 3 * δ * s := by
    calc K * (K * δ * s) = K ^ 2 * (δ * s) := by ring
      _ ≤ K ^ 3 * (δ * s) := by gcongr
      _ = _ := by ring
  have h5 : 200 * (K ^ 3 * δ * s) ≤ s := by
    have := mul_le_mul_of_nonneg_right hδK hs; linarith
  rw [e]
  nlinarith

end UniverseBirth
