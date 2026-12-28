/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.CeilingLocal

/-!
# Ceilings: the choice of the constants

All constants are powers of `Λ`; the exponent `c` is chosen at the end.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

/-- Conditions on the constants. -/
structure Num (d : ℕ) (C Λ n : ℝ) (c : ℤ) : Prop where
  n_pos : 0 < n
  hc : 25 ≤ c
  hΛ : 2000 ≤ Λ
  hd : 8 * ((d : ℝ) + 2) ≤ Λ
  hC1 : 1 ≤ C
  hC : C ≤ Λ
  hball : (4 * ((d : ℝ) + 2)) ^ (d + 1) ≤ Λ

namespace Num

variable {C Λ n : ℝ} {c : ℤ} (H : Num d C Λ n c)

include H

lemma pos : 0 < Λ := by linarith [H.hΛ]
lemma P_pos (a : ℤ) : 0 < Λ ^ a := zpow_pos H.pos a
lemma le {a b : ℤ} (h : a ≤ b) : Λ ^ a ≤ Λ ^ b := zpow_le_zpow_right₀ (by linarith [H.hΛ]) h
lemma mul (a b : ℤ) : Λ ^ a * Λ ^ b = Λ ^ (a + b) := (zpow_add₀ H.pos.ne' a b).symm
lemma div (a b : ℤ) : Λ ^ a / Λ ^ b = Λ ^ (a - b) := (zpow_sub₀ H.pos.ne' a b).symm

/-- A constant costs one power. -/
lemma const {k : ℝ} (hk : k ≤ Λ) {a b : ℤ} (h : a + 1 ≤ b) : k * Λ ^ a ≤ Λ ^ b := by
  calc k * Λ ^ a ≤ Λ * Λ ^ a := mul_le_mul_of_nonneg_right hk (H.P_pos a).le
    _ = Λ ^ (a + 1) := by rw [zpow_add₀ H.pos.ne', zpow_one, mul_comm]
    _ ≤ _ := H.le h

lemma const2 {k : ℝ} (hk : k ≤ 2000) {a b : ℤ} (h : a + 1 ≤ b) : k * Λ ^ a ≤ Λ ^ b :=
  H.const (hk.trans H.hΛ) h

lemma le_one {a : ℤ} (h : a ≤ 0) : Λ ^ a ≤ 1 := by simpa using H.le h

end Num

/-- The template at this scale. -/
lemma exists_template' (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ n : ℝ) (c : ℤ), Num d C Λ n c →
    ∃ (χ : Mink d → ℝ) (χ' : Mink d → Mink d →L[ℝ] ℝ),
      Template (Λ ^ (-4 * c)) (Λ ^ (-5 * c)) (Λ ^ (1 + 10 * c)) χ χ' ∧
      (1 - Λ ^ (1 - c)) * (Λ ^ (-4 * c)) ^ (d + 1) ≤ ∫ v, χ v := by
  obtain ⟨C, hC, hT⟩ := exists_template d
  refine ⟨C, hC, fun Λ n c H => ?_⟩
  have hc := H.hc
  set α := Λ ^ (-4 * c) with hα
  set δ := Λ ^ (-5 * c) with hδ
  have hα0 : 0 < α := H.P_pos _
  have hδ0 : 0 < δ := H.P_pos _
  obtain ⟨χ, χ', h1, h2, h3⟩ := hT α δ hδ0 (H.le_one (by omega))
  have hB : C / δ ^ 2 ≤ Λ ^ (1 + 10 * c) := by
    rw [div_le_iff₀ (by positivity), hδ, ← zpow_natCast (Λ ^ (-5 * c)) 2, ← zpow_mul, H.mul]
    have : (1 : ℤ) + 10 * c + -5 * c * (2 : ℕ) = 1 := by push_cast; ring
    rw [this, zpow_one]; exact H.hC
  have hδα : δ = Λ ^ (-c) * α := by rw [hα, hδ, H.mul]; congr 1; ring
  have h16 : 4 * Λ ^ (-c) ≤ 1 := by
    have := H.const2 (k := 4) (by norm_num) (show -c + 1 ≤ 0 by omega)
    rwa [zpow_zero] at this
  have h4 : 2 * (2 * δ) ≤ α := by rw [hδα]; nlinarith
  have hm : (1 - Λ ^ (1 - c)) * α ^ (d + 1) ≤ ∫ v, χ v := by
    have e1 : ∫ v, χ v ≥ (volume (shrunk α (2 * δ) : Set (Mink d))).toReal := by
      have hcont : Continuous χ := continuous_iff_continuousAt.2 fun z => (h1.deriv z).continuousAt
      have hint : Integrable χ := by
        refine (Template.integrable_box (d := d) (α := α) 1).mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (h1.nonneg z)]
        by_cases hz : χ z = 0
        · rw [hz]; exact indicator_nonneg (fun _ _ => zero_le_one) _
        · have : z ∈ box α α := by rw [← shrunk_zero]; exact shrunk_anti hδ0.le (h2 z hz)
          rw [indicator_of_mem this]; exact h1.le_one z
      have hS := measurableSet_shrunk (d := d) α (2 * δ)
      have hSf : volume (shrunk α (2 * δ) : Set (Mink d)) ≠ ∞ := by
        rw [volume_shrunk h4]; exact ENNReal.ofReal_ne_top
      calc (volume (shrunk α (2 * δ) : Set (Mink d))).toReal
          = ∫ _ in (shrunk α (2 * δ) : Set (Mink d)), (1 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        _ ≤ ∫ v in (shrunk α (2 * δ) : Set (Mink d)), χ v :=
            setIntegral_mono_on (integrableOn_const hSf) hint.integrableOn hS fun z hz => (h3 z hz).ge
        _ ≤ _ := setIntegral_le_integral hint (Filter.Eventually.of_forall h1.nonneg)
    have e2 := pow_sub_ge (d + 1) hα0 (by positivity : 0 ≤ 2 * (2 * δ)) h4
    rw [volume_shrunk h4, ENNReal.toReal_ofReal (by
      have : 0 ≤ α - 2 * (2 * δ) := by linarith
      positivity)] at e1
    refine le_trans ?_ e1
    refine le_trans ?_ e2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e3 : 2 * (2 * δ) / α = 4 * Λ ^ (-c) := by rw [hδα]; field_simp; ring
    rw [e3]
    have e4 := H.const (k := 4 * (d + 1)) (by linarith [H.hd]) (show -c + 1 ≤ 1 - c by omega)
    push_cast
    linarith
  refine ⟨χ, χ', ⟨⟨C / δ, h1.deriv, h1.nonneg, h1.le_one, h1.bound, fun z w =>
    (h1.lip z w).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))⟩, (H.P_pos _).le, h2, ?_, hα0, hδ0⟩, hm⟩
  refine le_trans ?_ hm
  have e5 := H.const2 (k := 2) (by norm_num) (show 1 - c + 1 ≤ 0 by omega)
  rw [zpow_zero] at e5
  have : 0 < α ^ (d + 1) := by positivity
  nlinarith

end UniverseBirth
