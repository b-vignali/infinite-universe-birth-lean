/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.CeilingSetup

/-!
# Ceilings: the errors
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

namespace Ceil

variable {C Λ n : ℝ} {c : ℤ} (S : Ceil d Λ n) (H : Num d C Λ n c)
  {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
  (hχ : Template (Λ ^ (-4 * c)) (Λ ^ (-5 * c)) (Λ ^ (1 + 10 * c)) χ χ')
  (hm : (1 - Λ ^ (1 - c)) * (Λ ^ (-4 * c)) ^ (d + 1) ≤ ∫ v, χ v)

lemma bandVol_le : (S.setup H hχ hm).bandVol ≤ Λ ^ (8 - 4 * c) := by
  have hc := H.hc
  have hΛ := H.pos
  obtain ⟨h1, -, h2⟩ := layers_bounds H
  change ((Λ ^ (-14 * c) + (2 * d + 3) * Λ ^ (-4 * c)) * Λ / Λ ^ (4 - 4 * c) + 4 * Λ) / (layers H : ℝ) ≤ _
  have h3 := cube_le_R (d := d) H
  have h4 : Λ ^ (-14 * c) ≤ Λ ^ (1 - 4 * c) := H.le (by omega)
  have h5 : (Λ ^ (-14 * c) + (2 * d + 3) * Λ ^ (-4 * c)) * Λ / Λ ^ (4 - 4 * c) ≤ 1 := by
    rw [div_le_one (H.P_pos _)]
    calc _ ≤ (2 * Λ ^ (1 - 4 * c)) * Λ := by gcongr; linarith
      _ = 2 * (Λ ^ (1 - 4 * c) * Λ ^ (1 : ℤ)) := by rw [zpow_one]; ring
      _ = 2 * Λ ^ (2 - 4 * c) := by rw [H.mul]; congr 2; ring
      _ ≤ _ := H.const2 (by norm_num) (by omega)
  have h6 : (Λ ^ (-14 * c) + (2 * d + 3) * Λ ^ (-4 * c)) * Λ / Λ ^ (4 - 4 * c) + 4 * Λ ≤ Λ ^ (2 : ℤ) := by
    have := H.const2 (k := 5) (by norm_num) (show (1 : ℤ) + 1 ≤ 2 by norm_num)
    rw [zpow_one] at this
    linarith [H.hΛ]
  have h7 : 0 < Λ ^ (-14 * c) + (2 * d + 3) * Λ ^ (-4 * c) := by
    have := H.P_pos (-14 * c); have := H.P_pos (-4 * c); positivity
  have hω := H.P_pos (4 - 4 * c)
  rw [div_eq_mul_one_div]
  calc _ ≤ Λ ^ (2 : ℤ) * Λ ^ (6 - 4 * c) :=
        mul_le_mul h6 h2 (by positivity) (H.P_pos _).le
    _ = _ := by rw [H.mul]; congr 1; ring

lemma lostVol_le : (S.setup H hχ hm).lostVol ≤ Λ ^ (2 - c) := by
  have hΛ := H.pos
  have hT := T_pos H
  have hcp := H.P_pos c
  change Λ * ((d + 1) * (2 * Λ ^ (-5 * c) / Λ ^ (-4 * c)) + d * (2 * T H / (T H * Λ ^ c))) ≤ _
  have e1 : 2 * Λ ^ (-5 * c) / Λ ^ (-4 * c) = 2 * Λ ^ (-c) := by
    rw [mul_div_assoc, H.div]; congr 2; ring
  have e2 : 2 * T H / (T H * Λ ^ c) = 2 * Λ ^ (-c) := by
    rw [zpow_neg]; field_simp
  rw [e1, e2]
  calc _ = (4 * d + 2) * (Λ ^ (1 : ℤ) * Λ ^ (-c)) := by rw [zpow_one]; ring
    _ = (4 * d + 2) * Λ ^ (1 - c) := by rw [H.mul]; congr 2
    _ ≤ _ := H.const (by linarith [H.hd, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by omega)

lemma errMean_le : (S.setup H hχ hm).errMean ≤ n * Λ ^ (17 - c) := by
  have hc := H.hc
  have hΛ := H.pos
  have hn := H.n_pos
  have hb := S.bandVol_le H hχ hm
  have hP := H.P_pos
  change 2 * (Λ * n) * (S.setup H hχ hm).bandVol +
    Λ * n / Λ ^ (-13 * c - 3) * (2 * Λ ^ (6 - 16 * c) * Λ + Λ ^ (-14 * c) * Λ +
      Λ / ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ)) +
    Λ * n * Λ * (4 * Λ ^ (3 - 4 * c) + (2 * Λ ^ (3 - 4 * c) + Λ ^ (1 - c)) * Λ ^ (2 : ℤ) +
      4 * (Λ ^ (1 + 10 * c) + 1) * (Λ ^ (4 - 12 * c)) ^ 2 / Λ ^ (-13 * c - 3)) ≤ _
  have e0 : Λ * n = n * Λ ^ (1 : ℤ) := by rw [zpow_one]; ring
  have t1 : 2 * (Λ * n) * (S.setup H hχ hm).bandVol ≤ n * Λ ^ (15 - c) := by
    calc _ ≤ 2 * (Λ * n) * Λ ^ (8 - 4 * c) := by gcongr
      _ = n * (2 * (Λ ^ (1 : ℤ) * Λ ^ (8 - 4 * c))) := by rw [zpow_one]; ring
      _ = n * (2 * Λ ^ (9 - 4 * c)) := by rw [H.mul]; congr 3; ring
      _ ≤ _ := by gcongr; exact H.const2 (by norm_num) (by omega)
  have t2 : Λ * n / Λ ^ (-13 * c - 3) * (2 * Λ ^ (6 - 16 * c) * Λ + Λ ^ (-14 * c) * Λ +
      Λ / ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ)) ≤ n * Λ ^ (15 - c) := by
    have a1 : Λ * n / Λ ^ (-13 * c - 3) = n * Λ ^ (13 * c + 4) := by
      rw [e0, mul_div_assoc, H.div]; congr 2; ring
    have a2 : 2 * Λ ^ (6 - 16 * c) * Λ + Λ ^ (-14 * c) * Λ + Λ / ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) ≤
        4 * Λ ^ (1 - 14 * c) := by
      have b1 : Λ ^ (6 - 16 * c) ≤ Λ ^ (-14 * c) := H.le (by omega)
      have b2 := (m_bounds H).1
      have b3 : Λ ^ (1 - 14 * c) = Λ ^ (-14 * c) * Λ := by
        rw [show 1 - 14 * c = -14 * c + 1 by ring, zpow_add₀ hΛ.ne', zpow_one]
      rw [b3, div_eq_mul_one_div]
      nlinarith
    rw [a1]
    calc _ ≤ n * Λ ^ (13 * c + 4) * (4 * Λ ^ (1 - 14 * c)) := by gcongr
      _ = n * (4 * (Λ ^ (13 * c + 4) * Λ ^ (1 - 14 * c))) := by ring
      _ = n * (4 * Λ ^ (5 - c)) := by rw [H.mul]; congr 3; ring
      _ ≤ _ := by gcongr; exact H.const2 (by norm_num) (by omega)
  have t3 : Λ * n * Λ * (4 * Λ ^ (3 - 4 * c) + (2 * Λ ^ (3 - 4 * c) + Λ ^ (1 - c)) * Λ ^ (2 : ℤ) +
      4 * (Λ ^ (1 + 10 * c) + 1) * (Λ ^ (4 - 12 * c)) ^ 2 / Λ ^ (-13 * c - 3)) ≤ n * Λ ^ (16 - c) := by
    have a0 : Λ * n * Λ = n * Λ ^ (2 : ℤ) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
    have a1 : 4 * Λ ^ (3 - 4 * c) ≤ 4 * Λ ^ (13 - c) := by gcongr ?_ * ?_; exact H.le (by omega)
    have a2 : (2 * Λ ^ (3 - 4 * c) + Λ ^ (1 - c)) * Λ ^ (2 : ℤ) ≤ 3 * Λ ^ (13 - c) := by
      have : Λ ^ (3 - 4 * c) ≤ Λ ^ (1 - c) := H.le (by omega)
      calc _ ≤ (3 * Λ ^ (1 - c)) * Λ ^ (2 : ℤ) := by gcongr; linarith
        _ = 3 * Λ ^ (3 - c) := by rw [mul_assoc, H.mul]; congr 2; ring
        _ ≤ _ := by gcongr ?_ * ?_; exact H.le (by omega)
    have a3 : 4 * (Λ ^ (1 + 10 * c) + 1) * (Λ ^ (4 - 12 * c)) ^ 2 / Λ ^ (-13 * c - 3) ≤
        8 * Λ ^ (13 - c) := by
      have b1 : (1 : ℝ) ≤ Λ ^ (1 + 10 * c) := by
        simpa using H.le (show (0 : ℤ) ≤ 1 + 10 * c by omega)
      have b2 : (Λ ^ (4 - 12 * c)) ^ 2 = Λ ^ (8 - 24 * c) := by
        rw [← zpow_natCast (Λ ^ (4 - 12 * c)) 2, ← zpow_mul]; congr 1; push_cast; ring
      rw [b2, mul_div_assoc, H.div]
      calc _ ≤ 4 * (2 * Λ ^ (1 + 10 * c)) * Λ ^ (8 - 24 * c - (-13 * c - 3)) := by
            gcongr
            linarith
        _ = 8 * (Λ ^ (1 + 10 * c) * Λ ^ (8 - 24 * c - (-13 * c - 3))) := by ring
        _ ≤ _ := by rw [H.mul]; gcongr ?_ * ?_; exact H.le (by omega)
    rw [a0]
    calc _ ≤ n * Λ ^ (2 : ℤ) * (15 * Λ ^ (13 - c)) := by gcongr; linarith
      _ = n * (15 * (Λ ^ (2 : ℤ) * Λ ^ (13 - c))) := by ring
      _ = n * (15 * Λ ^ (15 - c)) := by rw [H.mul]; congr 3; ring
      _ ≤ _ := by gcongr; exact H.const2 (by norm_num) (by omega)
  have u1 : Λ ^ (15 - c) ≤ Λ ^ (16 - c) := H.le (by omega)
  have u2 := H.const2 (k := 3) (by norm_num) (show 16 - c + 1 ≤ 17 - c by omega)
  have := mul_le_mul_of_nonneg_left u1 hn.le
  have := mul_le_mul_of_nonneg_left u2 hn.le
  linarith

/-- **All the errors.** -/
lemma err_le {h : ℝ} (hh : 0 ≤ h) (hlog : (14 * c + 5) * Real.log Λ ≤ Λ) (hlogn : Real.log n ≤ Λ)
    (hn1 : 1 ≤ n) : (S.setup H hχ hm).err (Λ * n) h ≤ n * Λ ^ (18 - c) + h * Λ ^ (3 : ℤ) := by
  have hc := H.hc
  have hΛ := H.pos
  have hn := H.n_pos
  have hP := H.P_pos
  have hΛ1 : 1 ≤ Λ := by linarith [H.hΛ]
  have hl0 : 0 ≤ Real.log Λ := Real.log_nonneg hΛ1
  have hc' : (25 : ℝ) ≤ c := by exact_mod_cast hc
  have key : ∀ x : ℝ, 0 < x → x ≤ Λ ^ (14 * c + 1) → Real.log (x * (2 * (Λ * n))) ≤ Λ ^ (2 : ℤ) := by
    intro x hx hx'
    have h1 : x * (2 * (Λ * n)) ≤ Λ ^ (14 * c + 3) * n := by
      have h2 := H.const2 (k := 2) (by norm_num) (show 14 * c + 2 + 1 ≤ 14 * c + 3 by omega)
      calc _ ≤ Λ ^ (14 * c + 1) * (2 * (Λ * n)) := by gcongr
        _ = 2 * (Λ ^ (14 * c + 1) * Λ ^ (1 : ℤ)) * n := by rw [zpow_one]; ring
        _ = 2 * Λ ^ (14 * c + 2) * n := by rw [H.mul]; congr 3; ring
        _ ≤ _ := by gcongr
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_mul (hP _).ne' hn.ne', Real.log_zpow]
    push_cast
    have h3 : (14 * (c : ℝ) + 3) * Real.log Λ ≤ Λ := le_trans (by gcongr; norm_num) hlog
    have h4 := H.const2 (k := 2) (by norm_num) (show (1 : ℤ) + 1 ≤ 2 by norm_num)
    rw [zpow_one] at h4
    linarith
  have hmb := m_bounds H
  have hmb' := m'_bounds H
  have hm0 : (0 : ℝ) < ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.ceil_pos.2 (hP _)
  have hm0' : (0 : ℝ) < ((⌈8 / Λ ^ (4 - 4 * c)⌉₊ : ℕ) : ℝ) := by
    have := hP (4 - 4 * c)
    exact_mod_cast Nat.ceil_pos.2 (by positivity)
  have k1 := key _ hm0 hmb.2
  have k2 := key _ hm0' (hmb'.2.trans (H.le (by omega)))
  have k3 := key 1 one_pos (by simpa using H.le (show (0 : ℤ) ≤ 14 * c + 1 by omega))
  rw [one_mul] at k3
  have hb := S.bandVol_le H hχ hm
  have hl := S.lostVol_le H hχ hm
  have he := S.errMean_le H hχ hm
  have hb0 := (S.setup H hχ hm).bandVol_nonneg
  have hl0 := (S.setup H hχ hm).lostVol_nonneg
  change (S.setup H hχ hm).errMean + 10 * h * Real.log (((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (2 * (Λ * n))) +
    10 * h * Real.log (((⌈8 / Λ ^ (4 - 4 * c)⌉₊ : ℕ) : ℝ) * (2 * (Λ * n))) +
    (2 * (Λ * n) * ((S.setup H hχ hm).bandVol + (S.setup H hχ hm).lostVol) + h) *
      Real.log (2 * (Λ * n)) ≤ _
  have t1 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 10 * h)
  have t2 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 10 * h)
  have t3 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 2 * (Λ * n) * ((S.setup H hχ hm).bandVol + (S.setup H hχ hm).lostVol) + h)
  have t4 : 2 * (Λ * n) * ((S.setup H hχ hm).bandVol + (S.setup H hχ hm).lostVol) * Λ ^ (2 : ℤ) ≤
      n * Λ ^ (17 - c) := by
    have u1 : Λ ^ (8 - 4 * c) ≤ Λ ^ (2 - c) := H.le (by omega)
    calc _ ≤ 2 * (Λ * n) * (2 * Λ ^ (2 - c)) * Λ ^ (2 : ℤ) := by gcongr; linarith
      _ = n * (4 * (Λ ^ (1 : ℤ) * Λ ^ (2 - c) * Λ ^ (2 : ℤ))) := by rw [zpow_one]; ring
      _ = n * (4 * Λ ^ (5 - c)) := by rw [H.mul, H.mul]; congr 3; ring
      _ ≤ _ := by gcongr; exact H.const2 (by norm_num) (by omega)
  have u2 := mul_le_mul_of_nonneg_left (H.const2 (k := 2) (by norm_num)
    (show 17 - c + 1 ≤ 18 - c by omega)) hn.le
  have u3 := mul_le_mul_of_nonneg_left (H.const2 (k := 21) (by norm_num)
    (show (2 : ℤ) + 1 ≤ 3 by norm_num)) hh
  linarith

end Ceil

end UniverseBirth
