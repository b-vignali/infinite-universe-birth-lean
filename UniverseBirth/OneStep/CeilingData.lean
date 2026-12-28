/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.CeilingConstants

/-!
# Ceilings: the data of one step
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

namespace Ceil

variable {C Λ n : ℝ} {c : ℤ} (S : Ceil d Λ n) (H : Num d C Λ n c)

/-- The time of a small box. -/
noncomputable def T (_ : Num d C Λ n c) : ℝ := Λ ^ (-13 * c) / dil d n

include H

lemma T_pos : 0 < T H := div_pos (H.P_pos _) (dil_pos H.n_pos)

lemma dil_T : dil d n * T H = Λ ^ (-13 * c) := mul_div_cancel₀ _ (dil_pos H.n_pos).ne'

lemma R_le : Λ ^ (1 - 4 * c) ≤ 1 / Λ := by
  have := H.hc
  rw [one_div, ← zpow_neg_one]; exact H.le (by omega)

lemma η_eq : Λ ^ 2 * Λ ^ (1 - 4 * c) = Λ ^ (3 - 4 * c) := by
  rw [← zpow_natCast Λ 2, H.mul]; congr 1; push_cast; ring

lemma η_le : Λ ^ (3 - 4 * c) ≤ 1 / 2 := by
  have := H.hc
  have h := H.const2 (k := 2) (by norm_num) (show 3 - 4 * c + 1 ≤ 0 by omega)
  rw [zpow_zero] at h; linarith

lemma κ_eq : Λ * (Λ ^ (1 - 4 * c)) ^ 2 = Λ ^ (3 - 8 * c) := by
  rw [← zpow_natCast (Λ ^ (1 - 4 * c)) 2, ← zpow_mul]
  nth_rw 1 [← zpow_one Λ]
  rw [H.mul]; congr 1; push_cast; ring

lemma nice' : Nice S.U S.μ S.A S.N S.ϱ S.σ S.p (Λ ^ (1 - 4 * c)) (Λ ^ (3 - 8 * c)) (Λ ^ (3 - 4 * c))
    (n / Λ) (Λ * n) (1 / Λ) Λ := by
  have h := S.nice H.n_pos (H.P_pos (1 - 4 * c)).le (R_le H) (by rw [η_eq H]; exact η_le H)
  rwa [η_eq H, κ_eq H] at h

lemma wid_bounds {z : Mink d} (hz : z ∈ S.N) :
    Λ ^ (-13 * c - 3) ≤ wid d (T H) (Λ ^ (3 - 4 * c)) S.ϱ S.σ z ∧
    Λ ^ (-13 * c - 3) ≤ S.σ z * (dil d ((1 + Λ ^ (3 - 4 * c)) * S.ϱ z) * T H) ∧
    wid d (T H) (Λ ^ (3 - 4 * c)) S.ϱ S.σ z ≤ Λ ^ (-13 * c + 3) ∧
    S.σ z * (dil d ((1 + Λ ^ (3 - 4 * c)) * S.ϱ z) * T H) ≤ Λ ^ (-13 * c + 3) := by
  have hΛ := H.pos
  have hη := (H.P_pos (3 - 4 * c)).le
  have hT := T_pos H
  have hσ0 : 0 < S.σ z := lt_of_lt_of_le (by positivity) (S.σ_ge z hz)
  have hϱ := S.ϱ_pos H.n_pos hz
  obtain ⟨h1, h2, h3⟩ := S.dil_bounds H.n_pos hη (η_le H) hz
  have low : ∀ x, dil d n / (2 * Λ) ≤ x → Λ ^ (-13 * c - 3) ≤ S.σ z * (x * T H) := fun x hx => by
    have e1 : 1 / Λ * (dil d n / (2 * Λ) * T H) = Λ ^ (-13 * c) / (2 * Λ ^ 2) := by
      rw [← dil_T H]; field_simp
    have e2 : Λ ^ (-13 * c - 3) ≤ Λ ^ (-13 * c) / (2 * Λ ^ 2) := by
      rw [le_div_iff₀ (by positivity), ← zpow_natCast Λ 2]
      have := H.const2 (k := 2) (by norm_num) (show -13 * c - 1 + 1 ≤ -13 * c by omega)
      calc _ = 2 * (Λ ^ (-13 * c - 3) * Λ ^ ((2 : ℕ) : ℤ)) := by ring
        _ = 2 * Λ ^ (-13 * c - 1) := by rw [H.mul]; congr 2; push_cast; ring
        _ ≤ _ := this
    rw [← e1] at e2
    refine e2.trans (mul_le_mul (S.σ_ge z hz) (mul_le_mul_of_nonneg_right hx hT.le) ?_ hσ0.le)
    have := dil_pos (d := d) H.n_pos; positivity
  have high : ∀ x, 0 ≤ x → x ≤ 2 * Λ * dil d n → S.σ z * (x * T H) ≤ Λ ^ (-13 * c + 3) := fun x h0 hx => by
    calc S.σ z * (x * T H) ≤ Λ * (2 * Λ * dil d n * T H) :=
          mul_le_mul (S.σ_le z hz) (mul_le_mul_of_nonneg_right hx hT.le) (by positivity) hΛ.le
      _ = 2 * (Λ ^ ((2 : ℕ) : ℤ) * Λ ^ (-13 * c)) := by rw [← dil_T H, zpow_natCast]; ring
      _ = 2 * Λ ^ (-13 * c + 2) := by rw [H.mul]; congr 2; push_cast; ring
      _ ≤ _ := H.const2 (by norm_num) (by omega)
  have hp1 : 0 < (1 - Λ ^ (3 - 4 * c)) * S.ϱ z := mul_pos (by linarith [η_le H]) hϱ
  have hp2 : 0 < (1 + Λ ^ (3 - 4 * c)) * S.ϱ z := mul_pos (by linarith) hϱ
  refine ⟨low _ h2, low _ h3, high _ (dil_pos hp1).le (h1 _ le_rfl), high _ (dil_pos hp2).le (h1 _ ?_)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) hϱ.le

lemma frame_small {z : Mink d} (hz : z ∈ S.N) {q : ℝ} (hq : (1 - Λ ^ (3 - 4 * c)) * S.ϱ z ≤ q)
    {y : Mink d} (hy : y.t ∈ Icc 0 (T H))
    (hy' : ∀ i, y.x i ∈ Icc (-(T H * Λ ^ c / 2)) (T H * Λ ^ c / 2)) :
    ‖frame q (S.p z) y‖ ≤ Λ ^ (4 - 12 * c) := by
  have hΛ := H.pos
  have hc := H.hc
  have hT := T_pos H
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hℓ : 0 < T H * Λ ^ c := mul_pos hT (H.P_pos _)
  have h1 : (1 : ℝ) ≤ Λ ^ c := by simpa using H.le (show (0 : ℤ) ≤ c by omega)
  have hn : ‖y‖ ≤ (d + 1) * (T H * Λ ^ c) := by
    refine max_le ?_ ?_
    · change ‖y.t‖ ≤ _
      rw [Real.norm_of_nonneg hy.1]
      calc y.t ≤ 1 * (T H * 1) := by linarith [hy.2]
        _ ≤ _ := by gcongr; linarith
    · change ‖y.x‖ ≤ _
      have h3 : ‖y.x‖ ≤ ∑ i, ‖y.x i‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_left (by positivity) |>.2 ?_ |>.trans le_rfl
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
      refine h3.trans ((Finset.sum_le_card_nsmul _ _ (T H * Λ ^ c) fun i _ => ?_).trans ?_)
      · rw [Real.norm_eq_abs, abs_le]; have := hy' i; constructor <;> linarith [this.1, this.2]
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr; linarith
  refine (S.frame_le H.n_pos (H.P_pos _).le (η_le H) hz hq y).trans ?_
  have h2 := dil_pos (d := d) H.n_pos
  calc 6 * Λ ^ 2 * dil d n * ‖y‖ ≤ 6 * Λ ^ 2 * dil d n * ((d + 1) * (T H * Λ ^ c)) := by gcongr
    _ = (6 * (d + 1)) * ((dil d n * T H) * (Λ ^ ((2 : ℕ) : ℤ) * Λ ^ c)) := by rw [zpow_natCast]; ring
    _ = (6 * (d + 1)) * Λ ^ (2 - 12 * c) := by
        rw [dil_T H, H.mul, H.mul]; congr 2; push_cast; ring
    _ ≤ _ := H.const (by linarith [H.hd]) (by omega)

lemma ω_le : Λ ^ (4 - 4 * c) ≤ 1 / Λ ^ 3 := by
  have := H.hc
  rw [one_div, ← zpow_natCast Λ 3, ← zpow_neg]; exact H.le (by push_cast; omega)

/-- The number of layers. -/
noncomputable def layers (_ : Num d C Λ n c) : ℕ := ⌊1 / (8 * Λ * Λ ^ (4 - 4 * c))⌋₊

lemma layers_bounds : 0 < layers H ∧ (layers H : ℝ) * Λ ^ (4 - 4 * c) ≤ 1 / (8 * Λ) ∧
    1 / (layers H : ℝ) ≤ Λ ^ (6 - 4 * c) := by
  have hΛ := H.pos
  have hω := H.P_pos (4 - 4 * c)
  set y := 1 / (8 * Λ * Λ ^ (4 - 4 * c)) with hy
  have hc := H.hc
  have hy2 : 2 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    have := H.const2 (k := 16) (by norm_num) (show 5 - 4 * c + 1 ≤ 0 by omega)
    rw [zpow_zero] at this
    calc 2 * (8 * Λ * Λ ^ (4 - 4 * c)) = 16 * (Λ ^ (1 : ℤ) * Λ ^ (4 - 4 * c)) := by rw [zpow_one]; ring
      _ = 16 * Λ ^ (5 - 4 * c) := by rw [H.mul]; congr 2; ring
      _ ≤ 1 := this
  have h1 : (layers H : ℝ) ≤ y := Nat.floor_le (by linarith)
  have h2 : y - 1 < layers H := by have := Nat.lt_floor_add_one y; change y - 1 < (⌊y⌋₊ : ℝ); linarith
  have h3 : y / 2 ≤ layers H := by linarith
  refine ⟨by exact_mod_cast (by linarith : (0 : ℝ) < layers H), ?_, ?_⟩
  · calc _ ≤ y * Λ ^ (4 - 4 * c) := mul_le_mul_of_nonneg_right h1 hω.le
      _ = _ := by rw [hy]; field_simp
  · calc 1 / (layers H : ℝ) ≤ 1 / (y / 2) := by gcongr
      _ = 16 * (Λ ^ (1 : ℤ) * Λ ^ (4 - 4 * c)) := by rw [hy, zpow_one]; field_simp; ring
      _ = 16 * Λ ^ (5 - 4 * c) := by rw [H.mul]; congr 2; ring
      _ ≤ _ := H.const2 (by norm_num) (by omega)

lemma m_bounds : 1 / ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) ≤ Λ ^ (-14 * c) ∧
    ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) ≤ Λ ^ (14 * c + 1) := by
  have h0 := H.P_pos (14 * c)
  have h1 := Nat.le_ceil (Λ ^ (14 * c))
  have h2 := Nat.ceil_lt_add_one h0.le
  constructor
  · rw [neg_mul, zpow_neg, ← one_div]; gcongr
  · have h3 : (1 : ℝ) ≤ Λ ^ (14 * c) := by simpa using H.le (show (0 : ℤ) ≤ 14 * c by have := H.hc; omega)
    have h4 := H.const2 (k := 2) (by norm_num) (show 14 * c + 1 ≤ 14 * c + 1 by omega)
    linarith

lemma m'_bounds : 8 ≤ ((⌈8 / Λ ^ (4 - 4 * c)⌉₊ : ℕ) : ℝ) * Λ ^ (4 - 4 * c) ∧
    ((⌈8 / Λ ^ (4 - 4 * c)⌉₊ : ℕ) : ℝ) ≤ Λ ^ (4 * c) := by
  have h0 := H.P_pos (4 - 4 * c)
  have h1 := Nat.le_ceil (8 / Λ ^ (4 - 4 * c))
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 8 / Λ ^ (4 - 4 * c) by positivity)
  have hc := H.hc
  constructor
  · rwa [div_le_iff₀ h0] at h1
  · have h3 : 8 / Λ ^ (4 - 4 * c) = 8 * Λ ^ (4 * c - 4) := by
      rw [div_eq_mul_inv, ← zpow_neg]; congr 2; ring
    have h4 : (1 : ℝ) ≤ Λ ^ (4 * c - 4) := by simpa using H.le (show (0 : ℤ) ≤ 4 * c - 4 by omega)
    have h5 := H.const2 (k := 9) (by norm_num) (show 4 * c - 4 + 1 ≤ 4 * c by omega)
    linarith

end Ceil

end UniverseBirth
