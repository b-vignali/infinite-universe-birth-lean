/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.Ceiling

/-!
# Ceilings: local estimates
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

namespace Ceil

variable {Λ n : ℝ} (S : Ceil d Λ n)

/-- The ceiling is almost affine. -/
lemma increment {R : ℝ} (hR : R ≤ 1 / Λ) {c : Mink d} (hc : c ∈ S.N) {z z' : Mink d}
    (hz : ‖z‖ ≤ R) (hz' : ‖z'‖ ≤ R) :
    |S.U (c + z') - S.U (c + z) - S.U' c (z' - z)| ≤ Λ * R * ‖z' - z‖ := by
  have hΛ := S.Λ_pos
  have mem : ∀ y : Mink d, ‖y‖ ≤ R → c + y ∈ Metric.closedBall c R := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hy
  have hform : ∀ x ∈ Metric.closedBall c R, ∃ y, x = c + y ∧ ‖y‖ ≤ R := fun x hx => ⟨x - c, by abel, by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hx⟩
  have := (convex_closedBall c R).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := S.U) (f' := S.U')
    (φ := S.U' c) (C := Λ * R) (fun x hx => by
      obtain ⟨y, rfl, hy⟩ := hform x hx
      exact (S.deriv c hc y (hy.trans hR)).hasFDerivWithinAt)
    (fun x hx => by
      obtain ⟨y, rfl, hy⟩ := hform x hx
      exact (S.deriv_lip c hc y (hy.trans hR)).trans (mul_le_mul_of_nonneg_left hy hΛ.le))
    (mem z hz) (mem z' hz')
  rwa [show c + z' - (c + z) = z' - z by abel, Real.norm_eq_abs] at this

lemma grad_le {c : Mink d} (hc : c ∈ S.N) (z : Mink d) : |S.U' c z| ≤ 3 * Λ ^ 2 * ‖z‖ := by
  have hΛ := S.Λ_pos
  have hσ : 0 < S.σ c := lt_of_lt_of_le (by positivity) (S.σ_ge c hc)
  rw [S.grad c hc, abs_mul, abs_of_pos hσ]
  have h1 : |(boost (-(S.p c)) z).t| ≤ 3 * Λ * ‖z‖ := by
    refine (norm_fst_le (boost (-(S.p c)) z : ℝ × EuclideanSpace ℝ (Fin d))).trans
      ((norm_boost_le _ _).trans ?_)
    rw [lf_neg]
    have := S.p_le c hc
    gcongr
  calc S.σ c * |(boost (-(S.p c)) z).t| ≤ Λ * (3 * Λ * ‖z‖) :=
        mul_le_mul (S.σ_le c hc) h1 (abs_nonneg _) hΛ.le
    _ = _ := by ring

lemma osc {R : ℝ} (hR : R ≤ 1 / Λ) {c : Mink d} (hc : c ∈ S.N) {z : Mink d} (hz : ‖z‖ ≤ R) :
    |S.U (c + z) - S.U c| ≤ 4 * Λ ^ 2 * R := by
  have hΛ := S.Λ_pos
  have hΛ1 := S.one_le_Λ
  have hR0 := (norm_nonneg z).trans hz
  have h1 := S.increment hR hc (z := 0) (by rwa [norm_zero]) hz
  rw [add_zero, sub_zero] at h1
  have h2 := S.grad_le hc z
  have h3 : 3 * Λ ^ 2 * ‖z‖ ≤ 3 * Λ ^ 2 * R := by gcongr
  have h4 : Λ * R * ‖z‖ ≤ Λ ^ 2 * R := by
    have : R * Λ ≤ 1 := by rwa [le_div_iff₀ hΛ] at hR
    calc Λ * R * ‖z‖ ≤ 1 * R := mul_le_mul (by linarith) hz (norm_nonneg _) zero_le_one
      _ ≤ _ := by gcongr; nlinarith
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma ϱ_pos (hn : 0 < n) {c : Mink d} (hc : c ∈ S.N) : 0 < S.ϱ c :=
  lt_of_lt_of_le (div_pos hn S.Λ_pos) (S.ϱ_ge c hc)

/-- The local data. -/
lemma nice (hn : 0 < n) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / Λ) (hη : Λ ^ 2 * R ≤ 1 / 2) :
    Nice S.U S.μ S.A S.N S.ϱ S.σ S.p R (Λ * R ^ 2) (Λ ^ 2 * R) (n / Λ) (Λ * n) (1 / Λ) Λ := by
  have hΛ := S.Λ_pos
  have hvar : ∀ c ∈ S.N, ∀ z ∈ Metric.closedBall c R, |S.ϱ z - S.ϱ c| ≤ Λ ^ 2 * R * S.ϱ c := by
    intro c hc z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := S.ϱ_lip c hc (z - c) (hz.trans hR)
    rw [add_sub_cancel] at h1
    have h2 := S.ϱ_ge c hc
    rw [div_le_iff₀ hΛ] at h2
    have h3 := S.ϱ_pos hn hc
    calc _ ≤ Λ * n * ‖z - c‖ := h1
      _ ≤ Λ * (S.ϱ c * Λ) * R := by gcongr
      _ = _ := by ring
  refine ⟨S.measN, ?_, fun v hv c h => S.thick v hv c (h.trans hR), S.ϱ_meas, S.σ_meas, S.p_meas,
    by positivity, hη, by positivity, by positivity, by positivity, S.ϱ_ge, S.ϱ_le, S.σ_ge, S.σ_le,
    fun c hc z hz => ?_, fun c hc E hE hEm => ?_, fun c hc E hE hEm => ?_⟩
  · exact (Metric.isBounded_closedBall (x := (0 : Mink d)) (r := S.rA + 1)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; exact S.N_bdd z hz
  · have h1 := S.increment hR hc (z := 0) (by rwa [norm_zero]) hz
    rw [add_zero, sub_zero, S.grad c hc] at h1
    refine h1.trans ?_
    rw [pow_two, ← mul_assoc]; gcongr
  · rw [S.dens E hEm (fun z hz => ⟨c, hc, by
      have := hE hz; rw [Metric.mem_closedBall, dist_eq_norm] at this; exact this.trans hR⟩), ← setLIntegral_const]
    refine setLIntegral_mono' hEm fun z hz => ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 (hvar c hc z (hE hz))).1
    linarith
  · rw [S.dens E hEm (fun z hz => ⟨c, hc, by
      have := hE hz; rw [Metric.mem_closedBall, dist_eq_norm] at this; exact this.trans hR⟩), ← setLIntegral_const]
    refine setLIntegral_mono' hEm fun z hz => ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 (hvar c hc z (hE hz))).2
    linarith

/-- The factor of the frames is comparable to `dil d n`. -/
lemma dil_bounds (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) {c : Mink d} (hc : c ∈ S.N) :
    (∀ q, (1 - η) * S.ϱ c ≤ q → dil d q ≤ 2 * Λ * dil d n) ∧
    dil d n / (2 * Λ) ≤ dil d ((1 - η) * S.ϱ c) ∧ dil d n / (2 * Λ) ≤ dil d ((1 + η) * S.ϱ c) := by
  have hΛ := S.Λ_pos
  have hΛ1 := S.one_le_Λ
  have hϱ := S.ϱ_pos hn hc
  have h1 := S.ϱ_ge c hc
  have h2 := S.ϱ_le c hc
  have h3 : n / (2 * Λ) ≤ (1 - η) * S.ϱ c := by
    have : n / (2 * Λ) = 1 / 2 * (n / Λ) := by field_simp
    rw [this]; exact mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  have h4 : (1 + η) * S.ϱ c ≤ 2 * Λ * n := by
    calc _ ≤ 2 * (Λ * n) := mul_le_mul (by linarith) h2 hϱ.le (by norm_num)
      _ = _ := by ring
  have h5 : dil d n / (2 * Λ) ≤ dil d (2 * Λ * n) := by
    rw [div_le_iff₀' (by positivity)]
    exact (dil_mul hn (by linarith)).1
  refine ⟨fun q hq => ?_, h5.trans (dil_le (mul_pos (by linarith) hϱ) ?_),
    h5.trans (dil_le (mul_pos (by linarith) hϱ) h4)⟩
  · exact (dil_le (by positivity) (h3.trans hq)).trans (dil_mul hn (by linarith)).2
  · refine le_trans ?_ h4
    exact mul_le_mul_of_nonneg_right (by linarith) hϱ.le

/-- Size of a small box in the rest frame. -/
lemma frame_le (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) {c : Mink d} (hc : c ∈ S.N)
    {q : ℝ} (hq : (1 - η) * S.ϱ c ≤ q) (z : Mink d) :
    ‖frame q (S.p c) z‖ ≤ 6 * Λ ^ 2 * dil d n * ‖z‖ := by
  have hΛ := S.Λ_pos
  have hϱ := S.ϱ_pos hn hc
  have hq0 : 0 < q := lt_of_lt_of_le (mul_pos (by linarith) hϱ) hq
  rw [frame_eq, norm_smul, Real.norm_of_nonneg (dil_pos hq0).le]
  have h1 := (S.dil_bounds hn hη hη2 hc).1 q hq
  have h2 := norm_boost_le (S.p c) z
  have h3 : 3 * lf (S.p c) * ‖z‖ ≤ 3 * Λ * ‖z‖ := by have := S.p_le c hc; gcongr
  calc _ ≤ 2 * Λ * dil d n * (3 * Λ * ‖z‖) :=
        mul_le_mul h1 (h2.trans h3) (norm_nonneg _) (by have := dil_pos (d := d) hn; positivity)
    _ = _ := by ring

end Ceil

end UniverseBirth
