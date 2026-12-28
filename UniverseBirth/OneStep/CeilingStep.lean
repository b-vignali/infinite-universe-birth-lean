/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.PoissonExistence
public import UniverseBirth.OneStep.CeilingErrors

/-!
# One step
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace UniverseBirth

open Mink

variable {d : ℕ}

namespace Ceil

variable {C Λ n : ℝ} {c : ℤ} (S : Ceil d Λ n) (H : Num d C Λ n c)

include H in
/-- The entropy of a small box. -/
lemma hL {Ω' : Type*} [MeasurableSpace Ω'] {Pr' : Measure Ω'} [IsProbabilityMeasure Pr']
    {P' : Ω' → Set (Mink d)} (hP' : IsPoissonProcess volume Pr' P')
    (hlog : (14 * c + 5) * Real.log Λ ≤ Λ) (hlogn : Real.log n ≤ Λ)
    (hn : Λ ^ (13 * c * (d + 1)) ≤ n) {z : Mink d} (hz : z ∈ S.N) :
    -Λ ^ (2 : ℤ) ≤ Real.log (S.σ z * (dil d ((1 + Λ ^ (3 - 4 * c)) * S.ϱ z) * T H)) +
      (∫ ω, Real.log (Z (P' ω ∩ box (T H) (T H * Λ ^ c))) ∂Pr') / (T H * (T H * Λ ^ c) ^ d) := by
  have hc := H.hc
  have hΛ := H.pos
  have hn0 := H.n_pos
  have hT := T_pos H
  have hP := H.P_pos
  have hℓ : 0 < T H * Λ ^ c := mul_pos hT (hP _)
  have hlΛ : 0 ≤ Real.log Λ := Real.log_nonneg (by linarith [H.hΛ])
  set K := T H * (T H * Λ ^ c) ^ d with hK
  have hK0 : 0 < K := by positivity
  have hvol : volume (box (T H) (T H * Λ ^ c) : Set (Mink d)) = ENNReal.ofReal K := by
    rw [volume_box, hK, ← ENNReal.ofReal_pow hℓ.le, ← ENNReal.ofReal_mul hT.le]
  have hdil : dil d n ^ (d + 1) = n⁻¹ := by
    rw [dil, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg_one]
    congr 1; push_cast; field_simp
  have hKe : K = n * Λ ^ (-13 * c * (d + 1) + c * d) := by
    have e1 : T H = Λ ^ (-13 * c) / dil d n := rfl
    have hdp := dil_pos (d := d) hn0
    rw [hK, mul_pow, ← mul_assoc, ← pow_succ', e1, div_pow, hdil, ← zpow_natCast (Λ ^ (-13 * c)) (d + 1),
      ← zpow_natCast (Λ ^ c) d, ← zpow_mul, ← zpow_mul, div_inv_eq_mul, mul_right_comm, H.mul, mul_comm]
    push_cast; rfl
  have hd0 : (0 : ℤ) ≤ d := by positivity
  have hKn : K ≤ n := by
    rw [hKe]
    refine mul_le_of_le_one_right hn0.le (H.le_one ?_)
    nlinarith
  have hK1 : 1 ≤ K := by
    rw [hKe]
    calc (1 : ℝ) ≤ Λ ^ (c * d) := by simpa using H.le (show (0 : ℤ) ≤ c * d by positivity)
      _ = Λ ^ (13 * c * (d + 1)) * Λ ^ (-13 * c * (d + 1) + c * d) := by
        rw [H.mul]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (hP _).le
  have h1 := integral_logZ_ge hP' (measurableSet_box (T H) (T H * Λ ^ c)) (volume_box_lt_top _ _)
    (by rw [hvol, ENNReal.toReal_ofReal hK0.le]; exact hK0)
  rw [hvol, ENNReal.toReal_ofReal hK0.le] at h1
  have h2 : -(Real.log n + 1) ≤
      (∫ ω, Real.log (Z (P' ω ∩ box (T H) (T H * Λ ^ c))) ∂Pr') / K := by
    rw [le_div_iff₀ hK0]
    have := Real.log_le_log hK0 hKn
    refine le_trans ?_ h1
    nlinarith
  have h3 := Real.log_le_log (hP _) (S.wid_bounds H hz).2.1
  rw [Real.log_zpow] at h3
  push_cast at h3
  have h4 : (13 * (c : ℝ) + 3) * Real.log Λ ≤ Λ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hlΛ) hlog
    have : (25 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have h5 := H.const2 (k := 3) (by norm_num) (show (1 : ℤ) + 1 ≤ 2 by norm_num)
  rw [zpow_one] at h5
  have := H.hΛ
  linarith

lemma exponent_ge {q : ℝ} {F : ℤ} (H : Num d C Λ n c) (hq4 : q ^ 4 = n) (hq0 : 0 ≤ q)
    (hqb : ∀ b : ℤ, b ≤ F + 4 → Λ ^ b ≤ q) (hF1 : 0 ≤ F) :
    1000 * q ≤ (q ^ 3) ^ 2 / (4 * (Λ * n)) := by
  have hΛ0 := H.pos
  have hn0 := H.n_pos
  have b2 := H.hΛ
  have h1 : 4000 * Λ ≤ q := by
    have := hqb 3 (by omega)
    have e : Λ ^ (3 : ℤ) = Λ * Λ * Λ := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
    rw [e] at this
    nlinarith
  rw [le_div_iff₀ (by positivity), ← hq4]
  have : 0 ≤ q ^ 5 := by positivity
  calc 1000 * q * (4 * (Λ * q ^ 4)) = q ^ 5 * (4000 * Λ) := by ring
    _ ≤ q ^ 5 * q := by gcongr
    _ = _ := by ring

lemma prob_small {q : ℝ} {F : ℤ} (H : Num d C Λ n c) (hq4 : q ^ 4 = n) (hq1 : 2000 ≤ q)
    (hqb : ∀ b : ℤ, b ≤ F + 4 → Λ ^ b ≤ q) (hF1 : 0 ≤ F) :
    ∀ x : ℝ, 0 ≤ x → x ≤ q →
      4 * Real.exp (-((q ^ 3) ^ 2 / (4 * (Λ * n)))) * (1300 * x ^ 2 * (Λ * n) ^ 4) ≤ 1 := by
  have hΛ0 := H.pos
  have hn0 := H.n_pos
  have hq0 : 0 ≤ q := by linarith
  have hy := exponent_ge H hq4 hq0 hqb hF1
  have hexp : ∀ y : ℝ, 0 < y → y ≤ Real.exp y := fun y _ => by linarith [Real.add_one_le_exp y]
  intro x hx hxq
  have h1 : 1300 * x ^ 2 * (Λ * n) ^ 4 ≤ q * q ^ 2 * (q * q ^ 4) ^ 4 := by
    rw [← hq4]
    have := hqb 1 (by omega)
    rw [zpow_one] at this
    gcongr; linarith
  have h2 : q * q ^ 2 * (q * q ^ 4) ^ 4 = q ^ 23 := by ring
  have h3 : q ^ 23 ≤ Real.exp (23 * q) := by
    rw [show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq0 (hexp q (by linarith)) _
  have h4 : (4 : ℝ) ≤ Real.exp q := by linarith [hexp q (by linarith)]
  calc _ ≤ Real.exp q * Real.exp (-(1000 * q)) * Real.exp (23 * q) := by
        rw [h2] at h1
        gcongr
        exact h1.trans h3
    _ = Real.exp (-(976 * q)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

lemma level_ok (H : Num d C Λ n c) : 1 / (8 * Λ) + Λ ^ (4 - 4 * c) + (layers H : ℝ) * Λ ^ (4 - 4 * c) +
    1 / (8 * Λ) + 1 / ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) ≤ 1 / Λ / 2 := by
  have hΛ0 := H.pos
  have hc0 := H.hc
  have hmb := m_bounds H
  have h1 := (layers_bounds H).2.1
  have h2 := hmb.1
  have h3 := H.const2 (k := 16) (by norm_num) (show 4 - 4 * c + 1 ≤ -1 by omega)
  have h4 := H.const2 (k := 16) (by norm_num) (show -14 * c + 1 ≤ -1 by omega)
  rw [zpow_neg_one] at h3 h4
  have h5 : 1 / (8 * Λ) = Λ⁻¹ / 8 := by field_simp
  have h6 : 1 / Λ / 2 = Λ⁻¹ / 2 := by field_simp
  have := inv_pos.2 hΛ0
  rw [h5] at h1 ⊢
  rw [h6]
  linarith

lemma final_le {q E Nc : ℝ} {F : ℤ} (H : Num d C Λ n c) (hq4 : q ^ 4 = n) (hq1 : 2000 ≤ q)
    (hqb : ∀ b : ℤ, b ≤ F + 4 → Λ ^ b ≤ q) (hF1 : 6 * (d : ℤ) + 100 ≤ F) (hc : c = 6 * d + 31)
    (hN : Nc ≤ Real.exp q) (herr : E ≤ n * Λ ^ (18 - c) + q ^ 3 * Λ ^ (3 : ℤ)) (hq2 : q ^ 2 = √n) :
    Nc * Real.exp (-(n * Λ ^ (-3 : ℤ) * (1 / Λ / 2 * (Λ ^ (-6 : ℤ)) ^ (d + 1))) + E) ≤
      Real.exp (-√n) := by
  have hP := H.P_pos
  have hn0 := H.n_pos
  have hq0 : 0 ≤ q := by linarith
  have e1 : n * Λ ^ (-3 : ℤ) * (1 / Λ / 2 * (Λ ^ (-6 : ℤ)) ^ (d + 1)) = n * Λ ^ (-10 - 6 * (d : ℤ)) / 2 := by
    have : (Λ ^ (-6 : ℤ)) ^ (d + 1) = Λ ^ (-6 * ((d : ℤ) + 1)) := by
      rw [← zpow_natCast, ← zpow_mul]; push_cast; rfl
    rw [this, one_div, ← zpow_neg_one]
    calc _ = n * (Λ ^ (-3 : ℤ) * Λ ^ (-1 : ℤ) * Λ ^ (-6 * ((d : ℤ) + 1))) / 2 := by ring
      _ = _ := by rw [H.mul, H.mul]; congr 3; ring
  have e2 : n * Λ ^ (18 - c) ≤ n * Λ ^ (-12 - 6 * (d : ℤ)) := by
    gcongr ?_ * ?_; exact H.le (by omega)
  have e3 : q ^ 3 * Λ ^ (3 : ℤ) ≤ n * Λ ^ (-12 - 6 * (d : ℤ)) := by
    have h1 := hqb (15 + 6 * d) (by omega)
    have h2 : q * Λ ^ (-12 - 6 * (d : ℤ)) ≥ Λ ^ (3 : ℤ) := by
      calc Λ ^ (3 : ℤ) = Λ ^ (15 + 6 * (d : ℤ)) * Λ ^ (-12 - 6 * (d : ℤ)) := by
            rw [H.mul]; congr 1; ring
        _ ≤ _ := by gcongr; exact (hP _).le
    calc _ ≤ q ^ 3 * (q * Λ ^ (-12 - 6 * (d : ℤ))) := by gcongr
      _ = q ^ 4 * Λ ^ (-12 - 6 * (d : ℤ)) := by ring
      _ = _ := by rw [hq4]
  have e4 : 8 * (n * Λ ^ (-12 - 6 * (d : ℤ))) ≤ n * Λ ^ (-10 - 6 * (d : ℤ)) := by
    have := mul_le_mul_of_nonneg_left (H.const2 (k := 8) (by norm_num)
      (show -12 - 6 * (d : ℤ) + 1 ≤ -10 - 6 * d by omega)) hn0.le
    linarith
  have e5 : q ^ 3 ≤ n * Λ ^ (-12 - 6 * (d : ℤ)) := by
    refine le_trans ?_ e3
    have : (1 : ℝ) ≤ Λ ^ (3 : ℤ) := by simpa using H.le (show (0 : ℤ) ≤ 3 by norm_num)
    exact le_mul_of_one_le_right (by positivity) this
  have e6 : q + q ^ 2 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
  rw [e1]
  calc _ ≤ Real.exp q * Real.exp (-(n * Λ ^ (-10 - 6 * (d : ℤ)) / 2) + E) := by
        gcongr
    _ = Real.exp (q + (-(n * Λ ^ (-10 - 6 * (d : ℤ)) / 2) + E)) := by
        rw [Real.exp_add q]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [← hq2]
        have hA : 0 < n * Λ ^ (-12 - 6 * (d : ℤ)) := mul_pos hn0 (hP _)
        linarith

lemma codes_le (S : Ceil d Λ n) {q : ℝ} {F : ℤ} (H : Num d C Λ n c)
    (hqb : ∀ b : ℤ, b ≤ F + 4 → Λ ^ b ≤ q) (hF : F = (14 * c + 4) * (d + 1) + 1)
    (hlog : (14 * c + 5) * Real.log Λ ≤ Λ) {Gd : Finset (Mink d)}
    (hGc : (Gd.card : ℝ) ≤ (4 * ((S.rA + 1 + Λ ^ (-14 * c)) * (2 * (d + 1)) / Λ ^ (-14 * c) + 1) + 1) ^ (d + 1)) :
    ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) ^ Gd.card ≤ Real.exp q := by
  have hP := H.P_pos
  have hΛ0 := H.pos
  have hc0 := H.hc
  have b2 := H.hΛ
  have b4 := H.hd
  have hd1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hmb := m_bounds H
  have hm0 : (0 : ℝ) < ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.ceil_pos.2 (hP _)
  have h1 : (4 * ((S.rA + 1 + Λ ^ (-14 * c)) * (2 * (d + 1)) / Λ ^ (-14 * c) + 1) + 1) ≤
      Λ ^ (14 * c + 4) := by
    have e1 : (1 : ℝ) ≤ Λ ^ (14 * c) := by simpa using H.le (show (0 : ℤ) ≤ 14 * c by omega)
    have e2 : Λ ^ (-14 * c) ≤ 1 := H.le_one (by omega)
    have e3 : (S.rA + 1 + Λ ^ (-14 * c)) * (2 * (d + 1)) / Λ ^ (-14 * c) =
        (S.rA + 1 + Λ ^ (-14 * c)) * (2 * (d + 1)) * Λ ^ (14 * c) := by
      rw [neg_mul, zpow_neg, div_inv_eq_mul]
    have e4 : (S.rA + 1 + Λ ^ (-14 * c)) * (2 * (d + 1)) * Λ ^ (14 * c) ≤
        (2 * Λ) * Λ * Λ ^ (14 * c) := by
      have := S.rA_le; have := S.rA_nonneg
      gcongr
      · linarith
      · linarith
    have e5 : 2 * Λ * Λ * Λ ^ (14 * c) = 2 * Λ ^ (14 * c + 2) := by
      rw [zpow_add₀ hΛ0.ne', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
    have e6 := H.const2 (k := 13) (by norm_num) (show 14 * c + 2 + 1 ≤ 14 * c + 4 by omega)
    have e7 : Λ ^ (14 * c) ≤ Λ ^ (14 * c + 2) := H.le (by omega)
    rw [e3]; linarith
  have h2 : (Gd.card : ℝ) ≤ Λ ^ ((14 * c + 4) * (d + 1)) := by
    refine hGc.trans ((pow_le_pow_left₀ ?_ h1 _).trans (le_of_eq ?_))
    · have := S.rA_nonneg; have := hP (-14 * c); positivity
    · rw [← zpow_natCast, ← zpow_mul]; push_cast; rfl
  have h3 : Real.log ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) ≤ Λ := by
    refine (Real.log_le_log hm0 hmb.2).trans ?_
    rw [Real.log_zpow]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith))) hlog
    push_cast; linarith
  rw [← Real.exp_log hm0, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  calc _ ≤ (Gd.card : ℝ) * Λ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ ≤ Λ ^ ((14 * c + 4) * (d + 1)) * Λ := mul_le_mul_of_nonneg_right h2 hΛ0.le
    _ = Λ ^ F := by rw [hF, zpow_add₀ hΛ0.ne', zpow_one]
    _ ≤ q := hqb _ (by omega)

end Ceil

open Ceil in
/-- **One step.** The labels cannot go far under a ceiling. -/
theorem ceil_step (d : ℕ) : ∃ (Λ₀ : ℝ) (a : ℕ), ∀ Λ n : ℝ, Λ₀ ≤ Λ → Λ ^ a ≤ n → Real.log n ≤ Λ →
    ∀ (S : Ceil d Λ n) (Ω : Type*) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (X : Ω → Set (Mink d)) [NullSingletonClass S.μ], IsPoissonProcess S.μ Pr X →
      Pr.real {ω | Real.exp (-√n) < badProb (X ω ∩ S.D) S.U (1 / Λ)} ≤ Real.exp (-√√n) := by
  obtain ⟨C, hC, hT⟩ := exists_template' d
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = 6 * d + 31 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = (14 * c + 4) * (d + 1) + 1 := ⟨_, rfl⟩
  have hd0 : (0 : ℤ) ≤ d := by positivity
  have hF1 : 6 * (d : ℤ) + 100 ≤ F := by
    have h1 := mul_nonneg hd0 hd0
    have h2 : F = 84 * (d * d) + 522 * d + 439 := by rw [hF, hc]; ring
    omega
  have hF2 : 13 * c * (d + 1) ≤ F := by
    have h1 := mul_nonneg hd0 hd0
    have h2 : F - 13 * c * (d + 1) = 6 * (d * d) + 41 * d + 36 := by rw [hF, hc]; ring
    omega
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, (a₀ : ℤ) = F + 4 := ⟨(F + 4).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hlim : ∀ᶠ Λ : ℝ in atTop, (14 * (c : ℝ) + 5) * Real.log Λ ≤ Λ := by
    have h1 := (Real.isLittleO_log_id_atTop.const_mul_left (14 * (c : ℝ) + 5)).bound one_pos
    filter_upwards [h1, eventually_ge_atTop 0] with x hx hx0
    simpa [abs_of_nonneg hx0] using (le_abs_self _).trans hx
  obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.1 hlim
  refine ⟨max (max Λ₁ 2000) (max C (max (8 * (d + 2)) ((4 * (d + 2)) ^ (d + 1)))), 4 * a₀, ?_⟩
  intro Λ n hΛ hn hlogn S Ω _ Pr _ X _ hX
  simp only [max_le_iff] at hΛ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hΛ
  have hlog := hΛ₁ Λ b1
  have hΛ0 : 0 < Λ := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have H : Num d C Λ n c := ⟨hn0, by omega, b2, b4, hC, b3, b5⟩
  -- the fourth root of `n`
  set q := √√n with hq
  have hq2 : q ^ 2 = √n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = n := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = n := by rw [hq2, Real.sq_sqrt hn0.le]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqΛ : Λ ^ (F + 4) ≤ q := by
    rw [← ha₀, zpow_natCast]
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq0 ?_
    rw [hq4, ← pow_mul, mul_comm]; exact hn
  have hqb : ∀ b : ℤ, b ≤ F + 4 → Λ ^ b ≤ q := fun b hb => (H.le hb).trans hqΛ
  have hq1 : 2000 ≤ q := b2.trans (by simpa using hqb 1 (by omega))
  have hnq : q ≤ n := by
    rw [← hq4]; exact le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨χ, χ', hχ, hm⟩ := hT Λ n c H
  let s := S.setup H hχ hm
  have hP := H.P_pos
  have : NullSingletonClass s.μ := ‹NullSingletonClass S.μ›
  have : NeZero s.m := ⟨(Nat.ceil_pos.2 (hP (14 * c))).ne'⟩
  obtain ⟨Ω', i1, Pr', i2, P', hP'⟩ := exists_poisson (volume : Measure (Mink d))
  have hLb := fun z hz => S.hL H hP' hlog hlogn ((hqb _ (by omega)).trans hnq) (z := z) hz
  -- the finite set
  obtain ⟨Gd, hG, hGc⟩ := exists_grid d (r := S.rA + 1) (k := Λ ^ (-14 * c))
    (by linarith [S.rA_nonneg]) (hP _)
  have hmb := m_bounds H
  have hmb' := m'_bounds H
  have hc0 : 31 ≤ c := by omega
  have hm0 : (0 : ℝ) < ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.ceil_pos.2 (hP _)
  have hexp : ∀ y : ℝ, 0 < y → y ≤ Real.exp y := fun y _ => by linarith [Real.add_one_le_exp y]
  -- the number of codes
  have hN := codes_le S H hqb hF hlog hGc
  -- the exponent of the probabilities
  have hy := exponent_ge H hq4 hq0 hqb (by omega)
  have hsmall := prob_small H hq4 hq1 hqb (by omega)
  have hΛn : 0 < Λ * n := by positivity
  have hDf : s.μ s.D < ∞ := S.μD.trans_lt ENNReal.ofReal_lt_top
  have hg₀ : s.e₀ + s.n * s.ω + s.ωβ + 1 / s.m ≤ 1 / Λ / 2 := level_ok H
  have main := s.one_step hX hP' hLb (Rr := Λ * n) (h := q ^ 3) hDf
    (ENNReal.toReal_le_of_le_ofReal hΛn.le S.μD) (by nlinarith) (one_le_pow₀ (by linarith))
    (by
      rw [← hq4]
      calc q ^ 3 = 1 * q ^ 3 := by ring
        _ ≤ (Λ * q) * q ^ 3 := by gcongr; nlinarith
        _ = _ := by ring)
    (hsmall _ hm0.le (hmb.2.trans (hqb _ (by nlinarith))))
    (hsmall _ (Nat.cast_nonneg _) (hmb'.2.trans (hqb _ (by nlinarith))))
    Gd (fun z hz => hG z (S.N_bdd z hz)) hg₀
  have herr := S.err_le H hχ hm (h := q ^ 3) (by positivity) hlog hlogn (by linarith)
  refine (measureReal_mono fun ω hω => ?_).trans (main.trans ?_)
  · refine lt_of_le_of_lt ?_ (show Real.exp (-√n) < badProb (X ω ∩ S.D) S.U (1 / Λ) from hω)
    exact final_le H hq4 hq1 hqb hF1 hc hN herr hq2
  · change ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) ^ Gd.card * _ ≤ _
    have h4 : (12 : ℝ) ≤ Real.exp q := by linarith [hexp q (by linarith)]
    calc _ ≤ Real.exp q * (Real.exp q * Real.exp (-(1000 * q))) := by gcongr
      _ = Real.exp (-(998 * q)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end UniverseBirth
