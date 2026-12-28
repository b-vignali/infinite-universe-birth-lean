/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.LastCeiling

/-!
# Theorem A
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {d : ℕ} {U : Uni d} {P : Par U}

lemma ev_nat {Q : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, Q x) : ∀ᶠ J : ℕ in atTop, Q J :=
  tendsto_natCast_atTop_atTop.eventually h

lemma ev_log (P : Par U) : ∀ᶠ J : ℕ in atTop, 4 * Real.log J ≤ J / 12 := by
  filter_upwards [ev_nat (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 48 by norm_num)),
    eventually_ge_atTop 1] with J h1 h2
  have h3 : (0 : ℝ) ≤ J := by positivity
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_nonneg h3] at h1
  linarith [le_abs_self (Real.log J)]

lemma ev_num2 (P : Par U) : ∀ᶠ J : ℕ in atTop,
    (J : ℝ) ^ 2 * (Real.exp (J + P.c₂) * ((J : ℝ) ^ (4 * d + 1) + 1)) * Real.exp (-Real.exp (J / 6)) ≤ gap J / 2 := by
  filter_upwards [ev_nat (eventually_exp_big (4 * d + 7) zero_lt_one),
    ev_nat (eventually_exp_big 2 (show (0 : ℝ) < 1 / 6 by norm_num)), ev_nat (eventually_ge_atTop 4),
    ev_nat (eventually_ge_atTop (Real.exp P.c₂))] with J h1 h2 h3 h4
  have hJ : (0 : ℝ) < J := by linarith
  rw [one_mul] at h1
  have e : gap J / 2 = 1 / (2 * (J : ℝ) ^ 2) := by rw [gap]; field_simp
  rw [e, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  have k1 : 1 ≤ (J : ℝ) ^ (4 * d + 1) := one_le_pow₀ (by linarith)
  have k2 : 2 * (J : ℝ) ≤ Real.exp (J / 6) := by
    rw [show (J : ℝ) / 6 = 1 / 6 * J by ring]; nlinarith
  calc (J : ℝ) ^ 2 * (Real.exp (J + P.c₂) * ((J : ℝ) ^ (4 * d + 1) + 1)) * (2 * (J : ℝ) ^ 2)
      ≤ (J : ℝ) ^ 2 * (Real.exp (J + P.c₂) * (2 * (J : ℝ) ^ (4 * d + 1))) * (2 * (J : ℝ) ^ 2) := by
        gcongr; linarith
    _ = 4 * (J : ℝ) ^ (4 * d + 5) * Real.exp P.c₂ * Real.exp J := by rw [Real.exp_add]; ring
    _ ≤ J * (J : ℝ) ^ (4 * d + 5) * J * Real.exp J := by gcongr
    _ = (J : ℝ) ^ (4 * d + 7) * Real.exp J := by ring
    _ ≤ Real.exp J * Real.exp J := by gcongr
    _ = Real.exp (2 * J) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 k2

lemma ev_num4 (k : KPar P) : ∀ᶠ J : ℕ in atTop,
    (k.A + 8 * (U.g₀⁻¹) ^ 2 * (2 * P.c₂ + 2 + Real.log J) + d) ^ k.a ≤ (J : ℝ) ^ (k.b / 2) := by
  have hM : 0 < 8 * (U.g₀⁻¹) ^ 2 := by have := U.g₀_pos; positivity
  obtain ⟨M, hM'⟩ : ∃ M, M = 8 * (U.g₀⁻¹) ^ 2 := ⟨_, rfl⟩
  rw [← hM'] at hM ⊢
  have ha := k.a_pos
  have hb := k.b_pos
  obtain ⟨r, hr⟩ : ∃ r, r = k.b / 2 / k.a := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  filter_upwards [ev_nat ((isLittleO_log_rpow_atTop hr0).bound (show (0 : ℝ) < 1 / (2 * M) by positivity)),
    ev_nat ((tendsto_rpow_atTop hr0).eventually_ge_atTop (2 * (k.A + M * (2 * P.c₂ + 2) + d))),
    eventually_ge_atTop 1] with J h1 h2 h3
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast h3
  have hp : 0 < (J : ℝ) ^ r := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at h1
  have h4 := (le_abs_self _).trans h1
  have h5 := mul_le_mul_of_nonneg_left h4 hM.le
  have e : M * (1 / (2 * M) * (J : ℝ) ^ r) = (J : ℝ) ^ r / 2 := by field_simp
  rw [e] at h5
  have h6 : k.A + M * (2 * P.c₂ + 2 + Real.log J) + d ≤ (J : ℝ) ^ r := by linarith
  have h7 : 0 ≤ k.A + M * (2 * P.c₂ + 2 + Real.log J) + d := by
    have := k.A1; have := P.hc; have := Real.log_nonneg hJ
    have : 0 ≤ M * (2 * P.c₂ + 2 + Real.log J) := mul_nonneg hM.le (by linarith)
    positivity
  refine (Real.rpow_le_rpow h7 h6 ha.le).trans (le_of_eq ?_)
  rw [← Real.rpow_mul (by linarith)]; congr 1; rw [hr]; field_simp

lemma tendsto_θe (k : KPar P) (C : ℝ) : Tendsto (θe k C) atTop (𝓝 0) := by
  have hM : 0 < 8 * (U.g₀⁻¹) ^ 2 := by have := U.g₀_pos; positivity
  have hb := k.b_pos
  have hl := P.l_pos
  have hn : Tendsto (fun J : ℕ => (J : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun J : ℕ => (3 : ℝ) / J) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have h2 : Tendsto (fun J : ℕ => Cw P C * ((J : ℝ) ^ (k.b / 2) * (8 * (U.g₀⁻¹) ^ 2 * (J / 10)) ^ (-k.b)))
      atTop (𝓝 0) := by
    have h3 := ((tendsto_rpow_neg_atTop (half_pos hb)).comp hn).const_mul
      (Cw P C * (8 * (U.g₀⁻¹) ^ 2 / 10) ^ (-k.b))
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with J hJ
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have e : 8 * (U.g₀⁻¹) ^ 2 * ((J : ℝ) / 10) = 8 * (U.g₀⁻¹) ^ 2 / 10 * J := by ring
    rw [e, Real.mul_rpow (by positivity) hJ0.le]
    have e2 : (J : ℝ) ^ (-(k.b / 2)) = (J : ℝ) ^ (k.b / 2) * (J : ℝ) ^ (-k.b) := by
      rw [← Real.rpow_add hJ0]; congr 1; ring
    simp only [Function.comp]
    rw [e2]; ring
  have h3 : Tendsto (fun J : ℕ => (d : ℝ) * Real.exp (P.l * J - P.l * (J : ℝ) ^ 2 / 2)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun J : ℕ => P.l * J - P.l * (J : ℝ) ^ 2 / 2) atTop atBot := by
      refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp (hn.const_mul_atTop hl))
      filter_upwards [ev_nat (eventually_ge_atTop 4)] with J hJ
      have := mul_le_mul_of_nonneg_left (show 4 * (J : ℝ) ≤ (J : ℝ) ^ 2 by nlinarith) hl.le
      simp only [Function.comp]; linarith
    have := (Real.tendsto_exp_atBot.comp h4).const_mul (d : ℝ)
    rwa [mul_zero] at this
  have h4 : Tendsto (fun J : ℕ => ((J : ℝ) ^ 4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp hn)
  have h5 := (((h1.add h2).add h3).add h4).const_mul 2
  simp only [add_zero, mul_zero] at h5
  exact h5

lemma θe_pos (k : KPar P) {C : ℝ} (hC : 0 < C) (J : ℕ) : 0 < θe k C J := by
  have h1 := Cw_nonneg (P := P) hC
  have h2 : 0 ≤ (8 * (U.g₀⁻¹) ^ 2 * ((J : ℝ) / 10)) ^ (-k.b) := Real.rpow_nonneg (by positivity) _
  have h3 : (0 : ℝ) < d := by exact_mod_cast P.one_le_d
  rw [θe, φe]; positivity

lemma tendsto_Ke : Tendsto Ke atTop atTop := by
  have h : Tendsto (fun J : ℕ => Real.exp ((J : ℝ) / 3) / 2) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).atTop_div_const two_pos)
  refine tendsto_natCast_atTop_iff (R := ℝ).1 (tendsto_atTop_mono' _ ?_ h)
  filter_upwards [eventually_ge_atTop 2] with J hJ
  refine le_trans ?_ (Nat.le_ceil _)
  have := Real.exp_le_exp.2 (lev_mem hJ (le_refl (J / 2))).1
  linarith

/-- **First births escape**, in conformal coordinates. -/
theorem uniEscape (d : ℕ) : UniEscape.{u} d := by
  intro hd U Ω _ Pr _ X hX
  obtain ⟨C, hC, hdep⟩ := departure.{u} d U
  have hc₂ : 2 * C ≤ Real.exp (max 0 (Real.log (2 * C))) := by
    calc 2 * C = Real.exp (Real.log (2 * C)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)
  obtain ⟨P, hP, hK1, hK2⟩ := exists_par U hd (max 0 (Real.log (2 * C))) (le_max_left _ _)
  rw [← hP] at hc₂
  obtain ⟨k⟩ := exists_kpar P hK1 hK2
  filter_upwards [hdep Ω Pr X hX, ae_ceilings k hX, ae_box (P := P) hX,
    lowCount.{u} d U (1 + P.c₂) Ke (θe k C) tendsto_Ke (θe_pos k hC) (tendsto_θe k C) Ω Pr X hX]
    with ω h1 h2 h3 h4 s ε hε
  obtain ⟨L₀, h1⟩ := h1
  have hsit : ∀ᶠ J : ℕ in atTop, Sit k C L₀ J (X ω) := by
    filter_upwards [eventually_ge_atTop 600, ev_nat (eventually_big P), h2, h3,
      ev_nat (eventually_ge_atTop (4 * L₀)), ev_log P, ev_num2 P,
      ev_nat (eventually_exp_big 8 (show (0 : ℝ) < 1 / 3 by norm_num))] with J a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, h1, hC, hc₂, by linarith, a6, a7, by
      rw [show (J : ℝ) / 3 = 1 / 3 * J by ring]; exact a8⟩
  obtain ⟨J, hlow, hS, hn, hJε⟩ := ((h4 s (ε / 2) (half_pos hε)).and_eventually
    (hsit.and ((ev_num4 k).and (ev_nat (eventually_ge_atTop (1 / ε)))))).exists
  have hJ := hS.Jr
  have hJ0 : (0 : ℝ) < J := by linarith
  have h2J := hS.two_le
  have hKpos : 0 < ⌈Real.exp (J : ℝ)⌉₊ := Nat.ceil_pos.2 (Real.exp_pos _)
  refine ⟨⌈Real.exp (J : ℝ)⌉₊, fun D hD hcard => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨D₀, -, b1, b2, b3⟩ := exists_card_eq hD hKpos hcard hcon
  obtain ⟨q, hq, hw⟩ := hS.start_inv hn b1 (by rw [b2]; exact Nat.le_ceil _) (by
    rw [b2]
    have := Real.add_one_le_exp (J : ℝ)
    linarith [(Nat.ceil_lt_add_one (Real.exp_pos (J : ℝ)).le).le])
  have hm : J / 2 - 1 + 1 = J / 2 := by omega
  obtain ⟨A, c1, c2, c3⟩ := hS.steps q hq {x : X ω | (x : Mink d) ∈ slabCube d s} hm.le
  obtain ⟨e1, e2, e3⟩ := hS.end_low q hw hm c1 c2
  have hgap : ((J / 2 - 1 + 1 : ℕ) : ℝ) * gap J ≤ ε / 2 := by
    rw [hm]
    have g1 : ((J / 2 : ℕ) : ℝ) ≤ J / 2 := Nat.cast_div_le
    have g2 := gap_pos h2J
    calc ((J / 2 : ℕ) : ℝ) * gap J ≤ J / 2 * gap J := by gcongr
      _ = 1 / J / 2 := by rw [gap]; field_simp
      _ ≤ ε / 2 := by
        have : 1 / (J : ℝ) ≤ ε := by rw [div_le_iff₀ hJ0]; rw [div_le_iff₀ hε] at hJε; linarith
        linarith
  have hmass : ε / 2 < massIn A {x : X ω | (x : Mink d) ∈ slabCube d s} := by linarith
  obtain ⟨A', f1, f2, f3, f4⟩ := exists_card_eq c1.lower e1 e2 hmass
  exact absurd (hlow A' f2 f3 fun x hx => e3 x (f1 hx)) (not_le.2 f4)

/-- **Theorem A.** -/
theorem theoremA : TheoremA.{u} := transfer uniEscape

end UniverseBirth
