/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.CeilingFamily

/-!
# The family of ceilings at the scale `J`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {U : Uni d}

lemma Uni.exists_level (U : Uni d) (a : ℝ) : ∃ t, U.v t = a := by
  have h0 := U.g₀_pos
  refine mem_range_of_exists_le_of_exists_ge U.v_continuous ⟨-(|a - U.v 0| / U.g₀), ?_⟩ ⟨|a - U.v 0| / U.g₀, ?_⟩
  · have hn : 0 ≤ |a - U.v 0| / U.g₀ := by positivity
    have h1 := U.v_sub_ge (show -(|a - U.v 0| / U.g₀) ≤ 0 by linarith)
    have e : U.g₀ * (0 - -(|a - U.v 0| / U.g₀)) = |a - U.v 0| := by field_simp; ring
    rw [e] at h1; linarith [neg_abs_le (a - U.v 0)]
  · have hn : 0 ≤ |a - U.v 0| / U.g₀ := by positivity
    have h1 := U.v_sub_ge hn
    have e : U.g₀ * (|a - U.v 0| / U.g₀ - 0) = |a - U.v 0| := by field_simp; ring
    rw [e] at h1; linarith [le_abs_self (a - U.v 0)]

/-- The constants of the kernel. -/
structure KPar (P : Par U) where
  (a b A : ℝ)
  a_pos : 0 < a
  b_pos : 0 < b
  hba : b ≤ a
  a1 : a ≤ 1 / 10
  A1 : 1 ≤ A
  good : ∀ (V : ℝ) (z : EuclideanSpace ℝ (Fin d)),
    (Jet.ker a b A (8 * (U.g₀⁻¹) ^ 2) ((U.g₁⁻¹) ^ 2) V z).Good V ((U.g₁⁻¹) ^ 2) ((U.g₀⁻¹) ^ 2) P.K P.δ

lemma exists_kpar (P : Par U) (h1 : 8 * (U.g₀⁻¹) ^ 2 ≤ P.K * (U.g₁⁻¹) ^ 2) (h2 : 8 ≤ P.K * (U.g₁⁻¹) ^ 2) :
    Nonempty (KPar P) := by
  have hs := P.small.s₀_pos
  have hδ := P.small.δ_pos
  have hg := U.g₀_pos
  obtain ⟨s₀, e0⟩ : ∃ s, s = (U.g₁⁻¹) ^ 2 := ⟨_, rfl⟩
  obtain ⟨s₁, e1⟩ : ∃ s, s = (U.g₀⁻¹) ^ 2 := ⟨_, rfl⟩
  have hs01 : s₀ ≤ s₁ := by
    rw [e0, e1]
    exact pow_le_pow_left₀ (inv_nonneg.2 (hg.le.trans ((U.g_ge 0).trans (U.g_le 0))))
      (inv_anti₀ hg ((U.g_ge 0).trans (U.g_le 0))) 2
  rw [← e0] at hs h1 h2
  rw [← e1] at h1
  have p1 : 0 < s₁ := hs.trans_le hs01
  obtain ⟨a, ha⟩ : ∃ a, a = min (1 / 10) (min (P.δ * s₀) (P.δ / s₀)) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 / 10 := by rw [ha]; exact min_le_left _ _
  have a2 : a ≤ P.δ * s₀ := by rw [ha]; exact (min_le_right _ _).trans (min_le_left _ _)
  have a3 : s₀ * a ≤ P.δ := by
    have : a ≤ P.δ / s₀ := by rw [ha]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hs] at this; linarith
  have hb : 8 * s₁ * (a * s₀ / (8 * s₁)) = a * s₀ := by field_simp
  refine ⟨⟨a, a * s₀ / (8 * s₁), max 1 (2 * (8 * s₁) ^ 2 / (P.δ * s₀)), a0, by positivity, ?_, a1,
    le_max_left _ _, fun V z => ?_⟩⟩
  · rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) a0.le
  · rw [← e0, ← e1]
    refine Jet.good_ker P.one_le_d hs hs01 hδ (le_max_left _ _) rfl a0 a1 hb a2 a3 ?_ h1 h2
    have h3 := le_max_right 1 (2 * (8 * s₁) ^ 2 / (P.δ * s₀))
    rw [div_le_iff₀ (by positivity)] at h3
    linarith

/-- The cells of the family. -/
def cells (d J : ℕ) : Finset (Fin d → ℤ) := Finset.Icc (fun _ => -(4 * (J : ℤ) ^ 2)) fun _ => 4 * (J : ℤ) ^ 2

/-- The corner of a cell. -/
noncomputable def ctr (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => (j i : ℝ)

/-- The weights. -/
abbrev Wts (d J : ℕ) : Type := cells d J → Fin (J ^ 2 + 1)

lemma card_cells (d J : ℕ) : (cells d J).card = (8 * J ^ 2 + 1) ^ d := by
  rw [cells, Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have : (4 * (J : ℤ) ^ 2 + 1 - -(4 * (J : ℤ) ^ 2)) = ((8 * J ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

lemma card_cells_le {J : ℕ} (hJ : 2 ≤ J) : (8 * J ^ 2 + 1) ^ d ≤ J ^ (6 * d) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ d
  have h1 : 2 ^ 2 ≤ J ^ 2 := Nat.pow_le_pow_left hJ 2
  have e : J ^ 6 = J ^ 2 * J ^ 2 * J ^ 2 := by ring
  rw [e]; nlinarith

lemma card_index {J : ℕ} (hJ : 2 ≤ J) :
    (Fintype.card (Wts d J × Fin (J / 2)) : ℝ) ≤ Real.exp ((J : ℝ) ^ (6 * d + 3)) := by
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, card_cells]
  have h1 : (((J ^ 2 + 1) ^ ((8 * J ^ 2 + 1) ^ d) * (J / 2) : ℕ) : ℝ) ≤ ((J : ℝ) ^ 2 + 1) ^ (J ^ (6 * d)) * J := by
    push_cast
    have h2 : ((J / 2 : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.div_le_self J 2
    have h3 : ((J : ℝ) ^ 2 + 1) ^ ((8 * J ^ 2 + 1) ^ d) ≤ ((J : ℝ) ^ 2 + 1) ^ (J ^ (6 * d)) :=
      pow_le_pow_right₀ (by nlinarith) (card_cells_le hJ)
    exact mul_le_mul h3 h2 (by positivity) (by positivity)
  refine h1.trans ?_
  have h4 : (J : ℝ) ^ 2 + 1 ≤ Real.exp ((J : ℝ) ^ 2) := Real.add_one_le_exp _
  have h5 : (J : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp (J : ℝ)]
  calc ((J : ℝ) ^ 2 + 1) ^ (J ^ (6 * d)) * J ≤ (Real.exp ((J : ℝ) ^ 2)) ^ (J ^ (6 * d)) * Real.exp J := by gcongr
    _ = Real.exp ((J : ℝ) ^ (6 * d + 2) + J) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h6 : (J : ℝ) ≤ (J : ℝ) ^ (6 * d + 2) := le_self_pow₀ (by linarith) (by omega)
        have h7 : (J : ℝ) ^ (6 * d + 3) = (J : ℝ) ^ (6 * d + 2) * J := by ring
        rw [h7]; nlinarith

section ker

variable {P : Par U} (k : KPar P) {V v : ℝ} (x z : EuclideanSpace ℝ (Fin d))

lemma ker_f_eq (M c : ℝ) : (Jet.ker k.a k.b k.A M c V z).f v x =
    (k.A + M * (V - v)) ^ (k.a - k.b) * (k.A + M * (V - v) + ‖x - z‖ ^ 2) ^ (-k.a) := rfl

variable {M c : ℝ} (hM : 0 ≤ M) (hv : v ≤ V)
include hM hv

lemma T_ge : 1 ≤ k.A + M * (V - v) := by
  have := mul_nonneg hM (sub_nonneg.2 hv); linarith [k.A1]

lemma ker_le : (Jet.ker k.a k.b k.A M c V z).f v x ≤ (k.A + M * (V - v)) ^ (-k.b) := by
  have hT := T_ge k hM hv
  have h1 : (k.A + M * (V - v) + ‖x - z‖ ^ 2) ^ (-k.a) ≤ (k.A + M * (V - v)) ^ (-k.a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [sq_nonneg ‖x - z‖]) (by linarith [k.a_pos])
  rw [ker_f_eq]
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)).trans (le_of_eq ?_)
  rw [← Real.rpow_add (by linarith)]; congr 1; ring

lemma ker_le_one : (Jet.ker k.a k.b k.A M c V z).f v x ≤ 1 :=
  (ker_le k x z hM hv).trans (Real.rpow_le_one_of_one_le_of_nonpos (T_ge k hM hv) (by linarith [k.b_pos]))

lemma ker_ge {τ : ℝ} (hτ : k.A + M * (V - v) + ‖x - z‖ ^ 2 ≤ τ) :
    τ ^ (-k.a) ≤ (Jet.ker k.a k.b k.A M c V z).f v x := by
  have hT := T_ge k hM hv
  have h1 : τ ^ (-k.a) ≤ (k.A + M * (V - v) + ‖x - z‖ ^ 2) ^ (-k.a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg ‖x - z‖]) hτ (by linarith [k.a_pos])
  have h2 : 1 ≤ (k.A + M * (V - v)) ^ (k.a - k.b) := Real.one_le_rpow hT (by linarith [k.hba])
  have h3 : 0 ≤ (k.A + M * (V - v) + ‖x - z‖ ^ 2) ^ (-k.a) :=
    Real.rpow_nonneg (by linarith [sq_nonneg ‖x - z‖]) _
  rw [ker_f_eq]
  exact h1.trans (le_mul_of_one_le_left h3 h2)

end ker

/-- The kernel part, for given weights. -/
noncomputable def kpart {P : Par U} (k : KPar P) (J : ℕ) (q : Wts d J) : Jet d :=
  Jet.sum Finset.univ.toList fun j : cells d J => ((J : ℝ) ^ (k.b / 2) * ((q j : ℕ) : ℝ) / J) •
    Jet.ker k.a k.b k.A (8 * (U.g₀⁻¹) ^ 2) ((U.g₁⁻¹) ^ 2) (J + P.c₂ + 1) (ctr j)

section kpart

variable {P : Par U} (k : KPar P) {J : ℕ} (q : Wts d J)

lemma coef_nonneg (j : cells d J) : 0 ≤ (J : ℝ) ^ (k.b / 2) * ((q j : ℕ) : ℝ) / J := by positivity

lemma good_kpart : (kpart k J q).Good (J + P.c₂ + 1) ((U.g₁⁻¹) ^ 2) ((U.g₀⁻¹) ^ 2) P.K P.δ :=
  Jet.good_sum _ _ P.small.δ_pos.le fun j _ => (k.good _ _).smul (coef_nonneg k q j)

lemma kpart_f (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : (kpart k J q).f v x =
    ∑ j : cells d J, (J : ℝ) ^ (k.b / 2) * ((q j : ℕ) : ℝ) / J *
      (Jet.ker k.a k.b k.A (8 * (U.g₀⁻¹) ^ 2) ((U.g₁⁻¹) ^ 2) (J + P.c₂ + 1) (ctr j)).f v x := by
  rw [kpart, Jet.sum_f, Finset.sum_map_toList]; rfl

lemma kpart_le (hJ : 2 ≤ J) {v : ℝ} (hv : v < J + P.c₂ + 1) (x : EuclideanSpace ℝ (Fin d)) :
    (kpart k J q).f v x ≤ (J : ℝ) ^ (6 * d + 2) := by
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM : 0 ≤ 8 * (U.g₀⁻¹) ^ 2 := by positivity
  rw [kpart_f]
  have h1 : ∀ j ∈ (Finset.univ : Finset (cells d J)), (J : ℝ) ^ (k.b / 2) * ((q j : ℕ) : ℝ) / J *
      (Jet.ker k.a k.b k.A (8 * (U.g₀⁻¹) ^ 2) ((U.g₁⁻¹) ^ 2) (J + P.c₂ + 1) (ctr j)).f v x ≤ (J : ℝ) ^ 2 := fun j _ => by
    have h2 := ker_le_one k x (ctr (j : Fin d → ℤ)) (c := (U.g₁⁻¹) ^ 2) hM hv.le
    have h3 : (J : ℝ) ^ (k.b / 2) ≤ J := by
      calc (J : ℝ) ^ (k.b / 2) ≤ (J : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [k.hba, k.a1])
        _ = J := Real.rpow_one _
    have h4 : (((q j : Fin (J ^ 2 + 1)) : ℕ) : ℝ) ≤ (J : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_iff.1 (q j).2
    refine (mul_le_mul_of_nonneg_left h2 (coef_nonneg k q j)).trans ?_
    rw [mul_one, div_le_iff₀ (by linarith)]
    calc _ ≤ (J : ℝ) * (J : ℝ) ^ 2 := mul_le_mul h3 h4 (by positivity) (by linarith)
      _ = _ := mul_comm _ _
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Finset.card_univ, Fintype.card_coe, card_cells, nsmul_eq_mul, pow_add]
  gcongr
  exact_mod_cast card_cells_le hJ

end kpart

end UniverseBirth
