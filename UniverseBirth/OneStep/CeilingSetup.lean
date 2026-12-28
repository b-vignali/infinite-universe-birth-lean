/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.CeilingData

/-!
# Ceilings: the setup
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

namespace Ceil

variable {C Λ n : ℝ} {c : ℤ} (S : Ceil d Λ n) (H : Num d C Λ n c)

include H

lemma cube_le_R : (2 * d + 3) * Λ ^ (-4 * c) ≤ Λ ^ (1 - 4 * c) :=
  H.const (by linarith [H.hd, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by omega)

lemma lif_small {z : Mink d} (hz : z ∈ S.N) :
    ‖lif (T H) (Λ ^ (3 - 4 * c)) S.ϱ S.p z‖ ≤ Λ ^ (4 - 12 * c) := by
  refine S.frame_small H hz le_rfl (y := time (T H)) ⟨(T_pos H).le, le_rfl⟩ fun i => ?_
  have : 0 < T H * Λ ^ c := mul_pos (T_pos H) (H.P_pos _)
  have e : (time (T H) : Mink d).x i = 0 := rfl
  rw [e]; constructor <;> linarith

lemma hinc' {z : Mink d} (hz : z ∈ S.N) {v : Mink d} (hv : v ∈ boxAt (Λ ^ (-4 * c)) z) :
    |S.U (v + lif (T H) (Λ ^ (3 - 4 * c)) S.ϱ S.p z) - S.U v -
      S.σ z * (boost (-(S.p z)) (lif (T H) (Λ ^ (3 - 4 * c)) S.ϱ S.p z)).t| ≤
      2 * Λ ^ (6 - 16 * c) := by
  set h := lif (T H) (Λ ^ (3 - 4 * c)) S.ϱ S.p z
  have hh := S.lif_small H hz
  have hc := H.hc
  have h1 := norm_le_of_mem_box hv
  have hα := H.P_pos (-4 * c)
  have h2 := cube_le_R (d := d) H
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 : Λ ^ (4 - 12 * c) ≤ Λ ^ (-4 * c) := H.le (by omega)
  have h4 := S.increment (R_le H) hz (z := v - z) (z' := v - z + h) (h1.trans (by nlinarith))
    ((norm_add_le _ _).trans (by nlinarith))
  rw [show z + (v - z + h) = v + h by abel, show z + (v - z) = v by abel,
    show v - z + h - (v - z) = h by abel, S.grad z hz] at h4
  refine h4.trans ?_
  have hR := H.P_pos (1 - 4 * c)
  have hΛ := H.pos
  calc Λ * Λ ^ (1 - 4 * c) * ‖h‖ ≤ Λ * Λ ^ (1 - 4 * c) * Λ ^ (4 - 12 * c) := by gcongr
    _ = Λ ^ (1 : ℤ) * Λ ^ (1 - 4 * c) * Λ ^ (4 - 12 * c) := by rw [zpow_one]
    _ = Λ ^ (6 - 16 * c) := by rw [H.mul, H.mul]; congr 1; ring
    _ ≤ _ := by linarith [H.P_pos (6 - 16 * c)]

lemma hdiv' {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
    (hχ : Template (Λ ^ (-4 * c)) (Λ ^ (-5 * c)) (Λ ^ (1 + 10 * c)) χ χ') {v : Mink d} (hv : v ∈ S.A) :
    ∫ z in S.N, (1 - Λ ^ (3 - 4 * c)) * S.ϱ z / wid d (T H) (Λ ^ (3 - 4 * c)) S.ϱ S.σ z *
      (χ (v - z) - χ (v - lif (T H) (Λ ^ (3 - 4 * c)) S.ϱ S.p z - z)) ≤
      -(n * Λ ^ (-3 : ℤ) * (Λ ^ (-4 * c)) ^ (d + 1)) := by
  have hc := H.hc
  have hn := H.n_pos
  have hΛ := H.pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine (S.hdiv hn hχ (H.P_pos _).le (η_le H) ?_ (H.le (by omega)) (H.P_pos (4 - 12 * c)).le
    (H.P_pos (-13 * c - 3)) (fun z hz => S.lif_small H hz) (fun z hz => (S.wid_bounds H hz).1) hv).trans ?_
  · exact (mul_le_mul_of_nonneg_right (by linarith) (H.P_pos _).le).trans
      ((cube_le_R (d := d) H).trans (R_le H))
  refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (H.P_pos _).le _))
  have e1 : Λ * n / Λ ^ (-13 * c - 3) * (Λ ^ (1 + 10 * c) * (Λ ^ (4 - 12 * c)) ^ 2) = n * Λ ^ (13 - c) := by
    rw [← zpow_natCast (Λ ^ (4 - 12 * c)) 2, ← zpow_mul, H.mul]
    have : Λ * n / Λ ^ (-13 * c - 3) = n * Λ ^ (1 - (-13 * c - 3)) := by
      rw [← H.div 1, zpow_one]; ring
    rw [this, mul_assoc, H.mul]; congr 2; push_cast; ring
  have e2 : n / (4 * Λ ^ 2) = n * (Λ ^ (-2 : ℤ) / 4) := by
    rw [zpow_neg, ← zpow_natCast Λ 2]; push_cast; field_simp
  rw [e1, e2, mul_assoc, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  have e3 : Λ ^ (13 - c) * (4 * (d + 2)) ^ (d + 1) ≤ Λ ^ (-3 : ℤ) := by
    rw [mul_comm]; exact H.const H.hball (by omega)
  have e4 := H.const2 (k := 8) (by norm_num) (show (-3 : ℤ) + 1 ≤ -2 by norm_num)
  linarith

/-- **The data of one step.** -/
noncomputable def setup {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
    (hχ : Template (Λ ^ (-4 * c)) (Λ ^ (-5 * c)) (Λ ^ (1 + 10 * c)) χ χ')
    (hm : (1 - Λ ^ (1 - c)) * (Λ ^ (-4 * c)) ^ (d + 1) ≤ ∫ v, χ v) : Setup d where
  U := S.U
  μ := S.μ
  A := S.A
  N := S.N
  𝒯 := S.𝒯
  D := S.D
  ϱ := S.ϱ
  σ := S.σ
  p := S.p
  χ := χ
  χ' := χ'
  R := Λ ^ (1 - 4 * c)
  κ := Λ ^ (3 - 8 * c)
  η := Λ ^ (3 - 4 * c)
  ϱ₀ := n / Λ
  ϱ₁ := Λ * n
  σ₀ := 1 / Λ
  σ₁ := Λ
  α := Λ ^ (-4 * c)
  δ := Λ ^ (-5 * c)
  B := Λ ^ (1 + 10 * c)
  T := T H
  ℓ := T H * Λ ^ c
  r := Λ ^ (4 - 12 * c)
  w₀ := Λ ^ (-13 * c - 3)
  w₁ := Λ ^ (-13 * c + 3)
  ρ := Λ ^ (-5 * c)
  P := Λ
  ε₂ := Λ ^ (1 - c)
  L := Λ ^ (2 : ℤ)
  ω := Λ ^ (4 - 4 * c)
  k := Λ ^ (-14 * c)
  γ := n * Λ ^ (-3 : ℤ)
  S := Λ
  V := Λ
  ε₁ := 1 / (8 * Λ)
  e₀ := 1 / (8 * Λ) + Λ ^ (4 - 4 * c)
  τ := Λ ^ (6 - 16 * c)
  β := Λ ^ (-6 : ℤ)
  ωβ := 1 / (8 * Λ)
  m := ⌈Λ ^ (14 * c)⌉₊
  m' := ⌈8 / Λ ^ (4 - 4 * c)⌉₊
  n := layers H
  nice := S.nice' H
  monoU := S.monoU
  measU := S.measU
  meas𝒯 := S.meas𝒯
  upper𝒯 := S.upper𝒯
  measA := S.measA
  volA := S.volA
  V_nonneg := H.pos.le
  measD := S.measD
  A_sub := S.A_sub
  D_disj := S.D_disj
  U_le := S.U_le
  hA := S.hA
  hμA E hE hEm := by
    have hΛ := H.pos
    have hEN : ∀ z ∈ E, z ∈ S.N := fun z hz =>
      S.thick z (hE hz) z (by rw [sub_self, norm_zero]; positivity)
    rw [S.dens E hEm fun z hz => ⟨z, hEN z hz, by rw [sub_self, norm_zero]; positivity⟩,
      ← setLIntegral_const]
    refine setLIntegral_mono' hEm fun z hz => ENNReal.ofReal_le_ofReal ?_
    have := S.ϱ_le z (hEN z hz)
    have := mul_pos hΛ H.n_pos
    linarith
  hμ := S.hμ
  template := hχ
  ε₁_nonneg := by have := H.pos; positivity
  ω_pos := H.P_pos _
  ω_le := H.le_one (by have := H.hc; omega)
  he₀ := le_rfl
  hm := (m_bounds H).1.trans (by
    have := H.const2 (k := 2) (by norm_num) (show -14 * c + 1 ≤ 4 - 4 * c by have := H.hc; omega)
    linarith)
  hm' := (m'_bounds H).1
  n_pos := (layers_bounds H).1
  osc z hz y hy := (S.osc (R_le H) hz hy).trans (by
    have h := H.const2 (k := 16) (by norm_num) (show 3 - 4 * c + 1 ≤ 4 - 4 * c by omega)
    rw [← η_eq H] at h; linarith)
  hR := cube_le_R H
  T_pos := T_pos H
  ℓ_pos := mul_pos (T_pos H) (H.P_pos _)
  hTℓ := by
    have h := H.const2 (k := 2) (by norm_num) (show (0 : ℤ) + 1 ≤ c by have := H.hc; omega)
    rw [zpow_zero, mul_one] at h
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (T_pos H).le
  r_pos := H.P_pos _
  hrδ := H.le (by have := H.hc; omega)
  hrα := H.le (by have := H.hc; omega)
  hr z hz q hq y hy hy' := S.frame_small H hz hq hy hy'
  hlif z hz := S.lif_small H hz
  hrρ := H.const2 (by norm_num) (by have := H.hc; omega)
  ρ_pos := H.P_pos _
  hρα := H.const2 (by norm_num) (by have := H.hc; omega)
  hP := S.p_le
  w₀_pos := H.P_pos _
  hw₀ z hz := (S.wid_bounds H hz).1
  hw' z hz := (S.wid_bounds H hz).2.2.1.trans (by
    have := H.const2 (k := 2) (by norm_num) (show -13 * c + 3 + 1 ≤ 4 - 4 * c by have := H.hc; omega)
    linarith)
  w₁_le := H.le_one (by have := H.hc; omega)
  hw₁ z hz := (S.wid_bounds H hz).2.2.2
  hsep := by
    have hc := H.hc
    have hΛ := H.pos
    have h1 := H.const2 (k := 16) (by norm_num) (show 3 - 8 * c + 1 ≤ -5 * c - 2 by omega)
    have h2 := H.const2 (k := 8) (by norm_num) (show -13 * c + 3 + 1 ≤ -5 * c - 2 by omega)
    have h3 : 1 / Λ * (Λ ^ (-5 * c) / (2 * Λ)) = Λ ^ (-5 * c - 2) / 2 := by
      rw [zpow_sub₀ hΛ.ne', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; field_simp
    rw [h3]; linarith
  κ_nonneg := (H.P_pos _).le
  τ_nonneg := (H.P_pos _).le
  hτ := H.const2 (by norm_num) (by have := H.hc; omega)
  hinc z hz v hv := S.hinc' H hz hv
  β_pos := H.P_pos _
  hβ z hz u hu := by
    have hΛ := H.pos
    have h1 : (2 * d + 3) * Λ ^ (-6 : ℤ) ≤ Λ ^ (-5 : ℤ) :=
      H.const (by linarith [H.hd, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by norm_num)
    have h2 : Λ ^ (-5 : ℤ) ≤ 1 / Λ := by rw [one_div, ← zpow_neg_one]; exact H.le (by norm_num)
    have h3 := hu.trans h1
    refine ⟨S.thick z hz _ (by rw [sub_add_cancel_left, norm_neg]; exact h3.trans h2), ?_⟩
    have hzN := S.thick z hz z (by rw [sub_self, norm_zero]; positivity)
    refine (S.osc h2 hzN h3).trans ?_
    have h4 : Λ ^ 2 * Λ ^ (-5 : ℤ) = Λ ^ (-3 : ℤ) := by
      rw [← zpow_natCast Λ 2, H.mul]; norm_num
    have h5 := H.const2 (k := 32) (by norm_num) (show (-3 : ℤ) + 1 ≤ -1 by norm_num)
    rw [zpow_neg_one] at h5
    have h6 : 1 / (8 * Λ) = Λ⁻¹ / 8 := by field_simp
    rw [mul_assoc, h4, h6]; linarith
  hkβ := H.le (by have := H.hc; omega)
  ωβ_nonneg := by have := H.pos; positivity
  hκω := by
    have hc := H.hc
    have h1 := H.const2 (k := 8) (by norm_num) (show 3 - 8 * c + 1 ≤ 4 - 4 * c by omega)
    have h2 := H.const2 (k := 8) (by norm_num) (show -13 * c + 3 + 1 ≤ 4 - 4 * c by omega)
    linarith
  ε₂_nonneg := (H.P_pos _).le
  hmass := hm
  L_nonneg := (H.P_pos _).le
  k_nonneg := (H.P_pos _).le
  γ_nonneg := mul_nonneg H.n_pos.le (H.P_pos _).le
  hdiv v hv := S.hdiv' H hχ hv
  tel f hf hfm h0 h1 s hs := (telescope hf hfm h0 h1 S.rA_nonneg S.A_bdd hs).trans
    (mul_le_mul_of_nonneg_left S.sect hs)

end Ceil

end UniverseBirth
