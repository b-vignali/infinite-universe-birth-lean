/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.TermConditions

/-!
# The inequalities on the levels, near the center of a term and far under it

Near the level of the center the gain comes from the exponent: `L² / r² ≤ 16 r^{-3/2}` for `r = 1 + u` and
`L = 1 + log r`. Far under it, the clock is at least `c v λ`, and the gain is `v^{-3/2}`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Sink

variable {D : Ck} {B DC C₁ C₃ C₄ K W lam ℓ2 v : ℝ}

/-- `L / r`. -/
noncomputable def Ck.lr (D : Ck) (v : ℝ) : ℝ := (1 + Real.log (1 + D.u v)) / (1 + D.u v)

lemma lr_bd (D : Ck) (v : ℝ) : 0 ≤ D.lr v ∧ D.lr v ≤ 1 ∧ (1 + D.u v)⁻¹ ≤ D.lr v ∧
    D.lr v ^ 2 ≤ 16 * ((1 + D.u v) * √(1 + D.u v))⁻¹ := by
  have hu := D.u_nonneg v
  have hr : 1 ≤ 1 + D.u v := by linarith
  have hr0 : 0 < 1 + D.u v := by linarith
  obtain ⟨h1, h2⟩ := log_sq_le hr
  have h3 := Real.log_le_sub_one_of_pos hr0
  rw [Ck.lr]
  refine ⟨by positivity, (div_le_one hr0).2 (by linarith), ?_, ?_⟩
  · rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) hr0.le
  · have hs := Real.sqrt_pos.2 hr0
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq ?_)
    have e : √(1 + D.u v) ^ 2 = 1 + D.u v := Real.sq_sqrt hr0.le
    generalize √(1 + D.u v) = s at hs e ⊢
    rw [← e]; field_simp

/-- The bound `a` near the center of the term. -/
noncomputable def Ck.an (D : Ck) (K C₄ v : ℝ) : ℝ := K * (D.lam v / D.t₀ * D.lr v + C₄ * (Real.log v / v))
/-- The bound `a` far under it. -/
noncomputable def at' (K C₄ v : ℝ) : ℝ := K * (C₄ * (Real.log v / v))

lemma lvl_near (h0 : 0 < D.t₀) (hv : 1 ≤ v) (hlog : 1 ≤ Real.log v) (hl : 0 ≤ D.lam v) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hDC : 0 ≤ DC) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) (hE₁ : D.E₁ = 1) (hE₂ : D.E₂ = DC + 1)
    (hW : D.lam v / D.t₀ ≤ W) (hKW : 64 * ((B + 1) * (K * C₃) ^ 2) * W ≤ 1)
    (hlam : lam ^ 2 ≤ C₃ * D.lam v)
    (hl' : |D.lam' v| ≤ C₁ / v * D.lam v) (hl2 : |ℓ2 - D.lam v| ≤ C₁ / v * D.lam v)
    (hbig : 2 * ((B + 1) * (K * C₃) ^ 2 * C₄ ^ 2) * (Real.log v / v) ^ 2 ≤ (v * √v)⁻¹) :
    Lvl D B DC C₁ K lam ℓ2 (D.an (K * C₃) C₄ v) (D.lr v / D.t₀) v := by
  obtain ⟨r1, r2, r3, r4⟩ := lr_bd D v
  have hv0 : 0 < v := by linarith
  have hw : 0 ≤ D.lam v / D.t₀ := div_nonneg hl h0.le
  have hlv : 0 ≤ C₄ * (Real.log v / v) := by positivity
  have hx : 0 ≤ D.lam v / D.t₀ * D.lr v := mul_nonneg hw r1
  have hKC : K ≤ K * C₃ := le_mul_of_one_le_right (by linarith) hC₃
  have hKC0 : 0 ≤ K * C₃ := by positivity
  have e1 : D.lam v * (D.lr v / D.t₀) = D.lam v / D.t₀ * D.lr v := by ring
  have b1 : K * (D.lam v / D.t₀ * D.lr v) ≤ D.an (K * C₃) C₄ v := by
    refine (mul_le_mul_of_nonneg_right hKC hx).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hKC0
  refine ⟨hv, hl, div_nonneg r1 h0.le, mul_nonneg hKC0 (by linarith), by rw [e1]; exact b1, ?_, ?_, ?_, hl', hl2, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hlam (div_nonneg r1 h0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K by linarith)
    refine h2.trans ?_
    rw [show K * (C₃ * D.lam v * (D.lr v / D.t₀)) = K * C₃ * (D.lam v / D.t₀ * D.lr v) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hKC0
  · refine le_trans ?_ b1
    rw [div_eq_mul_inv (D.lam v / D.t₀)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r3 hw) (by linarith)
  · have h1 : v⁻¹ ≤ C₄ * (Real.log v / v) := by
      rw [← one_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hv0.le
    rw [div_eq_mul_inv]
    exact (mul_le_mul hKC (h1.trans (by linarith)) (by positivity) hKC0)
  · obtain ⟨w, hwd⟩ : ∃ w, w = D.lam v / D.t₀ := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = ((1 + D.u v) * √(1 + D.u v))⁻¹ := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by have := D.u_nonneg v; rw [hR]; positivity
    have hR1 : R ≤ 1 := by
      have := D.u_nonneg v
      rw [hR]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith)))
    have he := D.e_pos v
    have he1 := D.e_le v
    have hμ : D.μ v / D.t₀ = w * (1 - D.e v) := by rw [Ck.μ, hwd]; ring
    rw [Ck.ε₁, hμ, hE₁, hE₂, e1, Ck.an]
    rw [← hwd] at hw hW hx ⊢
    rw [← hR] at r4 ⊢
    obtain ⟨M, hM⟩ : ∃ M, M = (B + 1) * (K * C₃) ^ 2 := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    rw [← hM] at hKW hbig
    -- the square of the bound
    have s1 : (w * D.lr v + C₄ * (Real.log v / v)) ^ 2 ≤ 2 * (w * D.lr v) ^ 2 + 2 * (C₄ * (Real.log v / v)) ^ 2 := by
      nlinarith [sq_nonneg (w * D.lr v - C₄ * (Real.log v / v))]
    have s2 : (w * D.lr v) ^ 2 ≤ W * w * (16 * R) := by
      rw [mul_pow, pow_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hW hw) r4 (sq_nonneg _) (mul_nonneg (hw.trans hW) hw)
    have s3 := mul_le_mul_of_nonneg_left (s1.trans (add_le_add_left (mul_le_mul_of_nonneg_left s2 zero_le_two) _)) hM0
    have s4 := mul_le_mul_of_nonneg_right hKW (mul_nonneg hw hR0)
    have s5 : D.e v * (w * D.lr v) ≤ w * D.e v := by
      have := mul_le_mul_of_nonneg_left r2 (mul_nonneg hw he.le); linarith
    have s6 := mul_le_mul_of_nonneg_left s5 hDC
    have s7 : w * D.e v * R ≤ w * D.e v := mul_le_of_le_one_right (mul_nonneg hw he.le) hR1
    have s8 : 0 ≤ w * D.e v := mul_nonneg hw he.le
    have e2 : (B + 1) * (K * C₃ * (w * D.lr v + C₄ * (Real.log v / v))) ^ 2 =
        M * (w * D.lr v + C₄ * (Real.log v / v)) ^ 2 := by rw [hM]; ring
    rw [e2]
    linarith

lemma lvl_tail (h0 : 0 < D.t₀) (hv : 1 ≤ v) (hlog : 1 ≤ Real.log v) (hl : 0 < D.lam v) (hK : 1 ≤ K)
    (hDC : 0 ≤ DC) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) (hE₁ : D.E₁ = 1) (hE₂ : D.E₂ = DC + 1)
    (hθ : v * D.lam v ≤ C₄ * D.θ v) (he : D.e v ≤ v⁻¹)
    (hlam : lam ^ 2 ≤ C₃ * D.lam v)
    (hl' : |D.lam' v| ≤ C₁ / v * D.lam v) (hl2 : |ℓ2 - D.lam v| ≤ C₁ / v * D.lam v)
    (hbig : (B + 1) * (at' (K * C₃) C₄ v) ^ 2 + DC * (v⁻¹ * (C₄ * (Real.log v / v))) ≤ (v * √v)⁻¹) :
    Lvl D B DC C₁ K lam ℓ2 (at' (K * C₃) C₄ v) (Real.log v / D.θ v) v := by
  have hv0 : 0 < v := by linarith
  have hθ0 : 0 < D.θ v := by
    have : 0 < C₄ * D.θ v := (mul_pos hv0 hl).trans_le hθ
    exact (mul_pos_iff_of_pos_left (by linarith)).1 this
  have hw : 0 ≤ D.lam v / D.t₀ := div_nonneg hl.le h0.le
  have hlv : 0 ≤ C₄ * (Real.log v / v) := by positivity
  have hKC : K ≤ K * C₃ := le_mul_of_one_le_right (by linarith) hC₃
  have hKC0 : 0 ≤ K * C₃ := by positivity
  have k1 : D.lam v / D.θ v ≤ C₄ * v⁻¹ := by
    rw [div_le_iff₀ hθ0]
    have := mul_le_mul_of_nonneg_left hθ (inv_pos.2 hv0).le
    rw [← mul_assoc, inv_mul_cancel₀ hv0.ne', one_mul] at this
    linarith
  have hx : D.lam v * (Real.log v / D.θ v) ≤ C₄ * (Real.log v / v) := by
    have := mul_le_mul_of_nonneg_left k1 (show 0 ≤ Real.log v by linarith)
    calc _ = Real.log v * (D.lam v / D.θ v) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hx0 : 0 ≤ D.lam v * (Real.log v / D.θ v) := by positivity
  have hiv : C₄ * v⁻¹ ≤ C₄ * (Real.log v / v) := by
    rw [← one_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hv0.le) (by linarith)
  have hu := D.u_nonneg v
  have he0 := D.e_pos v
  have b1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ C₄ * (Real.log v / v) → K * t ≤ at' (K * C₃) C₄ v := fun ht h =>
    mul_le_mul hKC h ht hKC0
  refine ⟨hv, hl.le, by positivity, mul_nonneg hKC0 hlv, b1 hx0 hx, ?_, ?_, ?_, hl', hl2, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hlam (show 0 ≤ Real.log v / D.θ v by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K by linarith)
    refine h2.trans ?_
    rw [show K * (C₃ * D.lam v * (Real.log v / D.θ v)) = K * C₃ * (D.lam v * (Real.log v / D.θ v)) by ring]
    exact mul_le_mul_of_nonneg_left hx hKC0
  · refine b1 (div_nonneg hw (by linarith)) (le_trans ?_ (k1.trans hiv))
    rw [div_div]
    exact div_le_div_of_nonneg_left hl.le hθ0 (by rw [Ck.θ]; nlinarith)
  · rw [div_eq_mul_inv]
    refine b1 (by positivity) (le_trans ?_ hiv)
    exact le_mul_of_one_le_left (by positivity) hC₄
  · have h1 : D.e v * (D.lam v * (Real.log v / D.θ v)) ≤ v⁻¹ * (C₄ * (Real.log v / v)) :=
      mul_le_mul he hx hx0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hDC
    have hμ : 0 ≤ D.μ v / D.t₀ := div_nonneg (mul_nonneg hl.le (by linarith [D.e_le v])) h0.le
    have h3 : 0 ≤ D.μ v / D.t₀ * ((1 + D.u v) * √(1 + D.u v))⁻¹ := by positivity
    have h4 : 0 ≤ D.lam v / D.t₀ * D.e v := by positivity
    have h5 : 0 ≤ DC * (D.lam v / D.t₀ * D.e v) := by positivity
    rw [Ck.ε₁, hE₁, hE₂]
    linarith

end Sink

end UniverseBirth
