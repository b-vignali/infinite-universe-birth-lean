/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.Gaussian
public import UniverseBirth.Threshold.NoBirth.GaussianSumCalculus
public import UniverseBirth.Threshold.NoBirth.GaussianSumTail
public import UniverseBirth.Threshold.NoBirth.TermNumerics

/-!
# The numerical conditions of one term

From five inequalities on the levels (`Lvl`), the conditions `Sink.Num` hold for the term with the clock `Ck`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Sink

variable {d : ℕ}

/-- The heat solution given by the sum of Gaussian functions, with bounds on its derivatives. -/
lemma exists_heat (d : ℕ) {t₀ : ℝ} (N : ℕ) (h0 : 0 < t₀) : ∃ H : Heat d, H.m = mix t₀ N ∧
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), -t₀ < t → H.At t x ∧
    ‖H.G t x‖ ≤ ‖iteratedFDeriv ℝ 1 (mix t₀ N t) x‖ ∧
    ‖H.L t x‖ ≤ ‖iteratedFDeriv ℝ 2 (mix t₀ N t) x‖ ∧
    ‖H.Gh t x‖ ≤ d * ‖iteratedFDeriv ℝ 3 (mix t₀ N t) x‖ ∧
    |H.hh t x| ≤ (d : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 4 (mix t₀ N t) x‖ := by
  obtain ⟨G, Gh, L, h, hh, H⟩ := JMix.mixJet d t₀ N h0
  refine ⟨⟨mix t₀ N, G, Gh, L, h, hh⟩, rfl, fun t x ht => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := H t x ht
  exact ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8⟩

/-- The scalar functions of a clock, with the bound `a`. -/
noncomputable def Ck.sc (D : Ck) (a : ℝ → ℝ) : Sc := ⟨D.θ, D.μ, D.μ', D.ε, D.ε₁, D.ε₂, D.c, D.c₁, D.c₂, a⟩

/-- The constant `K` is large. -/
structure Ks (d : ℕ) (E₁ E₂ C C₁ : ℝ) (p : ℕ) (K : ℝ) : Prop where
  K1 : 1 ≤ K
  E₁0 : 0 ≤ E₁
  E₂0 : 0 ≤ E₂
  C0 : 0 ≤ C
  C₁0 : 0 ≤ C₁
  k1 : C ^ 2 ≤ K
  k2 : C ≤ K
  k3 : 8 * (d * C) ≤ K
  k4 : 16 * (d * C * (C₁ + 1)) ≤ K
  k5 : 16 * (d ^ 2 * C) ≤ K
  k6 : 4 * (d * C) ^ 2 ≤ K
  k7 : E₁ + 2 * E₂ + 2 ≤ K
  k8 : 4 * (E₁ / 2 * (C₁ + 5 / 2) + E₂ * (C₁ + 2) + 3 / 2) ≤ K
  k9 : 8 * (p : ℝ) ≤ K
  k10 : 16 * (p * (p + 1) : ℝ) ≤ K

lemma exists_Ks (d : ℕ) {E₁ E₂ C C₁ : ℝ} (p : ℕ) (h1 : 0 ≤ E₁) (h2 : 0 ≤ E₂) (h3 : 0 ≤ C) (h4 : 0 ≤ C₁) (M : ℝ) :
    ∃ K, M ≤ K ∧ Ks d E₁ E₂ C C₁ p K := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have a1 : 0 ≤ C ^ 2 := by positivity
  have a3 : 0 ≤ 8 * (d * C) := by positivity
  have a4 : 0 ≤ 16 * (d * C * (C₁ + 1)) := by positivity
  have a5 : 0 ≤ 16 * (d ^ 2 * C) := by positivity
  have a6 : 0 ≤ 4 * (d * C) ^ 2 := by positivity
  have a8 : 0 ≤ 4 * (E₁ / 2 * (C₁ + 5 / 2) + E₂ * (C₁ + 2) + 3 / 2) := by positivity
  have a10 : 0 ≤ 16 * (p * (p + 1) : ℝ) := by positivity
  have aM := abs_nonneg M
  have := le_abs_self M
  refine ⟨|M| + 1 + C ^ 2 + C + 8 * (d * C) + 16 * (d * C * (C₁ + 1)) + 16 * (d ^ 2 * C) + 4 * (d * C) ^ 2 +
    (E₁ + 2 * E₂ + 2) + 4 * (E₁ / 2 * (C₁ + 5 / 2) + E₂ * (C₁ + 2) + 3 / 2) + 8 * p + 16 * (p * (p + 1)),
    by linarith, ?_⟩
  constructor <;> linarith

/-- The inequalities at the level `v`: `lam` is the unit of length of the coordinates, `ℓ2` the diffusion, `ρ` the
square of the inverse width of the term. -/
structure Lvl (D : Ck) (B DC C₁ K lam ℓ2 a ρ v : ℝ) : Prop where
  v1 : 1 ≤ v
  l0 : 0 ≤ D.lam v
  ρ0 : 0 ≤ ρ
  a0 : 0 ≤ a
  h1 : K * (D.lam v * ρ) ≤ a
  h2 : K * (lam ^ 2 * ρ) ≤ a
  h3 : K * (D.lam v / D.t₀ / (1 + D.u v)) ≤ a
  h4 : K / v ≤ a
  l' : |D.lam' v| ≤ C₁ / v * D.lam v
  l2 : |ℓ2 - D.lam v| ≤ C₁ / v * D.lam v
  gain : (B + 1) * a ^ 2 + DC * (D.e v * (D.lam v * ρ)) ≤ -D.ε₁ v

section

variable {D : Ck} {B C C₁ K lam ℓ2 a ρ v : ℝ}

/-- If `K x ≤ a`, `K y ≤ a` and `n ≤ K`, then `n x y ≤ a²`. -/
lemma mul_le_sq {K a x y n : ℝ} (hK : 1 ≤ K) (hn : n ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : K * x ≤ a) (h2 : K * y ≤ a) :
    n * (x * y) ≤ a ^ 2 := by
  have h3 := mul_nonneg hx hy
  have h4 : 0 ≤ K * x := by positivity
  have h5 := mul_le_mul h1 h2 (by positivity) (h4.trans h1)
  have h6 := mul_le_mul_of_nonneg_right hn h3
  have h7 : K * (x * y) ≤ K * (K * (x * y)) := le_mul_of_one_le_left (by positivity) hK
  calc _ ≤ _ := h6
    _ ≤ _ := h7
    _ = K * x * (K * y) := by ring
    _ ≤ a * a := h5
    _ = _ := by ring

lemma e_bd (D : Ck) (v : ℝ) : D.e v ≤ (1 + D.u v)⁻¹ ∧ D.e v ≤ 2 * ((1 + D.u v)⁻¹) ^ 2 := by
  have hu := D.u_nonneg v
  obtain ⟨h1, h2⟩ := exp_mul_le hu
  have h3 : 0 < 1 + D.u v := by linarith
  constructor
  · rw [← one_div, le_div_iff₀ h3, mul_comm]; exact h1
  · rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact h2

/-- The bounds of the exponent. -/
lemma bd_ε {p : ℕ} (hK : Ks d D.E₁ D.E₂ C C₁ p K) (h0 : 0 < D.t₀) {DC : ℝ} (h : Lvl D B DC C₁ K lam ℓ2 a ρ v) :
    |D.ε₁ v| ≤ a / 2 ∧ |D.ε₂ v| ≤ a ^ 2 / 4 ∧ 0 ≤ D.μ v ∧ D.μ v ≤ D.lam v ∧
      |D.μ' v| ≤ D.lam v * (C₁ / v + D.lam v / D.t₀ / (1 + D.u v)) := by
  have hu := D.u_nonneg v
  have hv0 : 0 < v := by linarith [h.v1]
  have he := D.e_pos v
  have he1 := D.e_le v
  obtain ⟨he2, he3⟩ := e_bd D v
  have hl := h.l0
  have hl' := h.l'
  have hw : 0 ≤ D.lam v / D.t₀ := div_nonneg hl h0.le
  have hK1 := hK.K1; have hE1 := hK.E₁0; have hE2 := hK.E₂0; have hC1 := hK.C₁0
  have h3 := h.h3; have h4 := h.h4
  have hk7 := hK.k7; have hk8 := hK.k8
  have ha := h.a0
  have hiv : 0 < v⁻¹ := inv_pos.2 hv0
  -- names
  obtain ⟨U, hU⟩ : ∃ U, U = (1 + D.u v)⁻¹ := ⟨_, rfl⟩
  have hU0 : 0 < U := hU ▸ inv_pos.2 (by linarith)
  have hU1 : U ≤ 1 := hU ▸ inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨R, hR⟩ : ∃ R, R = (√(1 + D.u v))⁻¹ := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hR1 : R ≤ 1 := hR ▸ inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (√v)⁻¹ := ⟨_, rfl⟩
  have hQ0 : 0 < Q := hQ ▸ inv_pos.2 (Real.sqrt_pos.2 hv0)
  have hQ1 : Q ≤ 1 := hQ ▸ inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h.v1)
  obtain ⟨w, hwd⟩ : ∃ w, w = D.lam v / D.t₀ := ⟨_, rfl⟩
  rw [← hwd] at hw h3 ⊢
  rw [← hU] at he2 he3
  rw [div_eq_mul_inv, ← hU] at h3
  rw [div_eq_mul_inv] at h4
  have hμw : D.μ v / D.t₀ = w * (1 - D.e v) := by rw [Ck.μ, hwd]; ring
  have hμ0 : 0 ≤ D.μ v := mul_nonneg hl (by linarith)
  have hμ1 : D.μ v ≤ D.lam v := by
    have := mul_nonneg hl he.le; rw [Ck.μ]; linarith
  have hμ'w : D.μ' v / D.t₀ = D.lam' v / D.t₀ * (1 - D.e v) - w * (D.e v * (w * (1 - D.e v))) := by
    rw [Ck.μ', hμw, hwd]; ring
  have hx : 0 ≤ w * U := by positivity
  have hwe : w * D.e v ≤ w * U := mul_le_mul_of_nonneg_left he2 hw
  have hl'w : |D.lam' v / D.t₀| ≤ C₁ * (w * v⁻¹) := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    refine hl'.trans (le_of_eq ?_); rw [hwd]; field_simp
  have hs : 0 ≤ 1 - D.e v := by linarith
  have hs1 : 1 - D.e v ≤ 1 := by linarith
  have hx1 : K * (w * U) ≤ a := h3
  have hy1 : K * v⁻¹ ≤ a := h4
  -- bounds of the products by `x = w U` and `y = 1 / v`
  have i1 : w * (1 - D.e v) * (U * R) ≤ w * U := by
    have : w * (1 - D.e v) * (U * R) ≤ w * 1 * (U * 1) := by gcongr
    linarith
  have i10 : 0 ≤ w * (1 - D.e v) * (U * R) := by positivity
  have i2 : v⁻¹ * Q ≤ v⁻¹ := mul_le_of_le_one_right hiv.le hQ1
  have E1 : D.ε₁ v = -(D.E₁ / 2 * (w * (1 - D.e v) * (U * R))) - D.E₂ * (w * D.e v) - v⁻¹ * Q := by
    rw [Ck.ε₁, hμw, hU, hR, hQ, ← hwd, mul_inv, mul_inv]
  have E2 : D.ε₂ v = -(D.E₁ / 2 * ((D.lam' v / D.t₀ * (1 - D.e v) - w * (D.e v * (w * (1 - D.e v)))) * (U * R) +
      3 / 2 * (w * (1 - D.e v)) ^ 2 * (U ^ 2 * R))) -
      D.E₂ * (D.lam' v / D.t₀ * D.e v + w * (D.e v * (w * (1 - D.e v)))) + 3 / 2 * (v⁻¹ ^ 2 * Q) := by
    rw [Ck.ε₂, hμw, hμ'w, hU, hR, hQ, ← hwd, mul_inv, mul_inv, mul_inv, inv_pow, inv_pow]
  refine ⟨?_, ?_, hμ0, hμ1, ?_⟩
  · have j1 := mul_le_mul_of_nonneg_left i1 (show 0 ≤ D.E₁ / 2 by linarith)
    have j2 := mul_le_mul_of_nonneg_left hwe hE2
    have j3 := mul_nonneg (show 0 ≤ D.E₁ / 2 by linarith) i10
    have j4 := mul_nonneg hE2 (mul_nonneg hw he.le)
    have j5 : 0 ≤ v⁻¹ * Q := by positivity
    have j6 : (D.E₁ / 2 + D.E₂) * (w * U) + v⁻¹ ≤ a / 2 := by
      have k1 : (D.E₁ / 2 + D.E₂ + 1) * max (w * U) v⁻¹ ≤ a / 2 := by
        have k2 : K * max (w * U) v⁻¹ ≤ a := by
          rcases le_total (w * U) v⁻¹ with h | h
          · rwa [max_eq_right h]
          · rwa [max_eq_left h]
        have k3 : 0 ≤ max (w * U) v⁻¹ := hx.trans (le_max_left _ _)
        have := mul_le_mul_of_nonneg_right hk7 k3; linarith
      have k4 := mul_le_mul_of_nonneg_left (le_max_left (w * U) v⁻¹) (show 0 ≤ D.E₁ / 2 + D.E₂ by linarith)
      have k5 := le_max_right (w * U) v⁻¹
      linarith
    rw [E1, abs_le]; constructor <;> linarith
  · have mx : ∃ X, w * U ≤ X ∧ v⁻¹ ≤ X ∧ 0 ≤ X ∧ K * X ≤ a := by
      refine ⟨max (w * U) v⁻¹, le_max_left _ _, le_max_right _ _, hx.trans (le_max_left _ _), ?_⟩
      rcases le_total (w * U) v⁻¹ with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    obtain ⟨X, X1, X2, X0, X3⟩ := mx
    have t1 : |D.lam' v / D.t₀ * (1 - D.e v) * (U * R)| ≤ C₁ * X ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (show 0 ≤ U * R by positivity)]
      calc _ ≤ C₁ * (w * v⁻¹) * 1 * (U * 1) := by gcongr
        _ = C₁ * (w * U * v⁻¹) := by ring
        _ ≤ C₁ * (X * X) := by gcongr
        _ = _ := by ring
    have t2 : |w * (D.e v * (w * (1 - D.e v))) * (U * R)| ≤ X ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ w * (U * (w * 1)) * (U * 1) := by gcongr
        _ = (w * U) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have t3 : |(w * (1 - D.e v)) ^ 2 * (U ^ 2 * R)| ≤ X ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ (w * 1) ^ 2 * (U ^ 2 * 1) := by gcongr
        _ = (w * U) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have t4 : |D.lam' v / D.t₀ * D.e v| ≤ C₁ * X ^ 2 := by
      rw [abs_mul, abs_of_pos he]
      calc _ ≤ C₁ * (w * v⁻¹) * U := by gcongr
        _ = C₁ * (w * U * v⁻¹) := by ring
        _ ≤ C₁ * (X * X) := by gcongr
        _ = _ := by ring
    have t5 : |w * (D.e v * (w * (1 - D.e v)))| ≤ 2 * X ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ w * (2 * U ^ 2 * (w * 1)) := by gcongr
        _ = 2 * (w * U) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have t6 : |v⁻¹ ^ 2 * Q| ≤ X ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ X ^ 2 * 1 := by gcongr
        _ = _ := by ring
    have hX2 : 4 * (D.E₁ / 2 * (C₁ + 5 / 2) + D.E₂ * (C₁ + 2) + 3 / 2) * (X * X) ≤ a ^ 2 := mul_le_sq hK1 hk8 X0 X0 X3 X3
    have t7 : |(D.lam' v / D.t₀ * (1 - D.e v) - w * (D.e v * (w * (1 - D.e v)))) * (U * R) +
      3 / 2 * (w * (1 - D.e v)) ^ 2 * (U ^ 2 * R)| ≤ (C₁ + 5 / 2) * X ^ 2 := by
      have := abs_le.1 t1; have := abs_le.1 t2; have := abs_le.1 t3
      rw [abs_le]; constructor <;> linarith
    have t8 : |D.lam' v / D.t₀ * D.e v + w * (D.e v * (w * (1 - D.e v)))| ≤ (C₁ + 2) * X ^ 2 := by
      have := abs_le.1 t4; have := abs_le.1 t5
      rw [abs_le]; constructor <;> linarith
    have t9 := mul_le_mul_of_nonneg_left t7 (show 0 ≤ D.E₁ / 2 by linarith)
    have t10 := mul_le_mul_of_nonneg_left t8 hE2
    rw [← abs_of_nonneg (show 0 ≤ D.E₁ / 2 by linarith), ← abs_mul, abs_of_nonneg (show 0 ≤ D.E₁ / 2 by linarith)] at t9
    rw [← abs_of_nonneg hE2, ← abs_mul, abs_of_nonneg hE2] at t10
    have t9' := abs_le.1 t9; have t10' := abs_le.1 t10; have t6' := abs_le.1 t6
    rw [E2, abs_le]; constructor <;> linarith
  · have e3 : D.μ' v = D.lam' v * (1 - D.e v) - D.lam v * (D.e v * (w * (1 - D.e v))) := by rw [Ck.μ', hμw]
    rw [e3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg (mul_nonneg hl (mul_nonneg he.le (mul_nonneg hw hs)))]
    have m1 : |D.lam' v| * (1 - D.e v) ≤ C₁ / v * D.lam v := (mul_le_of_le_one_right (abs_nonneg _) hs1).trans hl'
    have m2 : D.lam v * (D.e v * (w * (1 - D.e v))) ≤ D.lam v * (U * (w * 1)) := by gcongr
    rw [div_eq_mul_inv w, ← hU]
    exact (add_le_add m1 m2).trans (le_of_eq (by ring))

/-- **The conditions of one term**, from the inequalities on the levels and the bounds on the derivatives of the sum
of Gaussian functions. -/
lemma num_of {p : ℕ} {q ω : ℝ} {N : ℕ} {H : Heat d} {y : EuclideanSpace ℝ (Fin d)} (h0 : 0 < D.t₀) (hp : D.p = p)
    (hK : Ks d D.E₁ D.E₂ C C₁ p K) (hHm : H.m = mix D.t₀ N)
    (hH : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), -D.t₀ < t → H.At t x ∧
      ‖H.G t x‖ ≤ ‖iteratedFDeriv ℝ 1 (mix D.t₀ N t) x‖ ∧ ‖H.L t x‖ ≤ ‖iteratedFDeriv ℝ 2 (mix D.t₀ N t) x‖ ∧
      ‖H.Gh t x‖ ≤ d * ‖iteratedFDeriv ℝ 3 (mix D.t₀ N t) x‖ ∧
      |H.hh t x| ≤ (d : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 4 (mix D.t₀ N t) x‖)
    (hL : HasDerivAt D.Lam (D.lam v) v) (hl : HasDerivAt D.lam (D.lam' v) v)
    (h : Lvl D (100 * q ^ 2 * (1 + d)) (d * C) C₁ K lam ℓ2 a ρ v) {af : ℝ → ℝ} (hω : ω ≤ a) (hδ : a ^ 2 ≤ δq q)
    (hD : ∀ i ≤ 4, 1 ≤ i → ‖iteratedFDeriv ℝ i (mix D.t₀ N (D.θ v)) y‖ ≤
      C * ρ ^ ((i : ℝ) / 2) * (D.c v + mix D.t₀ N (D.θ v) y)) :
    Num H (D.sc af) lam q ω ℓ2 v a y := by
  subst hp
  have hv0 : 0 < v := by linarith [h.v1]
  have hu := D.u_nonneg v
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : (0 : ℝ) ≤ D.p := Nat.cast_nonneg _
  have hθ : -D.t₀ < D.θ v := by have := mul_nonneg h0.le hu; rw [Ck.θ]; linarith
  have hθ0 : 0 < D.θ v + D.t₀ := by linarith
  have hm := Mix.mix_nonneg (d := d) h0 hθ0 N y
  obtain ⟨g0, g1, g2, g3, g4⟩ := hH (D.θ v) y hθ
  obtain ⟨b1, b2, b3, b4, b5⟩ := bd_ε hK h0 h
  have hc0 : 0 ≤ D.c v := inv_nonneg.2 (pow_nonneg hv0.le _)
  have hC := hK.C0; have hK1 := hK.K1; have hC1 := hK.C₁0
  have h1 := h.h1; have h2 := h.h2; have h3 := h.h3; have h4 := h.h4
  have hl0 := h.l0; have ha := h.a0; have hρ := h.ρ0; have hl2 := h.l2
  have he := D.e_pos v
  obtain ⟨s, hs⟩ : ∃ s, s = √ρ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsq : s ^ 2 = ρ := by rw [hs, Real.sq_sqrt hρ]
  have hD' : ∀ i ≤ 4, 1 ≤ i → ‖iteratedFDeriv ℝ i (mix D.t₀ N (D.θ v)) y‖ ≤
      C * s ^ i * (D.c v + H.m (D.θ v) y) := fun i h1 h2 => by
    have := hD i h1 h2; rw [Mix.rpow_half hρ, ← hs] at this; rwa [hHm]
  have hm' : 0 ≤ H.m (D.θ v) y := by rw [hHm]; exact hm
  have hiv : 0 < v⁻¹ := inv_pos.2 hv0
  rw [div_eq_mul_inv] at h4
  have hx : 0 ≤ D.lam v * ρ := by positivity
  have hz : 0 ≤ lam ^ 2 * ρ := by positivity
  have hw : 0 ≤ D.lam v / D.t₀ / (1 + D.u v) := div_nonneg (div_nonneg hl0 h0.le) (by linarith)
  have L1 : ∀ {x n : ℝ}, 0 ≤ x → K * x ≤ a → n ≤ K → n * x ≤ a := fun hx h hn =>
    (mul_le_mul_of_nonneg_right hn hx).trans h
  refine ⟨Ck.dθ h0 hL, Ck.dμ h0 hL hl, Ck.dε h0 hL hv0, Ck.dε₁ h0 hL hl hv0, Ck.dc hv0, Ck.dc₁ hv0, g0, ha, hω, hδ, b3, hc0, hm', ?_,
    b1, b2, ?_, ?_, ?_⟩
  · have htr : |H.h (D.θ v) y| ≤ d * ‖H.L (D.θ v) y‖ := by rw [← g0.tr]; exact abs_tr_le _
    refine ⟨C * s ^ 1, C * s ^ 2, d * C * s ^ 2, d * C * s ^ 3, d ^ 2 * C * s ^ 4, by positivity, by positivity,
      g1.trans (hD' 1 (by norm_num) le_rfl), g2.trans (hD' 2 (by norm_num) (by norm_num)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · refine htr.trans ((mul_le_mul_of_nonneg_left (g2.trans (hD' 2 (by norm_num) (by norm_num))) hd).trans
        (le_of_eq (by simp only [Ck.sc]; ring)))
    · refine g3.trans ((mul_le_mul_of_nonneg_left (hD' 3 (by norm_num) (by norm_num)) hd).trans
        (le_of_eq (by simp only [Ck.sc]; ring)))
    · refine g4.trans ((mul_le_mul_of_nonneg_left (hD' 4 le_rfl (by norm_num)) (sq_nonneg _)).trans
        (le_of_eq (by simp only [Ck.sc]; ring)))
    · have := L1 hz h2 hK.k1
      refine le_trans (le_of_eq ?_) this; rw [← hsq]; ring
    · have := L1 hz h2 hK.k2
      refine le_trans (le_of_eq ?_) this; rw [← hsq]; ring
    · have h5 := L1 hx h1 hK.k3
      have h6 : D.μ v * (d * C * s ^ 2) ≤ D.lam v * (d * C * s ^ 2) := mul_le_mul_of_nonneg_right b4 (by positivity)
      change D.μ v * _ ≤ _
      rw [hsq] at h6 ⊢; linarith
    · have h6 := mul_le_mul_of_nonneg_right b5 (show 0 ≤ d * C * s ^ 2 by positivity)
      have h7 := mul_le_sq hK1 hK.k4 hx hiv.le h1 h4
      have h8 := mul_le_sq hK1 hK.k4 hx hw h1 h3
      change |D.μ' v| * _ ≤ _
      obtain ⟨X, hX⟩ : ∃ X, X = D.lam v / D.t₀ / (1 + D.u v) := ⟨_, rfl⟩
      rw [← hX] at h6 h8 hw
      have k := hK.k4
      have h9 : 16 * (d * C * (C₁ + 1)) * (D.lam v * ρ * v⁻¹) ≤ a ^ 2 := h7
      have hM : ∃ Y, X ≤ Y ∧ v⁻¹ ≤ Y ∧ K * Y ≤ a := by
        refine ⟨max X v⁻¹, le_max_left _ _, le_max_right _ _, ?_⟩
        rcases le_total X v⁻¹ with h | h
        · rwa [max_eq_right h]
        · rw [max_eq_left h, hX]; exact h3
      obtain ⟨Y, Y1, Y2, Y3⟩ := hM
      have h10 := mul_le_sq hK1 k hx (hw.trans Y1) h1 Y3
      have h11 : C₁ / v + X ≤ (C₁ + 1) * Y := by
        rw [div_eq_mul_inv]; have := mul_le_mul_of_nonneg_left Y2 hC1; linarith
      have h12 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ D.lam v * (d * C * s ^ 2) by positivity)
      rw [hsq] at h6 h12 ⊢; linarith
    · have h5 := mul_le_sq hK1 hK.k5 hx hx h1 h1
      have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b3 b4 2) (show 0 ≤ d ^ 2 * C * s ^ 4 by positivity)
      change D.μ v ^ 2 * _ ≤ _
      have e : s ^ 4 = ρ ^ 2 := by rw [← hsq]; ring
      rw [e] at h6 ⊢; linarith
    · have h5 := mul_le_sq hK1 hK.k6 hx hx h1 h1
      have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b3 b4 2) (show 0 ≤ (d * C * s ^ 3) ^ 2 by positivity)
      have h7 : lam ^ 2 * ρ ≤ a := by have := L1 hz h2 hK1; rwa [one_mul] at this
      change 4 * (lam ^ 2 * (D.μ v ^ 2 * _)) ≤ _
      calc _ ≤ 4 * (lam ^ 2 * (D.lam v ^ 2 * (d * C * s ^ 3) ^ 2)) := by gcongr
        _ = lam ^ 2 * ρ * (4 * (d * C) ^ 2 * (D.lam v * ρ * (D.lam v * ρ))) := by rw [← hsq]; ring
        _ ≤ a * a ^ 2 := mul_le_mul h7 h5 (by positivity) ha
        _ = _ := by ring
    · have h5 : |ℓ2 - D.μ v| ≤ C₁ / v * D.lam v + D.lam v * D.e v := by
        have e : ℓ2 - D.μ v = (ℓ2 - D.lam v) + D.lam v * D.e v := by rw [Ck.μ]; ring
        rw [e]; refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (mul_nonneg hl0 he.le)]; linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ d * C * s ^ 2 by positivity)
      have h7 := mul_le_sq hK1 (hK.k4.trans' (show d * C * C₁ ≤ _ by
        have : 0 ≤ d * C * C₁ := by positivity
        have : 0 ≤ d * C := by positivity
        linarith)) hx hiv.le h1 h4
      have h8 := h.gain
      change |ℓ2 - D.μ v| * _ + D.ε₁ v ≤ _
      rw [hsq] at h6 ⊢
      rw [div_eq_mul_inv] at h6
      linarith
  · exact neg_nonpos.2 (mul_nonneg (div_nonneg hp0 hv0.le) hc0)
  · have h5 := L1 hiv.le h4 hK.k9
    change |-(D.p / v * D.c v)| ≤ a / 8 * D.c v
    rw [abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hp0 hv0.le) hc0), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) hc0
  · have h5 := mul_le_sq hK1 hK.k10 hiv.le hiv.le h4 h4
    change |D.p * (D.p + 1) / v ^ 2 * D.c v| ≤ a ^ 2 / 16 * D.c v
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ hc0
    have e : D.p * (D.p + 1) / v ^ 2 = D.p * (D.p + 1) * (v⁻¹ * v⁻¹) := by field_simp
    rw [e]; linarith

end

end Sink

end UniverseBirth
