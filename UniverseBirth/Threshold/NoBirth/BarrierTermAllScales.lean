/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.Clock
public import UniverseBirth.Threshold.NoBirth.GaussianSumDerivatives

/-!
# One term of the sinking barrier, at all the scales

The constants are chosen in this order: the exponent, `K`, the width `A`, then the first level `v₀`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Sink

variable {d : ℕ}

lemma ev_log_sq (M : ℝ) : ∀ᶠ v : ℝ in atTop, M * (Real.log v / v) ^ 2 ≤ (v * √v)⁻¹ := by
  have h1 := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).bound (show 0 < 1 / (|M| + 1) by positivity)
  filter_upwards [h1, eventually_ge_atTop 1] with v h1 h2
  have hv : 0 < v := by linarith
  have hs := Real.sqrt_pos.2 hv
  have hl := Real.log_nonneg h2
  have hr : 0 ≤ v ^ (1 / 4 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hr] at h1
  have h3 := pow_le_pow_left₀ hl h1 2
  have e1 : (v ^ (1 / 4 : ℝ)) ^ 2 = √v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, Real.sqrt_eq_rpow]; norm_num
  rw [mul_pow, e1] at h3
  have hM := le_abs_self M
  have hM0 := abs_nonneg M
  have h4 : M * Real.log v ^ 2 ≤ √v := by
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |M| + 1 by linarith)
    have h6 : (|M| + 1) * ((1 / (|M| + 1)) ^ 2 * √v) = 1 / (|M| + 1) * √v := by field_simp
    have h7 : 1 / (|M| + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h8 := mul_le_mul_of_nonneg_right h7 hs.le
    have h9 := mul_le_mul_of_nonneg_right (show M ≤ |M| + 1 by linarith) (sq_nonneg (Real.log v))
    linarith
  have e2 : √v * √v = v := Real.mul_self_sqrt hv.le
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine h4.trans (le_of_eq ?_)
  generalize √v = s at hs e2
  rw [← e2]; field_simp

lemma ev_log_div (M : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ v : ℝ in atTop, M * (Real.log v / v) ≤ δ := by
  have h1 := Real.isLittleO_log_id_atTop.bound (show 0 < δ / (|M| + 1) by positivity)
  filter_upwards [h1, eventually_ge_atTop 1] with v h1 h2
  have hv : 0 < v := by linarith
  have hl := Real.log_nonneg h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, id, abs_of_pos hv] at h1
  have h3 : Real.log v / v ≤ δ / (|M| + 1) := (div_le_iff₀ hv).2 h1
  have h4 : 0 ≤ Real.log v / v := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |M| + 1 by positivity)
  have h6 : (|M| + 1) * (δ / (|M| + 1)) = δ := by field_simp
  have h7 := mul_le_mul_of_nonneg_right (show M ≤ |M| + 1 by linarith [le_abs_self M]) h4
  linarith

/-- The conditions on the first level. -/
structure Lev0 (U : Reg d) (M A κ δ : ℝ) (p : ℕ) (v : ℝ) : Prop where
  v1 : U.v U.η₁ ≤ v
  v3 : 3 ≤ v
  log1 : 1 ≤ Real.log v
  sq : M * (Real.log v / v) ^ 2 ≤ (v * √v)⁻¹
  small : M * (Real.log v / v) ≤ δ
  time : 4 * A * C2 U * Real.log v ≤ v
  floor : ∀ t : ℝ, v * lm U v ≤ gm U 2 ^ 3 * t → v ^ (-κ) * t ^ (-(d : ℝ) / 2) ≤ (v ^ p)⁻¹

lemma ev_lev0 (U : Reg d) (M A : ℝ) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (M A δ : ℝ), 0 < δ → ∀ᶠ v : ℝ in atTop, Lev0 U M A κ δ p v := by
  obtain ⟨p', hp', hlen⟩ := Stat.len_ge U
  refine ⟨p + (2 * p' : ℕ) * (d / 2) + 1, by positivity, fun M A δ hδ => ?_⟩
  have hg : 0 < gm U 2 := Real.exp_pos _
  filter_upwards [eventually_ge_atTop (U.v U.η₁), eventually_ge_atTop 3, hlen,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, ev_log_sq M, ev_log_div M hδ,
    ev_log_div (4 * A * C2 U) one_pos, eventually_ge_atTop (gm U 2 ^ 4)] with v h1 h2 h3 h4 h5 h6 h7 h8
  have hv : 0 < v := by linarith
  have hv1 : 1 ≤ v := by linarith
  refine ⟨h1, h2, h4, h5, h6, ?_, fun t ht => ?_⟩
  · rw [← mul_div_assoc, div_le_one hv] at h7; exact h7
  · have hq := (lm_mem U h1).2
    have k1 : (v ^ (2 * p'))⁻¹ ≤ qt U v := by
      rw [qt_eq U h1, mul_comm, pow_mul, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) h3 2
    have k2 : (v ^ (2 * p'))⁻¹ ≤ t := by
      have k3 : v * (v ^ (2 * p'))⁻¹ ≤ v * t := by
        calc v * (v ^ (2 * p'))⁻¹ ≤ v * (gm U 2 * lm U v) := mul_le_mul_of_nonneg_left (k1.trans hq) hv.le
          _ = gm U 2 * (v * lm U v) := by ring
          _ ≤ gm U 2 * (gm U 2 ^ 3 * t) := mul_le_mul_of_nonneg_left ht hg.le
          _ = gm U 2 ^ 4 * t := by ring
          _ ≤ v * t := by
            refine mul_le_mul_of_nonneg_right h8 ?_
            have : 0 < gm U 2 ^ 3 * t := (mul_pos hv (lm_pos U v)).trans_le ht
            exact ((mul_pos_iff_of_pos_left (by positivity)).1 this).le
      exact le_of_mul_le_mul_left k3 hv
    have k4 : 0 < (v ^ (2 * p'))⁻¹ := by positivity
    have k5 : t ^ (-(d : ℝ) / 2) ≤ v ^ (((2 * p' : ℕ) : ℝ) * (d / 2)) := by
      refine (Real.rpow_le_rpow_of_nonpos k4 k2 (by have := Nat.cast_nonneg (α := ℝ) d; linarith)).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_neg hv.le, ← Real.rpow_mul hv.le]; congr 1; ring
    calc _ ≤ v ^ (-(p + (2 * p' : ℕ) * ((d : ℝ) / 2) + 1)) * v ^ (((2 * p' : ℕ) : ℝ) * (d / 2)) := by gcongr
      _ = v ^ (-((p : ℝ) + 1)) := by rw [← Real.rpow_add hv]; congr 1; ring
      _ ≤ v ^ (-(p : ℝ)) := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
      _ = _ := by rw [Real.rpow_neg hv.le, Real.rpow_natCast]

/-- **One term, at all the scales.** `s` is the shift of the levels, `lam` the unit of length. -/
theorem exists_term (U : Reg d) (p : ℕ) {q Cω : ℝ} (hq : 1 ≤ q) :
    ∃ A E v₀ : ℝ, 1 ≤ A ∧ 0 ≤ E ∧ U.v U.η₁ ≤ v₀ ∧ 3 ≤ v₀ ∧
    ∀ (J V s : ℝ) (N : ℕ), 4 * v₀ ≤ J → J / 2 ≤ V → V ≤ 4 * J → J ^ 10 ≤ 4 ^ N * (ck U A E p J V).t₀ →
    ∀ H : Heat d, H.m = mix (ck U A E p J V).t₀ N →
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), -(ck U A E p J V).t₀ < t → H.At t x ∧
      ‖H.G t x‖ ≤ ‖iteratedFDeriv ℝ 1 (mix (ck U A E p J V).t₀ N t) x‖ ∧
      ‖H.L t x‖ ≤ ‖iteratedFDeriv ℝ 2 (mix (ck U A E p J V).t₀ N t) x‖ ∧
      ‖H.Gh t x‖ ≤ d * ‖iteratedFDeriv ℝ 3 (mix (ck U A E p J V).t₀ N t) x‖ ∧
      |H.hh t x| ≤ (d : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 4 (mix (ck U A E p J V).t₀ N t) x‖) →
    ∃ af : ℝ → ℝ, ∀ (lam ω b : ℝ) (z : EuclideanSpace ℝ (Fin d)) (l : ℝ → ℝ) (P : Set (ℝ × EuclideanSpace ℝ (Fin d))),
      0 ≤ b → (∀ v x, (v, x) ∈ P → v₀ ≤ v - s ∧ v - s ≤ 4 * J ∧ lam ^ 2 ≤ gm U 2 ^ 2 * lm U (v - s) ∧
        l v * lam ^ 2 = qt U (v - s) ∧ ω ≤ Cω / (v - s) ∧ ‖lam • x - z‖ ^ 2 ≤ J ^ 10) →
      Prop' (ctr H ((ck U A E p J V).sc af) b lam s z) af P q l ω (δq q) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq0 : 0 < q := by linarith
  have hδ := rw'_pos d hq
  obtain ⟨κ, hκ, hev⟩ := ev_lev0 U 0 1 p one_pos le_rfl
  obtain ⟨Ca, hCa⟩ := Mix.mixDeriv d
  obtain ⟨Cb, hCb⟩ := UniverseBirth.JMix.mixTail d κ hκ
  obtain ⟨C, hC⟩ : ∃ C, C = |Ca| + |Cb| := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hCa' : Ca ≤ C := by rw [hC]; linarith [le_abs_self Ca, abs_nonneg Cb]
  have hCb' : Cb ≤ C := by rw [hC]; linarith [le_abs_self Cb, abs_nonneg Ca]
  have hdC : 0 ≤ d * C := mul_nonneg hd hC0
  obtain ⟨K, hKω, hK⟩ := exists_Ks d (E₁ := 1) (E₂ := d * C + 1) (C := C) (C₁ := C1 U) p zero_le_one (by linarith)
    hC0 (C1_nonneg U) Cω
  have hK1 := hK.K1
  have hg := one_le_gm U one_le_two
  obtain ⟨C₃, hC₃⟩ : ∃ C, C = gm U 2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₄, hC₄⟩ : ∃ C, C = gm U 2 ^ 3 := ⟨_, rfl⟩
  have c3 : 1 ≤ C₃ := hC₃ ▸ one_le_pow₀ hg
  have c4 : 1 ≤ C₄ := hC₄ ▸ one_le_pow₀ hg
  have c2 := one_le_C2 U
  obtain ⟨B, hB⟩ : ∃ B, B = 100 * q ^ 2 * (1 + d) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = 64 * ((B + 1) * (K * C₃) ^ 2) * C2 U := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = 2 * (K * C₃ * C2 U) / rw' d q := ⟨_, rfl⟩
  have p1 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have p2 : 0 ≤ a₂ := by rw [ha₂]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + a₁ + a₂ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * ((B + 1) * (K * C₃) ^ 2 * C₄ ^ 2) + d * C * C₄ + K * C₃ * C₄ := ⟨_, rfl⟩
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.1 (hev M A (rw' d q / 2) (by linarith))
  refine ⟨A, d * C + 1, v₀, hA1, by linarith, (hv₀ v₀ le_rfl).v1, (hv₀ v₀ le_rfl).v3, ?_⟩
  intro J V s N hJ hV1 hV2 hN H hHm hH
  have hv3 := (hv₀ v₀ le_rfl).v3
  have hJ0 : 0 < J := by linarith
  have hJη : U.v U.η₁ ≤ J / 4 := by linarith [(hv₀ v₀ le_rfl).v1]
  obtain ⟨D, hD⟩ : ∃ D, D = ck U A (d * C + 1) p J V := ⟨_, rfl⟩
  have ht0 : 0 < D.t₀ := hD ▸ t0_pos hA1
  rw [← hD] at hN hHm hH ⊢
  have el : D.lam = lm U := by rw [hD]; rfl
  have el' : D.lam' = lm' U := by rw [hD]; rfl
  have eL : D.Lam = Lm U := by rw [hD]; rfl
  have e1 : D.E₁ = 1 := by rw [hD]; rfl
  have e2 : D.E₂ = d * C + 1 := by rw [hD]; rfl
  have ep : D.p = p := by rw [hD]; rfl
  refine ⟨fun v => if J / 4 ≤ v - s then D.an (K * C₃) C₄ (v - s) else at' (K * C₃) C₄ (v - s), ?_⟩
  intro lam ω b z l P hb hP
  refine prop_ctr hb fun v x hvx => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP v x hvx
  obtain ⟨w, hw⟩ : ∃ w, w = v - s := ⟨_, rfl⟩
  have ea : (D.sc fun v => if J / 4 ≤ v - s then D.an (K * C₃) C₄ (v - s) else at' (K * C₃) C₄ (v - s)).a v =
      if J / 4 ≤ w then D.an (K * C₃) C₄ w else at' (K * C₃) C₄ w := by rw [hw]; rfl
  rw [ea]
  rw [← hw] at h1 h2 h3 h4 h5 ⊢
  have L := hv₀ w h1
  have hw3 := L.v3
  have hw0 : 0 < w := by linarith
  have hlw := L.log1
  have hlam := lm_pos U w
  have hc : 0 ≤ D.c w := inv_nonneg.2 (pow_nonneg hw0.le _)
  have hLw : 0 ≤ Real.log w / w := by positivity
  have hsm := L.small
  have hsq := L.sq
  have hKC : 0 ≤ K * C₃ := by positivity
  have hKC4 : 0 ≤ K * C₃ * C₄ := by positivity
  have hm1 : 0 ≤ 2 * ((B + 1) * (K * C₃) ^ 2 * C₄ ^ 2) := by positivity
  have hdC4 : 0 ≤ d * C * C₄ := by positivity
  have hv : w⁻¹ ≤ Real.log w / w := by rw [← one_div]; exact div_le_div_of_nonneg_right hlw hw0.le
  have hK' : Ks d D.E₁ D.E₂ C (C1 U) p K := by rw [e1, e2]; exact hK
  have hω' : ω ≤ K * C₃ * (C₄ * (Real.log w / w)) := by
    refine h5.trans ?_
    rw [div_eq_mul_inv]
    calc Cω * w⁻¹ ≤ K * w⁻¹ := mul_le_mul_of_nonneg_right hKω (inv_pos.2 hw0).le
      _ ≤ K * (Real.log w / w) := mul_le_mul_of_nonneg_left hv (by linarith)
      _ ≤ K * (C₃ * C₄ * (Real.log w / w)) := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hLw (one_le_mul_of_one_le_of_one_le c3 c4)) (by linarith)
      _ = _ := by ring
  have hsm' : K * C₃ * (C₄ * (Real.log w / w)) ≤ rw' d q / 2 := by
    refine le_trans ?_ hsm
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hLw
  have hl2 : |l v * lam ^ 2 - D.lam w| ≤ C1 U / w * D.lam w := by rw [h4, el]; exact qt_lm U L.v1
  have hl' : |D.lam' w| ≤ C1 U / w * D.lam w := by rw [el', el]; exact lm'_le U L.v1
  have hlam3 : lam ^ 2 ≤ C₃ * D.lam w := by rw [hC₃, el]; exact h3
  have hdL : HasDerivAt D.Lam (D.lam w) w := by rw [eL, el]; exact Lm_deriv U w
  have hdl : HasDerivAt D.lam (D.lam' w) w := by rw [el', el]; exact lm_deriv U w
  by_cases hcase : J / 4 ≤ w
  · -- near the center
    rw [if_pos hcase]
    have hW : D.lam w / D.t₀ ≤ C2 U / A := by rw [hD]; exact w_near hA1 hJη hcase h2
    have hW1 : K * C₃ * (C2 U / A) ≤ rw' d q / 2 := by
      have : a₂ * rw' d q = 2 * (K * C₃ * C2 U) := by rw [ha₂]; field_simp
      rw [← mul_div_assoc, div_le_iff₀ hA0]
      have h7 := mul_le_mul_of_nonneg_right (show a₂ ≤ A by linarith) hδ.le
      linarith
    have hKW : 64 * ((B + 1) * (K * C₃) ^ 2) * (C2 U / A) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hA0, ← ha₁]; linarith
    have hbig : 2 * ((B + 1) * (K * C₃) ^ 2 * C₄ ^ 2) * (Real.log w / w) ^ 2 ≤ (w * √w)⁻¹ :=
      (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (sq_nonneg _)).trans hsq
    have hL := lvl_near (D := D) ht0 (by linarith) hlw (by rw [el]; exact hlam.le) hK1 hB0 hdC c3 c4 e1 e2 hW hKW hlam3 hl' hl2 hbig
    obtain ⟨r1, r2, -, -⟩ := lr_bd D w
    have hx0 : 0 ≤ D.lam w / D.t₀ * D.lr w := mul_nonneg (div_nonneg (by rw [el]; exact hlam.le) ht0.le) r1
    have hx1 : D.lam w / D.t₀ * D.lr w ≤ C2 U / A :=
      (mul_le_of_le_one_right (div_nonneg (by rw [el]; exact hlam.le) ht0.le) r2).trans hW
    have ha : D.an (K * C₃) C₄ w ≤ rw' d q := by
      have := mul_le_mul_of_nonneg_left hx1 hKC
      rw [Ck.an, mul_add]; linarith
    rw [hB] at hL
    refine num_of ht0 ep hK' hHm hH hdL hdl hL ?_ (le_δq d hq hL.a0 ha) fun i hi hi1 => ?_
    · refine hω'.trans ?_
      rw [Ck.an, mul_add]; linarith [mul_nonneg hKC hx0]
    · have hθ : 0 ≤ D.θ w := mul_nonneg ht0.le (D.u_nonneg w)
      have k1 := hCa D.t₀ (D.θ w) N ht0 hθ (lam • x - z) (h6.trans hN) i hi
      have e3 : D.θ w / D.t₀ = D.u w := mul_div_cancel_left₀ _ ht0.ne'
      have e4 : (1 + Real.log (1 + D.θ w / D.t₀)) / (D.θ w + D.t₀) = D.lr w / D.t₀ := by
        have := D.u_nonneg w
        rw [e3, Ck.lr, Ck.θ, div_div]; congr 1; ring
      rw [e4] at k1
      have k2 : 0 ≤ (D.lr w / D.t₀) ^ ((i : ℝ) / 2) := Real.rpow_nonneg (div_nonneg r1 ht0.le) _
      have k3 := Mix.mix_nonneg ht0 (show 0 < D.θ w + D.t₀ by linarith) N (lam • x - z)
      refine k1.trans ?_
      gcongr
      linarith
  · -- far under the center
    rw [if_neg hcase]
    push Not at hcase
    obtain ⟨t1, t2⟩ := θ_far (E := d * C + 1) (p := p) (V := V) hA1 hJη L.v1 hcase.le hV1
    rw [← hD] at t1 t2
    have hg3 : 0 < gm U 2 ^ 3 := by positivity
    have hθ0 : 0 < D.θ w := (mul_pos_iff_of_pos_left hg3).1 ((mul_pos hw0 hlam).trans_le t1)
    have he : D.e w ≤ w⁻¹ := by
      have hJ' := (hv₀ J (by linarith)).time
      have h7 : Real.log w ≤ D.τ w := by
        refine le_trans ?_ t2
        rw [le_div_iff₀ (by positivity)]
        have h8 := Real.log_le_log hw0 (show w ≤ J by linarith)
        have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4 * A * C2 U by positivity)
        linarith
      rw [Ck.e, ← Real.exp_log (inv_pos.2 hw0), Real.log_inv]
      exact Real.exp_le_exp.2 (by linarith [D.τ_le w])
    have hbig : (B + 1) * (at' (K * C₃) C₄ w) ^ 2 + d * C * (w⁻¹ * (C₄ * (Real.log w / w))) ≤ (w * √w)⁻¹ := by
      refine le_trans ?_ hsq
      have h7 : w⁻¹ * (Real.log w / w) ≤ (Real.log w / w) ^ 2 := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right hv hLw
      have h8 := mul_le_mul_of_nonneg_left h7 hdC4
      have h9 : 0 ≤ (B + 1) * (K * C₃) ^ 2 * C₄ ^ 2 * (Real.log w / w) ^ 2 := by positivity
      have h10 := mul_nonneg hKC4 (sq_nonneg (Real.log w / w))
      rw [at', hM]
      linarith
    have hL := lvl_tail (D := D) (B := B) ht0 (by linarith) hlw (by rw [el]; exact hlam) hK1 hdC c3 c4 e1 e2
      (by rw [el, hC₄]; exact t1) he hlam3 hl' hl2 hbig
    have ha : at' (K * C₃) C₄ w ≤ rw' d q := by rw [at']; linarith
    rw [hB] at hL
    refine num_of ht0 ep hK' hHm hH hdL hdl hL hω' (le_δq d hq hL.a0 ha) fun i hi hi1 => ?_
    have k1 := hCb w D.t₀ (D.θ w) N (by linarith) ht0 hθ0 (lam • x - z) i hi hi1
    have k2 : 0 ≤ (Real.log w / D.θ w) ^ ((i : ℝ) / 2) := by positivity
    have k3 := Mix.mix_nonneg ht0 (show 0 < D.θ w + D.t₀ by linarith) N (lam • x - z)
    have k4 := L.floor _ t1
    have k5 : D.c w = (w ^ p)⁻¹ := by rw [Ck.c, ep]
    refine k1.trans ?_
    rw [k5, add_comm ((w ^ p)⁻¹)]
    gcongr

end Sink

end UniverseBirth
