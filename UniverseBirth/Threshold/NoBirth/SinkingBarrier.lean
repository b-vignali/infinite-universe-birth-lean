/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.BarrierStep
public import UniverseBirth.Threshold.NoBirth.BarrierTermAllScales
public import UniverseBirth.Threshold.NoBirth.LowSetTools

/-!
# The sinking barrier

The barrier is `v^{-p₀}` plus one term for each center. It is at most a power of `v`, and at each scale it is a
supersolution of the family `Fam`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Sink

open Stat (G₁ G₁_pos one_le_G₁ Win Lgr shf scl hreg rho qq)

variable {d : ℕ} (U : Reg d)

/-- A center: its level, its weight and its position. -/
structure Cen (d : ℕ) where
  (V b : ℝ)
  z : EuclideanSpace ℝ (Fin d)

/-- One term of the barrier, in the original coordinates. -/
noncomputable def fj (A E : ℝ) (p : ℕ) (J : ℝ) (N : ℕ) (c : Cen d) (v : ℝ) (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c.b * Real.exp ((ck U A E p J c.V).ε v) * ((ck U A E p J c.V).c v +
    mix (A * U.len J ^ 2) N ((ck U A E p J c.V).θ v) (X - c.z))

/-- The barrier. -/
noncomputable def Bf (p₀ : ℕ) (A E J : ℝ) (N : ℕ) (L : List (Cen d)) (v : ℝ) (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (v ^ p₀)⁻¹ + (L.map fun c => fj U A E (p₀ + 1) J N c v X).sum

/-- The constant part, as a jet. -/
noncomputable def kap (d p₀ : ℕ) (s : ℝ) : Jet d where
  f v _ := ((v - s) ^ p₀)⁻¹
  fv v _ := -(p₀ / (v - s) * ((v - s) ^ p₀)⁻¹)
  fvv v _ := p₀ * (p₀ + 1) / (v - s) ^ 2 * ((v - s) ^ p₀)⁻¹
  G _ _ := 0
  Gv _ _ := 0
  L _ _ := 0
  S v _ := ((p₀ + 1) / (v - s)) ^ 2 * ((v - s) ^ p₀)⁻¹

lemma prop_kap {p₀ : ℕ} {s q ω : ℝ} {l : ℝ → ℝ} {P : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hq : 1 ≤ q)
    (h : ∀ v x, (v, x) ∈ P → 0 < v - s ∧ 100 * q ^ 2 * (1 + d) * (p₀ + 1) ^ 2 ≤ p₀ * (v - s) ∧ ω ≤ (p₀ + 1) / (v - s) ∧
      (p₀ + 1) / (v - s) ≤ rw' d q) : Prop' (kap d p₀ s) (fun v => (p₀ + 1) / (v - s)) P q l ω (δq q) := by
  have d1 : ∀ {g : ℝ → ℝ} {g' v : ℝ}, HasDerivAt g g' (v - s) → HasDerivAt (fun v => g (v - s)) g' v :=
    fun {g g' v} hg => by
      have := hg.comp v ((hasDerivAt_id v).sub_const s)
      rwa [mul_one] at this
  let D : Ck := ⟨0, 0, 0, 0, 0, 0, 0, p₀⟩
  have hp : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg _
  refine ⟨fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => rfl,
    fun v x hv => ?_, fun v x hv => (h v x hv).2.2.1, fun v x hv => ?_, fun v x hv => ?_,
    fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_⟩
  · exact Stat.dv_of_v x (d1 (Ck.dc (D := D) (h v x hv).1))
  · exact Stat.dv_of_v x (d1 (Ck.dc₁ (D := D) (h v x hv).1))
  · have e : dV (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by ext <;> simp [dV]
    change HasFDerivAt (fun _ => (0 : EuclideanSpace ℝ (Fin d))) (dV 0 0) _
    rw [e]; exact hasFDerivAt_const _ _
  · exact inv_nonneg.2 (pow_nonneg (h v x hv).1.le _)
  · exact div_nonneg (by linarith) (h v x hv).1.le
  · exact le_δq d hq (div_nonneg (by linarith) (h v x hv).1.le) (h v x hv).2.2.2
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h v x hv
    obtain ⟨w, hw⟩ : ∃ w, w = v - s := ⟨_, rfl⟩
    simp only [kap]
    rw [← hw] at h1 h2 ⊢
    have hf : 0 < (w ^ p₀)⁻¹ := by positivity
    generalize (w ^ p₀)⁻¹ = f at hf ⊢
  · have e : tr (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := by simp [tr]
    rw [e, mul_zero, add_zero, neg_le_neg_iff]
    have h5 : 100 * q ^ 2 * (1 + d) * ((p₀ + 1) / w) ^ 2 ≤ p₀ / w := by
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) h1]
      have := mul_le_mul_of_nonneg_right h2 h1.le
      linarith
    have := mul_le_mul_of_nonneg_right h5 hf.le
    linarith
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) h1.le) hf.le
  · rw [norm_zero, zero_pow two_ne_zero]; positivity
  · rw [abs_of_nonneg (by positivity), div_pow]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg w)) hf.le
  · rw [norm_zero]; positivity
  · rw [norm_zero, zero_pow two_ne_zero]; positivity

/-- The bound of the constant part `ω`. -/
noncomputable def Cω : ℝ := 4 * Lgr U * G₁ U ^ 2

/-- The conclusion of `exists_term`, for given constants. -/
def Tm (p : ℕ) (A E v₀ : ℝ) : Prop :=
    ∀ (J V s : ℝ) (N : ℕ), 4 * v₀ ≤ J → J / 2 ≤ V → V ≤ 4 * J → J ^ 10 ≤ 4 ^ N * (ck U A E p J V).t₀ →
    ∀ H : Heat d, H.m = mix (ck U A E p J V).t₀ N →
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), -(ck U A E p J V).t₀ < t → H.At t x ∧
      ‖H.G t x‖ ≤ ‖iteratedFDeriv ℝ 1 (mix (ck U A E p J V).t₀ N t) x‖ ∧
      ‖H.L t x‖ ≤ ‖iteratedFDeriv ℝ 2 (mix (ck U A E p J V).t₀ N t) x‖ ∧
      ‖H.Gh t x‖ ≤ d * ‖iteratedFDeriv ℝ 3 (mix (ck U A E p J V).t₀ N t) x‖ ∧
      |H.hh t x| ≤ (d : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 4 (mix (ck U A E p J V).t₀ N t) x‖) →
    ∃ af : ℝ → ℝ, ∀ (lam ω b : ℝ) (z : EuclideanSpace ℝ (Fin d)) (l : ℝ → ℝ) (P : Set (ℝ × EuclideanSpace ℝ (Fin d))),
      0 ≤ b → (∀ v x, (v, x) ∈ P → v₀ ≤ v - s ∧ v - s ≤ 4 * J ∧ lam ^ 2 ≤ gm U 2 ^ 2 * lm U (v - s) ∧
        l v * lam ^ 2 = qt U (v - s) ∧ ω ≤ Cω U / (v - s) ∧ ‖lam • x - z‖ ^ 2 ≤ J ^ 10) →
      Prop' (ctr H ((ck U A E p J V).sc af) b lam s z) af P (qU U) l ω (δq (qU U))

/-- The conditions on the centers. -/
structure Cens (A M J : ℝ) (N : ℕ) (L : List (Cen d)) : Prop where
  b0 : ∀ c ∈ L, 0 ≤ c.b
  V1 : ∀ c ∈ L, J / 2 ≤ c.V
  V2 : ∀ c ∈ L, c.V ≤ 4 * J
  z : ∀ c ∈ L, ‖c.z‖ ≤ 2 * J ^ 4
  sum : (L.map fun c => c.b).sum ≤ M
  hN : J ^ 10 ≤ 4 ^ N * (A * U.len J ^ 2)

variable {U}

/-! ### Bounds of one term -/

lemma mix_le' {t₀ t : ℝ} (h₀ : 0 < t₀) (ht : 0 < t + t₀) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mix t₀ N t x ≤ 2 * (t + t₀) ^ (-(d : ℝ) / 2) := by
  have hp : 0 < (t + t₀) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have h1 : ∀ m ∈ Finset.range N, (1 / 4 : ℝ) ^ m * gauss (t + 4 ^ m * t₀) x ≤
      (1 / 4) ^ m * (t + t₀) ^ (-(d : ℝ) / 2) := fun m _ => by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : t + t₀ ≤ t + 4 ^ m * t₀ := by
      have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      nlinarith
    have h2 : (t + 4 ^ m * t₀) ^ (-(d : ℝ) / 2) ≤ (t + t₀) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos ht h4 (by have : (0 : ℝ) ≤ d := by positivity
                                            linarith)
    have h3 : Real.exp (-(‖x‖ ^ 2 / (4 * (t + 4 ^ m * t₀)))) ≤ 1 := by
      have : 0 < t + 4 ^ m * t₀ := by linarith
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    calc gauss (t + 4 ^ m * t₀) x ≤ (t + t₀) ^ (-(d : ℝ) / 2) * 1 := mul_le_mul h2 h3 (Real.exp_pos _).le hp.le
      _ = _ := mul_one _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  have := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)).sum_le_tsum
    (Finset.range N) fun _ _ => by positivity
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
  linarith

lemma ε_le {A E J V v : ℝ} {p : ℕ} (hE : 0 ≤ E) (hv : 1 ≤ v) : (ck U A E p J V).ε v ≤ 2 := by
  have h1 := (ck U A E p J V).τ_le v
  have h2 := (ck U A E p J V).u_nonneg v
  have h3 : (√v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hv)
  have h4 : 0 ≤ E * ((ck U A E p J V).u v - (ck U A E p J V).τ v) := mul_nonneg hE (by linarith)
  have h5 : 0 ≤ (√(1 + (ck U A E p J V).u v))⁻¹ := by positivity
  change -(1 * _) - E * _ + 2 * _ ≤ _
  linarith

lemma ε_ge {A E J V v : ℝ} {p : ℕ} (hE : 0 ≤ E) (hτ : 0 ≤ (ck U A E p J V).τ v) :
    -(1 + E) ≤ (ck U A E p J V).ε v := by
  have h1 := (ck U A E p J V).u_le hτ
  have h2 := (ck U A E p J V).u_nonneg v
  have h3 : (√(1 + (ck U A E p J V).u v))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  have h4 : E * ((ck U A E p J V).u v - (ck U A E p J V).τ v) ≤ E * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) hE
  have h5 : 0 ≤ (√v)⁻¹ := by positivity
  change _ ≤ -(1 * _) - E * _ + 2 * _
  linarith

/-- The clock of a term is at least an inverse power of the level. -/
lemma exists_kt (U : Reg d) : ∃ k : ℕ, ∃ v₁ : ℝ, ∀ (A E J V v : ℝ) (p : ℕ), 1 ≤ A → v₁ ≤ v → 4 * v₁ ≤ J → J / 2 ≤ V →
    (v ^ k)⁻¹ ≤ (ck U A E p J V).θ v + A * U.len J ^ 2 := by
  obtain ⟨p', hp', hlen⟩ := Stat.len_ge U
  obtain ⟨v₂, hv₂⟩ := eventually_atTop.1 hlen
  have hg : 1 ≤ gm U 2 := one_le_gm U one_le_two
  refine ⟨4 * p', max (max v₂ (U.v U.η₁)) (max 4 (gm U 2 ^ 4)), fun A E J V v p hA hv hJ hV => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (v₂ ≤ v ∧ U.v U.η₁ ≤ v) ∧ 4 ≤ v ∧ gm U 2 ^ 4 ≤ v := by simpa only [max_le_iff] using hv
  have hv0 : 0 < v := by linarith
  have g1 : 0 ≤ v₂ ⊔ U.v U.η₁ ⊔ (4 ⊔ gm U 2 ^ 4) := le_trans (by norm_num) ((le_max_left (4 : ℝ) _).trans (le_max_right _ _))
  have ht := t0_pos (U := U) (E := E) (p := p) (J := J) (V := V) hA
  have ht' : 0 < A * U.len J ^ 2 := ht
  have hθ : 0 ≤ (ck U A E p J V).θ v := mul_nonneg ht.le (Ck.u_nonneg _ _)
  have hηJ : U.v U.η₁ ≤ J / 4 := by
    have := (le_max_right v₂ (U.v U.η₁)).trans (le_max_left _ (max 4 (gm U 2 ^ 4))); linarith
  have hv1 : 1 ≤ v := by linarith
  rcases le_total v (J / 4) with h | h
  · have h5 := (θ_far (E := E) (p := p) hA hηJ h2 h hV).1
    have h6 := (lm_mem U h2).2
    rw [qt_eq U h2] at h6
    have h7 : (v ^ (2 * p'))⁻¹ ≤ U.len v ^ 2 := by
      rw [mul_comm, pow_mul, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (hv₂ v h1) 2
    have h8 : (v ^ (2 * p'))⁻¹ ≤ (ck U A E p J V).θ v := by
      refine le_of_mul_le_mul_left ?_ hv0
      calc v * (v ^ (2 * p'))⁻¹ ≤ v * (gm U 2 * lm U v) := mul_le_mul_of_nonneg_left (h7.trans h6) hv0.le
        _ = gm U 2 * (v * lm U v) := by ring
        _ ≤ gm U 2 * (gm U 2 ^ 3 * (ck U A E p J V).θ v) := mul_le_mul_of_nonneg_left h5 (by linarith)
        _ = gm U 2 ^ 4 * (ck U A E p J V).θ v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hθ
    have h9 : (v ^ (4 * p'))⁻¹ ≤ (v ^ (2 * p'))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hv1 (by omega))
    linarith
  · have hJ0 : 0 < J := by
      have : (4 : ℝ) ≤ v₂ ⊔ U.v U.η₁ ⊔ (4 ⊔ gm U 2 ^ 4) := (le_max_left (4 : ℝ) _).trans (le_max_right _ _)
      linarith
    have hJ2 : v₂ ≤ J := by
      have := (le_max_left v₂ (U.v U.η₁)).trans (le_max_left _ (max 4 (gm U 2 ^ 4))); linarith
    have h7 : (J ^ (2 * p'))⁻¹ ≤ U.len J ^ 2 := by
      rw [mul_comm, pow_mul, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (hv₂ J hJ2) 2
    have h8 : U.len J ^ 2 ≤ A * U.len J ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hA
    have h9 : J ^ (2 * p') ≤ v ^ (4 * p') := by
      rw [show 4 * p' = 2 * (2 * p') by ring, pow_mul v 2]
      exact pow_le_pow_left₀ hJ0.le (by nlinarith) _
    have h10 := inv_anti₀ (by positivity) h9
    linarith

/-- The upper bound of one term, by the clock. -/
lemma fj_le {A E J v : ℝ} {p N : ℕ} {c : Cen d} (hA : 1 ≤ A) (hE : 0 ≤ E) (hv : 1 ≤ v) (hb : 0 ≤ c.b)
    (X : EuclideanSpace ℝ (Fin d)) : 0 ≤ fj U A E p J N c v X ∧
    fj U A E p J N c v X ≤ c.b * (Real.exp 2 * ((v ^ p)⁻¹ +
      2 * ((ck U A E p J c.V).θ v + A * U.len J ^ 2) ^ (-(d : ℝ) / 2))) := by
  have ht : 0 < A * U.len J ^ 2 := t0_pos (U := U) (E := E) (p := p) (J := J) (V := c.V) hA
  have hθ : 0 ≤ (ck U A E p J c.V).θ v := mul_nonneg ht.le (Ck.u_nonneg _ _)
  have h1 := mix_le' (d := d) ht (show 0 < (ck U A E p J c.V).θ v + A * U.len J ^ 2 by linarith) N (X - c.z)
  have h2 := Mix.mix_nonneg (d := d) ht (show 0 < (ck U A E p J c.V).θ v + A * U.len J ^ 2 by linarith) N (X - c.z)
  have h3 : 0 ≤ (ck U A E p J c.V).c v := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have h4 := Real.exp_le_exp.2 (ε_le (U := U) (A := A) (J := J) (V := c.V) (p := p) hE hv)
  constructor
  · unfold fj; positivity
  · rw [fj, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul h4 (add_le_add le_rfl h1) (by linarith) (Real.exp_pos _).le) hb

/-- Sum of the terms. -/
lemma sum_fj_le {A E M J v B : ℝ} {p N : ℕ} {L : List (Cen d)} (hA : 1 ≤ A) (hE : 0 ≤ E) (hv : 1 ≤ v)
    (hb : ∀ c ∈ L, 0 ≤ c.b) (hM : (L.map fun c => c.b).sum ≤ M) (hB0 : 0 ≤ B)
    (hB : ∀ c ∈ L, ((ck U A E p J c.V).θ v + A * U.len J ^ 2) ^ (-(d : ℝ) / 2) ≤ B) (X : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (L.map fun c => fj U A E p J N c v X).sum ∧
    (L.map fun c => fj U A E p J N c v X).sum ≤ M * (Real.exp 2 * ((v ^ p)⁻¹ + 2 * B)) := by
  have hv0 : 0 < v := by linarith
  constructor
  · refine List.sum_nonneg fun a ha => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact (fj_le hA hE hv (hb c hc) X).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity))
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun c hc => ?_
    refine (fj_le hA hE hv (hb c hc) X).2.trans (mul_le_mul_of_nonneg_left ?_ (hb c hc))
    have := hB c hc
    gcongr

/-- **The barrier is between `v^{-p₀}` and a power of `v`.** -/
lemma bar_bd (U : Reg d) (p₀ : ℕ) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E) : ∃ k : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ v₁ : ℝ,
    ∀ (J : ℝ) (N : ℕ) (L : List (Cen d)), 4 * v₁ ≤ J → Cens U A M J N L → ∀ v x, v₁ ≤ v →
      (v ^ p₀)⁻¹ ≤ Bf U p₀ A E J N L v x ∧ Bf U p₀ A E J N L v x ≤ v ^ k := by
  obtain ⟨k, v₁, hk⟩ := exists_kt U
  refine ⟨k * d + 1, fun M hM => ⟨max v₁ (1 + M * (Real.exp 2 * 3)), fun J N L hJ hL v x hv => ?_⟩⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 hv
  have hJ' : 4 * v₁ ≤ J := by linarith [le_max_left v₁ (1 + M * (Real.exp 2 * 3))]
  have hM' : 0 ≤ M * (Real.exp 2 * 3) := by positivity
  have hv1 : 1 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  have hB : ∀ c ∈ L, ((ck U A E (p₀ + 1) J c.V).θ v + A * U.len J ^ 2) ^ (-(d : ℝ) / 2) ≤ v ^ (k * d) := fun c hc => by
    have h3 := hk A E J c.V v (p₀ + 1) hA h1 hJ' (hL.V1 c hc)
    have h4 : (0 : ℝ) < (v ^ k)⁻¹ := by positivity
    refine (Real.rpow_le_rpow_of_nonpos h4 h3 (by have := Nat.cast_nonneg (α := ℝ) d; linarith)).trans ?_
    rw [neg_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, pow_mul,
      ← Real.rpow_natCast (v ^ k) d]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hv1) (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  obtain ⟨h3, h4⟩ := sum_fj_le hA hE hv1 hL.b0 hL.sum (by positivity) hB x (N := N)
  refine ⟨le_add_of_nonneg_right h3, ?_⟩
  have i1 : (v ^ p₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hv1)
  have i2 : (v ^ (p₀ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hv1)
  have i3 : 1 ≤ v ^ (k * d) := one_le_pow₀ hv1
  have i4 : M * (Real.exp 2 * ((v ^ (p₀ + 1))⁻¹ + 2 * v ^ (k * d))) ≤ M * (Real.exp 2 * 3) * v ^ (k * d) := by
    calc _ ≤ M * (Real.exp 2 * (v ^ (k * d) + 2 * v ^ (k * d))) := by gcongr; linarith
      _ = _ := by ring
  rw [Bf, pow_succ]
  have i5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ v ^ (k * d) by positivity)
  linarith

end Sink

end UniverseBirth
