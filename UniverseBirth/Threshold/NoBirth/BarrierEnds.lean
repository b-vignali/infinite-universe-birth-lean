/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.BarrierSupersolution

/-!
# The start and the end of the sinking barrier
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Sink

variable {d : ℕ} {U : Reg d}

/-! ### The end -/

lemma clock_le_Lm {a : ℝ} (ha : U.v U.η₁ ≤ a) (n : ℕ) :
    U.clock a (a + n) ≤ gm U 2 ^ 3 * (Lm U (a + n) - Lm U a) := by
  have hg := one_le_gm U one_le_two
  have h1 := U.one_le_v
  induction n with
  | zero => simp [Reg.clock]
  | succ n ih =>
    obtain ⟨b, hb⟩ : ∃ b, b = a + n := ⟨_, rfl⟩
    have hab : U.v U.η₁ ≤ b := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                                  linarith
    have e : a + ((n + 1 : ℕ) : ℝ) = b + 1 := by rw [hb]; push_cast; ring
    rw [e, ← U.clock_add a b (b + 1)]
    rw [← hb] at ih
    have hq := qt_pos U b
    have h2 : U.clock b (b + 1) ≤ gm U 2 * qt U b := by
      have h3 := LowB.clock_le U (show b ≤ b + 1 by linarith) (b := √(gm U 2 * qt U b))
        (Real.sqrt_pos.2 (by positivity)) fun r hr => by
          refine Real.le_sqrt_of_sq_le ?_
          rw [← qt_eq U (hab.trans hr.1)]
          exact qt_le U (hab.trans hr.1) hab (by linarith [hr.2]) (by linarith [hr.1])
      rw [Real.sq_sqrt (by positivity)] at h3
      linarith
    have h4 : qt U b ≤ gm U 2 ^ 2 * (Lm U (b + 1) - Lm U b) := by
      have h5 := Lm_sub_ge U (show b ≤ b + 1 by linarith) (m := qt U b / gm U 2 ^ 2) fun r hr => by
        rw [div_le_iff₀ (by positivity)]
        have h6 := qt_le U hab (hab.trans hr.1) (m := 2) (by linarith [hr.1]) (by linarith [hr.2])
        have h7 := mul_le_mul_of_nonneg_left (lm_mem U (hab.trans hr.1)).2 (show 0 ≤ gm U 2 by linarith)
        linarith
      rw [show b + 1 - b = 1 by ring, mul_one, div_le_iff₀ (by positivity)] at h5
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ gm U 2 by linarith)
    linarith

/-- If the birth blur is infinite, the clock of the terms is unbounded. -/
lemma tendsto_Lm (h : U.tail U.η₁ = ∞) : Tendsto (Lm U) atTop atTop := by
  have hg := one_le_gm U one_le_two
  obtain ⟨a, ha⟩ : ∃ a, a = U.v U.η₁ := ⟨_, rfl⟩
  refine tendsto_atTop_atTop_of_monotone (Lm_mono U) fun b => ?_
  have h1 := (LowB.tendsto_clock U h a).comp (tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨n, hn⟩ := (h1.eventually_ge_atTop (gm U 2 ^ 3 * (b - Lm U a))).exists
  refine ⟨a + n, ?_⟩
  have h2 := hn.trans (clock_le_Lm ha.ge n)
  have := le_of_mul_le_mul_left h2 (by positivity)
  linarith

/-- **The barrier is low at the end.** -/
lemma bar_end (hU : U.tail U.η₁ = ∞) (hd : 1 ≤ d) (p₀ : ℕ) {A E M : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E) (hM : 0 ≤ M) (v : ℝ) :
    ∀ᶠ J : ℝ in atTop, ∀ (N : ℕ) (L : List (Cen d)), Cens U A M J N L → ∀ w x, 1 + M * Real.exp 2 ≤ w → w ≤ v →
      Bf U p₀ A E J N L w x ≤ 3 * (w ^ p₀)⁻¹ := by
  rcases lt_or_ge v 1 with hv | hv
  · filter_upwards with J N L _ w x h1 h2
    have : 0 ≤ M * Real.exp 2 := by positivity
    linarith
  have hv0 : 0 < v := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨B, hB⟩ : ∃ B, B = (v ^ p₀)⁻¹ / (2 * (M * Real.exp 2) + 1) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have h1 := (((tendsto_rpow_neg_atTop (half_pos hd0))).eventually_le_const hB0).and (eventually_gt_atTop 0)
  obtain ⟨X, hX, hX0⟩ := h1.exists
  have h2 := (tendsto_Lm hU).comp (tendsto_id.atTop_div_const (two_pos (α := ℝ)))
  filter_upwards [h2.eventually_ge_atTop (X + Lm U v)] with J hJ N L hL w x hw1 hw2
  have hM' : 0 ≤ M * Real.exp 2 := by positivity
  have hw : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hBL : ∀ c ∈ L, ((ck U A E (p₀ + 1) J c.V).θ w + A * U.len J ^ 2) ^ (-(d : ℝ) / 2) ≤ B := fun c hc => by
    have ht := t0_pos (U := U) (E := E) (p := p₀ + 1) (J := J) (V := c.V) hA
    have ht' : 0 < A * U.len J ^ 2 := ht
    have h3 := mul_le_mul_of_nonneg_left ((ck U A E (p₀ + 1) J c.V).τ_le w) ht.le
    have h4 : (ck U A E (p₀ + 1) J c.V).t₀ * (ck U A E (p₀ + 1) J c.V).τ w = Lm U c.V - Lm U w := by
      rw [Ck.τ, mul_div_cancel₀ _ ht.ne']; rfl
    have h5 := Lm_mono U hw2
    have h6 := Lm_mono U (hL.V1 c hc)
    simp only [Function.comp, id] at hJ
    have h7 : X ≤ (ck U A E (p₀ + 1) J c.V).θ w := by
      rw [h4] at h3; exact le_trans (by linarith) h3
    refine (Real.rpow_le_rpow_of_nonpos hX0 (show X ≤ _ by linarith) (by linarith)).trans ?_
    rw [neg_div]; exact hX
  have h3 := (sum_fj_le hA hE hw hL.b0 hL.sum hB0.le hBL x (N := N)).2
  have h4 : M * Real.exp 2 * (w ^ (p₀ + 1))⁻¹ ≤ (w ^ p₀)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (M * Real.exp 2), mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one hw0]; linarith
  have h5 : M * Real.exp 2 * (2 * B) ≤ (w ^ p₀)⁻¹ := by
    have h6 : (v ^ p₀)⁻¹ ≤ (w ^ p₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hw0.le hw2 _)
    refine le_trans ?_ h6
    rw [hB]
    have h7 : 0 ≤ (v ^ p₀)⁻¹ := by positivity
    rw [show M * Real.exp 2 * (2 * ((v ^ p₀)⁻¹ / (2 * (M * Real.exp 2) + 1))) =
      (v ^ p₀)⁻¹ * (2 * (M * Real.exp 2) / (2 * (M * Real.exp 2) + 1)) by ring]
    refine mul_le_of_le_one_right h7 ((div_le_one (by positivity)).2 (by linarith))
  rw [Bf]
  linarith

/-! ### The start -/

lemma rpow_exp_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) ^ ((d : ℝ) / 2) ≤ (d : ℝ) ^ ((d : ℝ) / 2) * Real.exp s := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 + s ≤ d * Real.exp (s / d) := by
    have h2 := Real.add_one_le_exp (s / d)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ d by linarith)
    rw [mul_add, mul_div_cancel₀ _ (by linarith : (d : ℝ) ≠ 0)] at h3
    linarith
  refine (Real.rpow_le_rpow (by linarith) h1 (by positivity)).trans ?_
  rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [show s / d * (d / 2) = s / 2 by field_simp]; linarith

variable (U) in
/-- The bound of the sum of the weights. -/
noncomputable def Mst (A E Cd : ℝ) : ℝ :=
  Real.exp (1 + E + d / 4) * (A * ((2 + C2 U) * d)) ^ ((d : ℝ) / 2) * Cd

/-- **The first barrier.** -/
lemma start' {S : Set (Mink d)} {A E J Cd v₀ : ℝ} {p₀ N : ℕ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hE : 0 ≤ E) (hη : U.v U.η₁ ≤ J / 4)
    (hv₀ : 1 ≤ v₀) (hexp : J ^ p₀ ≤ Real.exp (J / 2)) (hV : ∀ V, Real.exp V * U.len J ^ d ≤ Cd * Real.exp J → V ≤ 4 * J)
    (hN0 : 0 < N) (hN : J ^ 10 ≤ 4 ^ N * (A * U.len J ^ 2)) {D : Finset S}
    (hdep : ∀ F ⊆ D, (∀ x ∈ F, ‖(x : Mink d).x‖ ≤ J ^ 4 ∧ J / 2 ≤ U.v (x : Mink d).t) →
      (∀ x ∈ F, ∀ y ∈ F,
        (∀ i, ⌊(x : Mink d).x i / U.len J⌋ = ⌊(y : Mink d).x i / U.len J⌋) → x = y) →
      ∑ x ∈ F, Real.exp (U.v (x : Mink d).t) * U.len J ^ d ≤ Cd * Real.exp J) :
    ∃ L : List (Cen d), Cens U A (Mst U A E Cd) J N L ∧ ∀ z ∈ D, ‖(z : Mink d).x‖ ≤ J ^ 4 →
      Und U v₀ (Bf U p₀ A E J N L) J (z : Mink d) := by
  classical
  have hη1 := U.one_le_v
  have hJ0 : 0 < J := by linarith
  have hL := U.len_pos J
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC2 := one_le_C2 U
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = U.len J := ⟨_, rfl⟩
  have hA0 : 0 < A := by linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = A * U.len J ^ 2 := ⟨_, rfl⟩
  have ht0 : 0 < t₀ := by rw [ht₀]; positivity
  have ht1 : U.len J ^ 2 ≤ t₀ := by rw [ht₀]; exact le_mul_of_one_le_left (sq_nonneg _) hA
  obtain ⟨a, ha⟩ : ∃ a, a = (2 + C2 U) * d := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.exp (1 + E + d / 4) * (t₀ * a) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
  have hQ1 : Q = Real.exp (1 + E + d / 4) * (A * a) ^ ((d : ℝ) / 2) * U.len J ^ d := by
    rw [hQ, ht₀, show A * U.len J ^ 2 * a = A * a * U.len J ^ 2 by ring, Real.mul_rpow (by positivity) (by positivity),
      ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast (U.len J) 2, ← Real.rpow_mul hL.le, ← Real.rpow_natCast]; congr 1; push_cast; ring
  obtain ⟨F, hF, hinj, hmax⟩ := LowB.pick (D.filter fun x : S => ‖(x : Mink d).x‖ ≤ J ^ 4 ∧ J / 2 ≤ U.v (x : Mink d).t)
    (fun x : S => fun i => ⌊(x : Mink d).x i / U.len J⌋) (fun x : S => U.v (x : Mink d).t)
  have hFm : ∀ x ∈ F, x ∈ D ∧ ‖(x : Mink d).x‖ ≤ J ^ 4 ∧ J / 2 ≤ U.v (x : Mink d).t := fun x hx =>
    Finset.mem_filter.1 (hF hx)
  have hsum := hdep F (fun x hx => (hFm x hx).1) (fun x hx => (hFm x hx).2)
    fun x hx y hy hxy => hinj x hx y hy (funext hxy)
  have hlev : ∀ x ∈ F, U.v (x : Mink d).t ≤ 4 * J := fun x hx => by
    refine hV _ (le_trans ?_ hsum)
    exact Finset.single_le_sum (f := fun x : S => Real.exp (U.v (x : Mink d).t) * U.len J ^ d)
      (fun x _ => by positivity) hx
  let cn : S → Cen d := fun x => ⟨U.v (x : Mink d).t, Real.exp (U.v (x : Mink d).t - J) * Q, (x : Mink d).x⟩
  have hb : ∀ x, 0 < (cn x).b := fun x => mul_pos (Real.exp_pos _) hQ0
  have hls : ∀ h : Cen d → ℝ, ((F.toList.map cn).map h).sum = ∑ x ∈ F, h (cn x) := fun h => by
    rw [List.map_map]; exact Finset.sum_map_toList F _
  have hmem : ∀ c ∈ F.toList.map cn, ∃ x ∈ F, cn x = c := fun c hc => by
    obtain ⟨x, hx, h⟩ := List.mem_map.1 hc
    exact ⟨x, Finset.mem_toList.1 hx, h⟩
  refine ⟨F.toList.map cn, ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, ?_, hN⟩, fun z hz hzx hvz₀ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hmem c hc; exact (hb x).le
  · obtain ⟨x, hx, rfl⟩ := hmem c hc; exact (hFm x hx).2.2
  · obtain ⟨x, hx, rfl⟩ := hmem c hc; exact hlev x hx
  · obtain ⟨x, hx, rfl⟩ := hmem c hc
    have h1 := (hFm x hx).2.1
    have : 0 < J ^ 4 := by positivity
    change ‖(x : Mink d).x‖ ≤ _
    linarith
  · rw [hls]
    have h1 : ∑ x ∈ F, (cn x).b = Q * ((Real.exp J)⁻¹ * ∑ x ∈ F, Real.exp (U.v (x : Mink d).t)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change Real.exp (U.v (x : Mink d).t - J) * Q = _
      rw [Real.exp_sub]; field_simp
    rw [← Finset.sum_mul] at hsum
    have h2 : (Real.exp J)⁻¹ * ((∑ x ∈ F, Real.exp (U.v (x : Mink d).t)) * U.len J ^ d) ≤ Cd := by
      rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
    rw [h1, hQ1, Mst, ← ha]
    obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (1 + E + d / 4) * (A * a) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by rw [hq]; positivity
    rw [← hq]
    calc _ = q * ((Real.exp J)⁻¹ * ((∑ x ∈ F, Real.exp (U.v (x : Mink d).t)) * U.len J ^ d)) := by ring
      _ ≤ q * Cd := mul_le_mul_of_nonneg_left h2 hq0
  · obtain ⟨v, hv⟩ : ∃ v, v = U.v (z : Mink d).t := ⟨_, rfl⟩
    rw [← hv] at hvz₀ ⊢
    have hv1 : 1 ≤ v := by linarith
    have hv0 : 0 < v := by linarith
    have hterm : ∀ x : S, 0 ≤ fj U A E (p₀ + 1) J N (cn x) v (z : Mink d).x := fun x =>
      (fj_le hA hE hv1 (hb x).le _).1
    have hs0 : 0 ≤ ∑ x ∈ F, fj U A E (p₀ + 1) J N (cn x) v (z : Mink d).x := Finset.sum_nonneg fun x _ => hterm x
    have key : Real.exp (v - J) ≤ Bf U p₀ A E J N (F.toList.map cn) v (z : Mink d).x := by
      rw [Bf, hls]
      have hκ : 0 < (v ^ p₀)⁻¹ := by positivity
      rcases lt_or_ge v (J / 2) with hvz | hvz
      · have h1 : Real.exp (v - J) ≤ Real.exp (-(J / 2)) := Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (-(J / 2)) ≤ (v ^ p₀)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ hv0.le (by linarith) _).trans hexp)
        linarith
      · obtain ⟨y, hy, hyz, hvy⟩ := hmax z (Finset.mem_filter.2 ⟨hz, hzx, hv ▸ hvz⟩)
        rw [← hv] at hvy
        obtain ⟨V, hVe⟩ : ∃ V, V = U.v (y : Mink d).t := ⟨_, rfl⟩
        have hVy := hlev y hy
        rw [← hVe] at hvy hVy
        obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (z : Mink d).x - (y : Mink d).x := ⟨_, rfl⟩
        have h1 : ‖Δ‖ ^ 2 ≤ d * U.len J ^ 2 := by
          rw [hΔ, EuclideanSpace.real_norm_sq_eq]
          have : ∀ i ∈ Finset.univ, ((z : Mink d).x - (y : Mink d).x) i ^ 2 ≤ U.len J ^ 2 := fun i _ => by
            have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hyz i).symm
            rw [← sub_div, abs_div, abs_of_pos hL, div_lt_one hL] at h2
            change ((z : Mink d).x i - (y : Mink d).x i) ^ 2 ≤ U.len J ^ 2
            exact sq_le_sq' (by linarith [(abs_lt.1 h2).1]) (abs_lt.1 h2).2.le
          refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
          simp
        obtain ⟨C, hC⟩ : ∃ C, C = ck U A E (p₀ + 1) J V := ⟨_, rfl⟩
        have hτ := τ_near (U := U) (E := E) (p := p₀ + 1) hA hη (show J / 4 ≤ v by linarith) hvy hVy
        have hεb := ε_ge (U := U) (A := A) (J := J) (V := V) (p := p₀ + 1) hE hτ.1
        rw [← hC] at hτ hεb
        have hCt : C.t₀ = t₀ := by rw [hC, ht₀]; rfl
        have hu0 := C.u_nonneg v
        have hu := C.u_le hτ.1
        have hθ : 0 ≤ C.θ v := by rw [Ck.θ, hCt]; positivity
        obtain ⟨s, hs⟩ : ∃ s, s = V - v := ⟨_, rfl⟩
        have hs' : 0 ≤ s := by linarith
        rw [← hs] at hτ
        obtain ⟨T, hT⟩ : ∃ T, T = C.θ v + t₀ := ⟨_, rfl⟩
        have hT0 : 0 < T := by linarith
        have hT1 : T ≤ t₀ * (2 + C2 U) * (1 + s) := by
          have : 1 + C.u v ≤ (2 + C2 U) * (1 + s) := by
            have := Real.log_two_lt_d9
            nlinarith
          rw [hT, Ck.θ, hCt]
          have := mul_le_mul_of_nonneg_left this ht0.le
          linarith
        have hT2 : T ^ ((d : ℝ) / 2) ≤ (t₀ * a) ^ ((d : ℝ) / 2) * Real.exp s := by
          have g0 : 0 ≤ t₀ * (2 + C2 U) := by positivity
          refine (Real.rpow_le_rpow hT0.le hT1 (by positivity)).trans ?_
          rw [Real.mul_rpow g0 (by linarith), ha, ← mul_assoc t₀, Real.mul_rpow g0 (by linarith), mul_assoc]
          exact mul_le_mul_of_nonneg_left (rpow_exp_le hd hs') (by positivity)
        have h2 : T ^ (-(d : ℝ) / 2) * Real.exp (-((d : ℝ) / 4)) ≤ gauss T Δ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.rpow_nonneg hT0.le _)
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left (show U.len J ^ 2 ≤ T by linarith) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
          linarith
        have h3 := h2.trans (hT ▸ LowB.gauss_le_mix ht0 hθ hN0 Δ)
        have h6 := Finset.single_le_sum (f := fun x : S => fj U A E (p₀ + 1) J N (cn x) v (z : Mink d).x)
          (fun x _ => hterm x) hy
        have h7 : Real.exp (v - J) ≤ fj U A E (p₀ + 1) J N (cn y) v (z : Mink d).x := by
          have hc : 0 ≤ C.c v := inv_nonneg.2 (pow_nonneg hv0.le _)
          have e1 : fj U A E (p₀ + 1) J N (cn y) v (z : Mink d).x =
              Real.exp (V - J) * Q * Real.exp (C.ε v) * (C.c v + mix t₀ N (C.θ v) Δ) := by
            rw [hC, hVe, ht₀, hΔ]; rfl
          rw [e1]
          have hTp := Real.rpow_pos_of_pos hT0 ((d : ℝ) / 2)
          have h8 : 1 ≤ Q * Real.exp (-(1 + E)) * (T ^ (-(d : ℝ) / 2) * Real.exp (-((d : ℝ) / 4))) * Real.exp s := by
            have e2 : Q * Real.exp (-(1 + E)) * (T ^ (-(d : ℝ) / 2) * Real.exp (-((d : ℝ) / 4))) * Real.exp s =
                ((t₀ * a) ^ ((d : ℝ) / 2) * Real.exp s) / T ^ ((d : ℝ) / 2) := by
              have e3 : Real.exp (1 + E + d / 4) * Real.exp (-(1 + E)) * Real.exp (-((d : ℝ) / 4)) = 1 := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
              rw [hQ, neg_div, Real.rpow_neg hT0.le, div_eq_mul_inv]
              have gen : ∀ x1 x2 x3 x4 x5 x6 : ℝ, x1 * x2 * x3 = 1 → x1 * x4 * x2 * (x6 * x3) * x5 = x4 * x5 * x6 :=
                fun x1 x2 x3 x4 x5 x6 h => by linear_combination (x4 * x5 * x6) * h
              exact gen _ _ _ _ _ _ e3
            rw [e2, one_le_div hTp]; exact hT2
          have e4 : Real.exp (v - J) = Real.exp (V - J) * Real.exp (-s) := by
            rw [← Real.exp_add, hs]; congr 1; ring
          have h9 : Real.exp (-s) ≤ Q * Real.exp (-(1 + E)) * (T ^ (-(d : ℝ) / 2) * Real.exp (-((d : ℝ) / 4))) := by
            rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; exact h8
          rw [e4, mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left (h9.trans ?_) (Real.exp_pos _).le
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 hεb) (by linarith) (by positivity)
            (Real.exp_pos _).le) hQ0.le
        linarith
    have h3 : Real.exp v = Real.exp J * Real.exp (v - J) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) key (Real.exp_pos _).le (Real.exp_pos _).le
    have : 0 < 1 / J := by positivity
    linarith

end Sink

end UniverseBirth
