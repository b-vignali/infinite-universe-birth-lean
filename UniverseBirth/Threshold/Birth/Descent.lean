/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.DescentStep

/-!
# Descent for existence

Proof of `NearOfStep`: from the past `D n` of a ball at the time `n`, the first half of the labels is
taken again and again, down to the scale `v`. The first scale is chosen from the size of `D n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth.Near

open Finset

variable {d : ℕ} {U : Reg d} {S : Set (Mink d)}

/-- The score in the starting region is at most `v n + C`. -/
lemma exists_start (U : Reg d) : ∃ C : ℝ, ∀ (c : ℝ), 0 ≤ c → ∀ (n : ℕ), ∀ z ∈ cone d n,
    U.score c z ≤ U.v n + C := by
  have hg := U.g₀_pos
  set e := U.g₀ / (2 * (d + 1)) with he
  have he0 : 0 < e := by positivity
  refine ⟨2 * (d + 1) * (2 * e - Real.log e), fun c hc n z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hz
  set s := (n : ℝ) - z.t with hs
  have hs0 : 0 ≤ s := by linarith
  have h3 := U.v_sub_ge h1
  have hx := norm_nonneg z.x
  have h4 : Real.log (1 + ‖z.x‖ ^ 2) ≤ 2 * Real.log (2 + s) := by
    rw [show 2 * Real.log (2 + s) = Real.log ((2 + s) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h5 : Real.log (2 + s) ≤ e * (2 + s) - Real.log e := by
    have h6 := Real.log_le_sub_one_of_pos (mul_pos he0 (by linarith : 0 < 2 + s))
    rw [Real.log_mul he0.ne' (by linarith)] at h6; linarith
  have h7 : (d + 1) * Real.log (1 + ‖z.x‖ ^ 2) ≤ (d + 1) * (2 * (e * (2 + s) - Real.log e)) := by
    gcongr; linarith
  have h8 : (d + 1) * (2 * (e * (2 + s) - Real.log e)) = U.g₀ * s + 2 * (d + 1) * (2 * e - Real.log e) := by
    rw [he]; field_simp; ring
  have h9 := mul_nonneg hc (ENNReal.toReal_nonneg (a := U.tail z.t))
  unfold Reg.score
  linarith

/-- The numerical conditions at the start. -/
lemma eventually_start (U : Reg d) : ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, U.v n ≤ y →
    1 ≤ y ∧ (n : ℝ) + 2 < y ^ 4 / 2 ∧ -U.η₁ < y ^ 4 / 2 ∧ |U.v U.η₁| ≤ y := by
  have hg := U.g₀_pos
  have h1 : Tendsto (fun n : ℕ => U.v n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_left _ (U.v 0)
      (tendsto_natCast_atTop_atTop.const_mul_atTop hg))
    have := U.v_sub_ge (Nat.cast_nonneg (α := ℝ) n); linarith
  filter_upwards [h1.eventually_ge_atTop 4, h1.eventually_ge_atTop (1 / U.g₀), h1.eventually_ge_atTop |U.v 0|,
    h1.eventually_ge_atTop |U.v U.η₁|, h1.eventually_ge_atTop |U.η₁|] with n a1 a2 a3 a4 a5 y hy
  have b1 : 4 ≤ y := a1.trans hy
  have b2 : 16 * y ^ 2 ≤ y ^ 4 := by
    rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]; gcongr; nlinarith
  have b3 : (n : ℝ) ≤ 2 * y ^ 2 := by
    have h2 := U.v_sub_ge (Nat.cast_nonneg (α := ℝ) n)
    have h3 := neg_abs_le (U.v 0)
    have h4 := (a2.trans hy)
    rw [div_le_iff₀ hg] at h4
    have h5 : U.g₀ * n ≤ U.g₀ * (2 * y ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ y)]
    exact le_of_mul_le_mul_left h5 hg
  exact ⟨by linarith, by nlinarith, by nlinarith [neg_abs_le U.η₁], a4.trans hy⟩

open Classical in
/-- **The first state.** -/
lemma state_start {c b y : ℝ} {n : ℕ} (hb : 0 < b) {D : Finset S}
    (hlow : IsLowerSet (D : Set S)) (hD : ∀ z ∈ D, (z : Mink d) ∈ cone d n)
    (h1 : 1 ≤ y) (h2 : (n : ℝ) + 2 < y ^ 4 / 2) (h3 : -U.η₁ < y ^ 4 / 2) (h4 : |U.v U.η₁| ≤ y)
    (hs : ∀ z ∈ cone d n, U.score c z ≤ y) (hl : b / 2 * Real.exp y ≤ #D) (hu : #D ≤ b * Real.exp y) :
    State U c (b / 2) b D y := by
  have hq := q_pos y
  have he := Real.exp_pos y
  refine ⟨{D}, fun _ => 1, fun _ => zero_le_one, by simp, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ 6 * (1 + 1 / (2 * (b / 2))) * q y := by positivity
    simpa using this
  · intro k p
    rw [Finset.sum_filter, Finset.sum_singleton]
    split_ifs
    · rw [one_mul]
    · exact wordProb_nonneg _ _
  · intro A hA
    rw [Finset.mem_singleton] at hA
    subst hA
    refine ⟨hlow, le_trans ?_ hl, hu.trans ?_, fun z hz _ => ?_, fun z hz hx => ?_⟩
    · gcongr; exact mul_le_of_le_one_right (by positivity) (by linarith)
    · gcongr; exact le_mul_of_one_le_right hb.le (by linarith)
    · have : 0 ≤ 1 / y := by positivity
      linarith [hs _ (hD z hz)]
    · have h5 := (hD z hz).2
      refine cube_le (norm_nonneg _) ?_
      have h6 : U.v (z : Mink d).t ≤ y :=
        (U.v_strictMono.monotone (by linarith : (z : Mink d).t ≤ U.η₁)).trans ((le_abs_self _).trans h4)
      have h7 : y ^ 3 ≤ y ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      rcases le_or_gt 0 (U.v (z : Mink d).t) with h0 | h0
      · exact (pow_le_pow_left₀ h0 h6 3).trans (h7.trans hx.le)
      · exact (Odd.pow_neg (by decide) h0).le.trans (norm_nonneg _)
  · rw [Finset.sum_singleton, one_mul, Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero]
    · positivity
    · intro z hz h
      have h : y ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t := h
      linarith [(hD z hz).2]

/-- The descent, down to the scale `v`. -/
lemma descend {c a b v : ℝ} {D : Finset S}
    (h : ∀ y, v ≤ y → State U c a b D y → State U c a b D (y - Real.log 2)) (m : ℕ)
    (hm : State U c a b D (v + m * Real.log 2)) : State U c a b D v := by
  induction m with
  | zero => simpa using hm
  | succ m ih =>
    refine ih ?_
    have h1 := h _ (by have := Real.log_pos one_lt_two; have : 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
                       linarith) hm
    have e : v + ((m + 1 : ℕ) : ℝ) * Real.log 2 - Real.log 2 = v + m * Real.log 2 := by push_cast; ring
    rwa [e] at h1

open Classical in
/-- In `NearLaw` the elements of `A` are counted as points of the space. -/
lemma card_val (A : Finset S) (p : Mink d → Prop) :
    #(Finset.filter p (do let a ← A; pure (a : Mink d))) = #(A.filter fun z : S => p z) := by
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext z
  simp only [Finset.mem_filter, Finset.bind_def, Finset.pure_def, Finset.mem_sup, Finset.mem_singleton,
    Finset.mem_map, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨a, h1, rfl⟩, h2⟩; exact ⟨a, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨a, h1, rfl⟩, h2⟩

open Classical in
/-- What the last state gives. -/
lemma state_end {c a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {D : Finset S} {v : ℕ} (hv : 1 ≤ (v : ℝ))
    (hq : q v ≤ 1 / 40) (h1 : 6 * (1 + 1 / (2 * a)) * q v ≤ ε / 2) (h2 : 12 / (ε ^ 2 * a) ≤ v)
    (h : State U c a b D v) :
    ∃ (𝒜 : Finset (Finset S)) (w : Finset S → ℝ), (∀ A, 0 ≤ w A) ∧
      1 - ε ≤ ∑ A ∈ 𝒜, w A ∧
      (∀ (k : ℕ) (p : Fin k → S), (∀ A ∈ 𝒜, k ≤ A.card) →
        ∑ A ∈ 𝒜, w A * wordProb A p ≤ wordProb D p) ∧
      ∀ A ∈ 𝒜, IsLowerSet (A : Set S) ∧ a / 2 * Real.exp v ≤ A.card ∧
        A.card ≤ 2 * b * Real.exp v ∧
        ((A.filter fun z => (v : ℝ) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t).card : ℝ)
          ≤ ε * A.card ∧
        ∀ z ∈ A, ‖(z : Mink d).x‖ + (z : Mink d).t < (v : ℝ) ^ 4 / 2 →
          ‖(z : Mink d).x‖ ≤ (v : ℝ) ^ 4 → U.score c z ≤ v + 1 / v := by
  obtain ⟨𝒜, w, w0, w1, wL, wW, wA, wF⟩ := h
  have he := Real.exp_pos v
  have hq0 := q_pos v
  have hsz : ∀ A ∈ 𝒜, a / 2 * Real.exp v ≤ #A := fun A hA => by
    refine le_trans ?_ (wA A hA).2.1
    gcongr; nlinarith
  let N : Finset S → ℝ := fun A => #(A.filter fun z : S => (z : Mink d) ∈ farS d v)
  refine ⟨𝒜.filter fun A => N A ≤ ε * #A, w, w0, ?_, ?_, ?_⟩
  · have h3 := Finset.sum_filter_add_sum_filter_not 𝒜 (fun A => N A ≤ ε * #A) w
    have h4 : ∑ A ∈ 𝒜 with ¬ N A ≤ ε * #A, w A * (ε * (a / 2 * Real.exp v)) ≤ 3 / v * Real.exp v := by
      refine le_trans ?_ wF
      refine (Finset.sum_le_sum fun A hA => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun A _ _ => mul_nonneg (w0 A) (Nat.cast_nonneg _))
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hA
      refine mul_le_mul_of_nonneg_left ?_ (w0 A)
      exact (mul_le_mul_of_nonneg_left (hsz A h5) hε.le).trans (not_le.1 h6).le
    rw [← Finset.sum_mul] at h4
    have h5 : ∑ A ∈ 𝒜 with ¬ N A ≤ ε * #A, w A ≤ ε / 2 := by
      have hv0 : (0 : ℝ) < v := by linarith
      have h6 : 3 / (v : ℝ) * Real.exp v ≤ ε / 2 * (ε * (a / 2 * Real.exp v)) := by
        rw [div_le_iff₀ (by positivity)] at h2
        rw [div_mul_eq_mul_div, div_le_iff₀ hv0]
        nlinarith [mul_le_mul_of_nonneg_right h2 he.le]
      exact le_of_mul_le_mul_right (h4.trans h6) (by positivity)
    linarith
  · intro k p hk
    refine le_trans ?_ (wW k p)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_)
      fun A _ _ => mul_nonneg (w0 A) (wordProb_nonneg _ _)
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hA).1, hk A hA⟩
  · intro A hA
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hA
    obtain ⟨a1, a2, a3, a4, a5⟩ := wA A h3
    refine ⟨a1, hsz A h3, a3.trans ?_, by rw [card_val]; exact h4, fun z hz _ hx => a4 z hz hx⟩
    rw [show 2 * b = b * 2 by ring]
    gcongr; linarith

/-- **Descent for existence.** -/
theorem nearOfStep (d : ℕ) : NearOfStep.{u} d := by
  classical
  intro hH hS hd U hT
  obtain ⟨c, hc, hS⟩ := hS hd U hT
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ z ∈ cone d n, U.score c z ≤ U.v n + C := by
    obtain ⟨C, h⟩ := exists_start U
    exact ⟨|C|, abs_nonneg C, fun n z hz => (h c hc n z hz).trans (by linarith [le_abs_self C])⟩
  have hω := ball1_pos (d := d)
  set a₁ := ball1 d / 2 with ha₁
  have ha₁0 : 0 < a₁ := by positivity
  set b := a₁ * Real.exp (-C) with hbdef
  have hb : 0 < b := by positivity
  refine ⟨c, b / 2 / 2, 2 * b, hc, by positivity, fun Ω _ Pr _ X hX => ?_⟩
  filter_upwards [hS Ω Pr X hX, ae_cone_finite U hX, ae_cone_large U hX,
    ae_ring U hX (1 + c * (U.tail U.η₁).toReal)] with ω ⟨y₀, hy₀, hst⟩ hfin hlarge hring
  have hfin' : ∀ n : ℕ, {z : X ω | (z : Mink d) ∈ cone d n}.Finite := fun n =>
    Set.Finite.of_finite_image ((hfin n).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩))
      Subtype.val_injective.injOn
  let D : ℕ → Finset (X ω) := fun n => (hfin' n).toFinset
  have hDm : ∀ n (z : X ω), z ∈ D n ↔ (z : Mink d) ∈ cone d n := fun n z => by simp [D]
  have hDl : ∀ n, IsLowerSet (D n : Set (X ω)) := fun n z z' h hz =>
    Finset.mem_coe.2 ((hDm n z').2 (cone_lower n h ((hDm n z).1 (Finset.mem_coe.1 hz))))
  have hDc : ∀ n, #(D n) = (X ω ∩ cone d n).ncard := fun n => by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ X ω)), ← Set.ncard_coe_finset]
    congr 1; ext z
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, hDm]
    exact ⟨fun ⟨z', h, e⟩ => e ▸ ⟨z'.2, h⟩, fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩⟩
  refine ⟨D, hDl, fun x => ?_, fun ε hε => ?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (x : Mink d).t,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖(x : Mink d).x‖ + (x : Mink d).t)] with n h1 h2
    exact (hDm n x).2 ⟨h1, by linarith⟩
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hring.and (eventually_num U (1 + c * (U.tail U.η₁).toReal) (b / 2)))
  have hq : Tendsto (fun v : ℕ => q v) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num))
  have hq2 : Tendsto (fun v : ℕ => 6 * (1 + 1 / (2 * (b / 2))) * q v) atTop (𝓝 0) := by
    simpa using hq.const_mul (6 * (1 + 1 / (2 * (b / 2))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop y₀,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop Y,
    hq.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 40), hq2.eventually_le_const (half_pos hε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (12 / (ε ^ 2 * (b / 2)))] with v v1 v2 v3 v4 v5
  have hvt : Tendsto (fun n : ℕ => U.v n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_left _ (U.v 0)
      (tendsto_natCast_atTop_atTop.const_mul_atTop U.g₀_pos))
    have := U.v_sub_ge (Nat.cast_nonneg (α := ℝ) n); linarith
  filter_upwards [hlarge, eventually_start U, hvt.eventually_ge_atTop v] with n n1 n2 n3
  -- the first scale
  have hL := Real.log_pos one_lt_two
  rw [← hDc] at n1
  have hD0 : (0 : ℝ) < #(D n) := lt_of_lt_of_le (by positivity) n1
  set K := Real.log (#(D n) / b) with hK
  have hKe : Real.exp K = #(D n) / b := Real.exp_log (by positivity)
  have hKn : U.v n + C ≤ K := by
    rw [← Real.exp_le_exp, hKe, le_div_iff₀ hb, hbdef, Real.exp_add]
    calc Real.exp (U.v n) * Real.exp C * (a₁ * Real.exp (-C))
        = a₁ * Real.exp (U.v n) * (Real.exp C * Real.exp (-C)) := by ring
      _ = a₁ * Real.exp (U.v n) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := n1
  have hKv : (v : ℝ) ≤ K := by linarith
  set m := ⌈(K - v) / Real.log 2⌉₊ with hm
  have m1 : K ≤ v + m * Real.log 2 := by
    have := Nat.le_ceil ((K - v) / Real.log 2)
    rw [div_le_iff₀ hL] at this; linarith
  have m2 : v + m * Real.log 2 ≤ K + Real.log 2 := by
    have := (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hKv) hL.le)).le
    have h := mul_le_mul_of_nonneg_right this hL.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hL.ne'] at h; linarith
  obtain ⟨s1, s2, s3, s4⟩ := n2 (v + m * Real.log 2) (by linarith)
  have hu : (#(D n) : ℝ) ≤ b * Real.exp (v + m * Real.log 2) := by
    have := Real.exp_le_exp.2 m1
    rwa [hKe, div_le_iff₀ hb, mul_comm] at this
  have hl : b / 2 * Real.exp (v + m * Real.log 2) ≤ #(D n) := by
    have := Real.exp_le_exp.2 m2
    rw [Real.exp_add K, Real.exp_log two_pos, hKe, div_mul_eq_mul_div, le_div_iff₀ hb] at this
    linarith
  have hstart := state_start (c := c) hb (hDl n) (fun z hz => (hDm n z).1 hz) s1 s2 s3 s4
    (fun z hz => (hC n z hz).trans (by linarith)) hl hu
  have hend : State U c (b / 2) b (D n) v := by
    refine descend (fun y hy hs => ?_) m hstart
    obtain ⟨⟨T, t1, t2, t3, t4⟩, hN⟩ := hY y (v2.trans hy)
    exact step hH hT hc (half_pos hb) hb hN (fun A a1 a2 a3 => hst y (v1.trans hy) A a1 a2 a3) t1 t2 t3 t4 hs
  have hv1 : (1 : ℝ) ≤ v := by linarith
  exact state_end (half_pos hb) hb hε hv1 v3 v4 v5 hend

end UniverseBirth.Near
