/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.BarrierEnds
public import UniverseBirth.Threshold.NoBirth.Departure
public import UniverseBirth.Threshold.NoBirth.LightConeCount

/-!
# Theorem B (1), nonexistence: the descent under the sinking barrier, and low sets
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

namespace Sink

open LowB (exp_num exp_num2)
open Stat (mul_log_le)

variable {d : ℕ} {U : Reg d} {S : Set (Mink d)} {v₀ : ℝ}

/-- The state at the level `y`: a down-set of about `e^y` elements under the barrier `f`. -/
structure St' (U : Reg d) (v₀ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (y : ℝ) (D : Finset S) : Prop where
  lower : IsLowerSet (D : Set S)
  far : U.Far y D
  under : ∀ z ∈ D, ‖(z : Mink d).x‖ ≤ y ^ 4 → Und U v₀ f y (z : Mink d)
  card : |(D.card : ℝ) - Real.exp y| ≤ Real.exp (7 / 8 * y)

/-- **One step.** -/
lemma step' {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ} (hy : 300 ≤ y) {D : Finset S} (hD : St' U v₀ f y D)
    (hB : Blocks S y D {z | ‖z.x‖ ≤ (y - Real.log 2) ^ 4 ∧ ¬ Und U v₀ f (y - Real.log 2) z})
    (hf : ∀ z, Und U v₀ f y z → U.v z.t ≤ (y - Real.log 2) ^ (4 / 3 : ℝ)) (B : Set S) :
    ∃ A ⊆ D, St' U v₀ f (y - Real.log 2) A ∧ massIn D B ≤ massIn A B + Real.exp (-(y / 2)) := by
  obtain ⟨H, R, W, hH, hRH, hfin, hcard, hDR, hbad, hab⟩ := hB
  obtain ⟨n1, n2⟩ := exp_num hy
  obtain ⟨-, n4, n5⟩ := exp_num2 y
  have hl := Real.log_two_lt_d9
  have p1 := Real.exp_pos y
  have p2 := Real.exp_pos (3 / 4 * y)
  have hc := abs_le.1 hD.card
  have herr : ((S ∩ R).ncard : ℝ) * Real.exp (-(4 * y)) + D.card / (4 * Real.exp (3 / 4 * y) ^ 2) ≤
      Real.exp (-(y / 2)) := by
    have h1 : ((S ∩ R).ncard : ℝ) * Real.exp (-(4 * y)) ≤ Real.exp (-(y / 2)) / 4 := by
      refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
      have h4 : 4 ≤ Real.exp (3 / 2 * y) := by linarith [Real.add_one_le_exp (3 / 2 * y)]
      rw [← Real.exp_add, show -(y / 2) = 2 * y + -(4 * y) + 3 / 2 * y by ring, Real.exp_add _ (3 / 2 * y)]
      nlinarith [Real.exp_pos (2 * y + -(4 * y))]
    have h2 : (D.card : ℝ) / (4 * Real.exp (3 / 4 * y) ^ 2) ≤ Real.exp (-(y / 2)) / 2 := by
      have e : Real.exp (-(y / 2)) / 2 * (4 * Real.exp (3 / 4 * y) ^ 2) = 2 * Real.exp y := by
        have : Real.exp (-(y / 2)) * Real.exp (3 / 4 * y) ^ 2 = Real.exp y := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        linear_combination 2 * this
      rw [div_le_iff₀ (by positivity), e]; linarith
    linarith [Real.exp_pos (-(y / 2))]
  have hlt : Real.exp (-(y / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨A, hAD, hA, hAc, hAW, hAm⟩ := descentStep (Mink d) S H R D W (1 / y ^ 4) (Real.exp (-(4 * y)))
    (Real.exp (3 / 4 * y)) hD.lower hH hRH hfin hDR hbad p2 (by linarith) (herr.trans_lt hlt) B
  have hy' : 0 ≤ y - Real.log 2 := by linarith
  refine ⟨A, hAD, ⟨hA, fun z hz hzx => ?_, fun z hz hzx => ?_, ?_⟩, hAm.trans (by linarith)⟩
  · by_cases h : ‖(z : Mink d).x‖ ≤ y ^ 4
    · have h1 := hf _ (hD.under z (hAD hz) h)
      refine h1.trans ?_
      have h2 := Real.rpow_le_rpow (by positivity) hzx.le (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      refine le_trans (le_of_eq ?_) h2
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy']; norm_num
    · exact hD.far z (hAD hz) (not_le.1 h)
  · by_contra hcon
    obtain ⟨h1, h2⟩ := hab (z : Mink d) ⟨hzx, hcon⟩
    exact absurd (hAW z hz h1) (not_lt.2 h2)
  · rw [n5]
    have h1 := abs_le.1 hAc
    rw [abs_le]; constructor <;> linarith

/-- **The descent**, `n` steps from the level `v + n log 2` to the level `v`. -/
lemma steps' {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ} (hv : 300 ≤ v) (n : ℕ) {D : Finset S}
    (hD : St' U v₀ f (v + n * Real.log 2) D)
    (hB : ∀ y, v ≤ y → y ≤ v + n * Real.log 2 → ∀ D : Finset S, St' U v₀ f y D →
      Blocks S y D {z | ‖z.x‖ ≤ (y - Real.log 2) ^ 4 ∧ ¬ Und U v₀ f (y - Real.log 2) z})
    (hf : ∀ y, v ≤ y → y ≤ v + n * Real.log 2 → ∀ z,
      Und U v₀ f y z → U.v z.t ≤ (y - Real.log 2) ^ (4 / 3 : ℝ)) (B : Set S) :
    ∃ A ⊆ D, St' U v₀ f v A ∧ massIn D B ≤ massIn A B + 3 * Real.exp (-(v / 2)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ i ≤ n, ∃ A ⊆ D, St' U v₀ f (v + ((n - i : ℕ) : ℝ) * Real.log 2) A ∧
      massIn D B ≤ massIn A B + 3 * Real.exp (-((v + ((n - i : ℕ) : ℝ) * Real.log 2) / 2)) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨D, subset_rfl, hD, by have := Real.exp_pos (-((v + ((n - 0 : ℕ) : ℝ) * Real.log 2) / 2)); linarith⟩
    | succ i ih =>
      intro hi
      obtain ⟨A, hAD, hA, hAm⟩ := ih (by omega)
      have e : ((n - i : ℕ) : ℝ) = ((n - (i + 1) : ℕ) : ℝ) + 1 := by
        rw [show n - i = n - (i + 1) + 1 by omega]; push_cast; ring
      have h0 : (0 : ℝ) ≤ ((n - (i + 1) : ℕ) : ℝ) := by positivity
      have h1 : v ≤ v + ((n - i : ℕ) : ℝ) * Real.log 2 := by rw [e]; nlinarith
      have h2 : v + ((n - i : ℕ) : ℝ) * Real.log 2 ≤ v + n * Real.log 2 := by
        have : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
        nlinarith
      obtain ⟨A', h3, h4, h5⟩   := step' (hv.trans h1) hA (hB _ h1 h2 A hA) (hf _ h1 h2) B
      have e2 : v + ((n - i : ℕ) : ℝ) * Real.log 2 - Real.log 2 = v + ((n - (i + 1) : ℕ) : ℝ) * Real.log 2 := by
        rw [e]; ring
      have h6 := (exp_num2 (v + ((n - i : ℕ) : ℝ) * Real.log 2)).1
      rw [e2] at h4 h6
      exact ⟨A', h3.trans hAD, h4, by linarith⟩
  obtain ⟨A, h1, h2, h3⟩ := key n le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at h2 h3
  exact ⟨A, h1, h2, h3⟩

/-- An element under the barrier is not too late. -/
lemma ev_und (U : Reg d) (k : ℕ) (hv₀ : 1 ≤ v₀) : ∀ᶠ y : ℝ in atTop, ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ v x, v₀ ≤ v → F v x ≤ v ^ k) → ∀ z, Und U v₀ F y z →
      U.v z.t ≤ 2 * y + 2 ∧ U.v z.t ≤ (y - Real.log 2) ^ (4 / 3 : ℝ) := by
  obtain ⟨w, hw⟩ := eventually_atTop.1 (mul_log_le (Nat.cast_nonneg (α := ℝ) k) (show (0 : ℝ) < 1 / 2 by norm_num))
  have h1 : Tendsto (fun y : ℝ => (y - 1) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  filter_upwards [eventually_ge_atTop v₀, eventually_ge_atTop w, eventually_ge_atTop 4, h1.eventually_ge_atTop 4]
    with y h2 h3 h4 h5 F hF z hz
  have key : U.v z.t ≤ 2 * y + 2 := by
    rcases lt_or_ge (U.v z.t) v₀ with h | h
    · linarith
    rcases lt_or_ge (U.v z.t) w with h' | h'
    · linarith
    have h0 : 0 < U.v z.t := by linarith
    have h6 := (hz h).trans (mul_le_mul_of_nonneg_left (hF _ z.x h) (Real.exp_pos _).le)
    have h7 := Real.log_le_log (Real.exp_pos _) h6
    rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h7
    have h8 := hw _ h'
    have h9 : 1 / y ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  refine ⟨key, key.trans ?_⟩
  have hl := Real.log_two_lt_d9
  have h10 : (y - 1) ^ (4 / 3 : ℝ) ≤ (y - Real.log 2) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h11 : (y - 1) ^ (4 / 3 : ℝ) = (y - 1) * (y - 1) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  nlinarith

/-- The last level: a low barrier gives low elements. -/
lemma ev_low (U : Reg d) {p₀ : ℕ} (hp : d + 4 ≤ p₀) (hv₀ : 1 ≤ v₀) : ∀ᶠ v : ℝ in atTop,
    ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ w x, v₀ ≤ w → w ≤ 2 * v + 2 → F w x ≤ 3 * (w ^ p₀)⁻¹) →
    ∀ z, Und U v₀ F v z → U.v z.t ≤ 2 * v + 2 → U.v z.t ≤ v - (d + 3) * Real.log v := by
  filter_upwards [mul_log_le (show (0 : ℝ) ≤ d + 3 by positivity) (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_ge_atTop (2 * v₀), eventually_ge_atTop (Real.exp (3 + p₀)), eventually_ge_atTop 1]
    with v h1 h2 h3 h4 F hF z hz hz2
  rcases lt_or_ge (U.v z.t) (v / 2) with h | h
  · linarith
  have hv0 : 0 < v := by linarith
  have h5 := hF _ z.x (by linarith) hz2
  have h6 := (hz (by linarith)).trans (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)
  have h7 : ((U.v z.t) ^ p₀)⁻¹ ≤ ((v / 2) ^ p₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h _)
  have h8 := h6.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (by norm_num)) (Real.exp_pos _).le)
  have h9 := Real.log_le_log (Real.exp_pos _) h8
  rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_pow, Real.log_div hv0.ne' two_ne_zero] at h9
  have h10 : 3 + (p₀ : ℝ) ≤ Real.log v := by rwa [Real.le_log_iff_exp_le hv0]
  have h11 : 1 / v ≤ 1 := by rw [div_le_one hv0]; linarith
  have h12 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h13 : (d : ℝ) + 4 ≤ p₀ := by exact_mod_cast hp
  have h14 := mul_le_mul_of_nonneg_right h13 (show 0 ≤ Real.log v by linarith [Nat.cast_nonneg (α := ℝ) p₀])
  have h15 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) p₀)
  have : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg _
  linarith

/-- The scale of the start is large. -/
lemma ev_start (U : Reg d) (p₀ : ℕ) {Cd : ℝ} (hC : 0 < Cd) : ∀ᶠ J : ℝ in atTop, U.v U.η₁ ≤ J / 4 ∧
    J ^ p₀ ≤ Real.exp (J / 2) ∧ ∀ V, Real.exp V * U.len J ^ d ≤ Cd * Real.exp J → V ≤ 4 * J := by
  obtain ⟨p, p1, hp⟩ := Stat.len_ge U
  filter_upwards [eventually_ge_atTop (4 * U.v U.η₁), eventually_exp_big p₀ (show (0 : ℝ) < 1 / 2 by norm_num), hp,
    eventually_ge_atTop (Real.log Cd), mul_log_le (show 0 ≤ (d : ℝ) * p by positivity) (one_pos (α := ℝ)),
    eventually_ge_atTop 1] with J h1 h2 h3 h4 h5 h6
  refine ⟨by linarith, by rwa [show J / 2 = 1 / 2 * J by ring], fun V hV => ?_⟩
  have hl := U.len_pos J
  have h7 := Real.log_le_log (by positivity) hV
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_mul hC.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow] at h7
  have h8 := Real.log_le_log (by positivity) h3
  rw [Real.log_inv, Real.log_pow] at h8
  have h9 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) d)
  linarith

/-- **Low sets.** -/
theorem lowSet (d : ℕ) : LowSet.{u} d := by
  intro hd U htail
  obtain ⟨Cd, hCd, hdep⟩ := RDep.regDeparture d hd U
  obtain ⟨p₀, hp₀⟩ : ∃ p : ℕ, p = d + 4 + ⌈Cω U⌉₊ := ⟨_, rfl⟩
  have hpω : Cω U ≤ p₀ + 1 := by
    have := Nat.le_ceil (Cω U)
    rw [hp₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨A, E, w₀, hA, hE, hw1, hw2, hT⟩ := exists_term U (p₀ + 1) (q := qU U) (Cω := Cω U) (one_le_qU U)
  obtain ⟨k, hk⟩ := bar_bd U p₀ hA hE
  obtain ⟨M, hM⟩ : ∃ M, M = Mst U A E Cd := ⟨_, rfl⟩
  have hC2 := one_le_C2 U
  have hM0 : 0 ≤ M := by rw [hM, Mst]; positivity
  obtain ⟨v₁, hv₁⟩ := hk M hM0
  -- the first level where the barrier is used
  obtain ⟨v₀, hv₀⟩ : ∃ v, v = max (max w₀ v₁) (1 + M * Real.exp 2) := ⟨_, rfl⟩
  have b1 : w₀ ≤ v₀ := hv₀ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have b2 : v₁ ≤ v₀ := hv₀ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have b3 : 1 + M * Real.exp 2 ≤ v₀ := hv₀ ▸ le_max_right _ _
  have b4 : 1 ≤ v₀ := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * k + (2 * p₀ + 4) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := ev_big U
  have hbig := hr n p₀ k v₀ b4
  intro Ω _ Pr _ X hX
  filter_upwards [hdep Ω Pr X hX, ae_blocks (by omega) (by omega) hbig hX] with ω hω1 hω2
  obtain ⟨J₀, hω1⟩ := hω1
  obtain ⟨y₀, hy₀, hω2⟩ := hω2
  have hqr := rw'_pos d (one_le_qU U)
  have hp1 : (1 : ℝ) ≤ p₀ := by exact_mod_cast (by omega : 1 ≤ p₀)
  -- the conditions on the scales
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.1 (hbig.and ((ev_und U k b4).and ((ev_low U (p₀ := p₀) (by omega) b4).and
    ((eventually_ge_atTop (2 * v₀)).and ((eventually_ge_atTop (200 * qU U ^ 2 * (1 + d) * (p₀ + 1) ^ 2)).and
    ((eventually_ge_atTop (2 * (p₀ + 1) / rw' d (qU U))).and (eventually_ge_atTop (2 / U.g₀))))))))
  refine ⟨max (max 300 y₀) y₁, by
    have := le_max_left (max 300 y₀) y₁; have := le_max_left 300 y₀; linarith, fun v hv => ?_⟩
  obtain ⟨⟨hv1, hv2⟩, hv3⟩ : (300 ≤ v ∧ y₀ ≤ v) ∧ y₁ ≤ v := by simpa only [max_le_iff] using hv
  have hv0 : 0 < v := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the first scale
  have hJt : Tendsto (fun n : ℕ => v + n * Real.log 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hl)
  obtain ⟨m, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := (hJt.eventually ((ev_start U p₀ hCd).and
    ((bar_end htail hd p₀ hA hE hM0 (2 * v + 2)).and ((eventually_ge_atTop J₀).and (eventually_ge_atTop (4 * v₀)))))).exists
  obtain ⟨J, hJ⟩ : ∃ J, J = v + m * Real.log 2 := ⟨_, rfl⟩
  rw [← hJ] at h1 h2 h3 h4 h5 h6
  have hvJ : v ≤ J := by rw [hJ]; have : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
                         linarith
  have hL := U.len_pos J
  have ht₀ : 0 < A * U.len J ^ 2 := by positivity
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ J ^ 10 ≤ 4 ^ N * (A * U.len J ^ 2) := by
    obtain ⟨N, h1, h2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 4 by norm_num)).eventually_ge_atTop
      (J ^ 10 / (A * U.len J ^ 2))).and (eventually_gt_atTop 0)).exists
    exact ⟨N, h2, by rwa [div_le_iff₀ ht₀] at h1⟩
  have hK : 0 < ⌈Real.exp J⌉₊ := Nat.ceil_pos.2 (Real.exp_pos _)
  refine ⟨⌈Real.exp J⌉₊, hK, fun D hD hDc B => ?_⟩
  have hc1 : Real.exp J ≤ D.card := by rw [hDc]; exact Nat.le_ceil _
  have hc2 : (D.card : ℝ) ≤ Real.exp J + 1 := by rw [hDc]; exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hJ1 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
  obtain ⟨hfar, hF⟩ := hω1 J h5 D hD (by linarith)
  obtain ⟨L, hLc, hLu⟩ := start' (v₀ := v₀) hd hA hE h1 b4 h2 h3 hN0 hN hF
  rw [← hM] at hLc
  have hbd : ∀ w x, v₀ ≤ w → (w ^ p₀)⁻¹ ≤ Bf U p₀ A E J N L w x ∧ Bf U p₀ A E J N L w x ≤ w ^ k := fun w x hw =>
    hv₁ J N L (by linarith) hLc w x (b2.trans hw)
  obtain ⟨A', hA'D, hA', hmass⟩ := steps' (U := U) (v₀ := v₀) (f := Bf U p₀ A E J N L) hv1 m (D := D) (by
      rw [← hJ]
      refine ⟨hD, hfar, hLu, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      have := Real.one_le_exp (show 0 ≤ 7 / 8 * J by linarith)
      linarith)
    (fun y g1 g2 D' hD' => hω2 y (hv2.trans g1) _ hbd (fun z z1 z2 => by
      obtain ⟨c1, -, -, c2, c3, c4, c5⟩ := hy₁ z (by linarith)
      have hz0 : 0 < z := by linarith
      rw [← hJ] at g2
      rw [div_le_iff₀ hqr] at c4
      rw [div_le_iff₀ U.g₀_pos] at c5
      refine su_bar (M := M) hA hw2 hw1 hT b1 h6 hLc hbd (by omega) hpω (by omega) (by omega) c1.bg (by linarith) c2 ?_
        (by linarith) ?_ (by linarith)
      · exact c3.trans (le_mul_of_one_le_left hz0.le hp1)
      · have := mul_le_mul_of_nonneg_right c5 hz0.le
        nlinarith) D' hD'.under hD'.far)
    (fun y g1 g2 z hz => ((hy₁ y (hv3.trans g1)).2.1 _ (fun w x hw => (hbd w x hw).2) z hz).2) B
  have n2 := (exp_num hv1).2
  have hc := (abs_le.1 hA'.card).1
  refine ⟨A', hA'D, hA'.lower, by linarith [Real.exp_pos v], hmass.trans (add_le_add le_rfl ?_), hA'.far, fun z hz hzx => ?_⟩
  · have h3 : 3 ≤ Real.exp (v / 4) := by linarith [Real.add_one_le_exp (v / 4)]
    rw [show -(v / 4) = -(v / 2) + v / 4 by ring, Real.exp_add]
    nlinarith [Real.exp_pos (-(v / 2))]
  · obtain ⟨-, c1, c2, -⟩ := hy₁ v hv3
    have g1 := hA'.under z hz hzx
    exact c2 _ (fun w x i1 i2 => h4 N L hLc w x (b3.trans i1) i2) _ g1 (c1 _ (fun w x hw => (hbd w x hw).2) _ g1).1

/-- **Nonexistence.** -/
theorem regNoBirth (d : ℕ) : RegNoBirth.{u} d := RDep.noBirthOfLow d (lowSet d)

end Sink

end UniverseBirth
