/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.DescentLevels

/-!
# The descent under the ceilings, for one realization of the process
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {U : Uni d} {P : Par U}

lemma step_alg {i g : ℝ} (hi : 0 ≤ i) (hg : 0 ≤ g) :
    (1 / 2 + g) * (1 - 4 * (i + 1) * g) ≤ (1 - 4 * i * g) * (1 / 2 - g) := by
  nlinarith [mul_nonneg hi (mul_nonneg hg hg), mul_nonneg hg hg]

/-- What is known about the realization `S` at the scale `J`. -/
structure Sit (k : KPar P) (C L₀ : ℝ) (J : ℕ) (S : Set (Mink d)) : Prop where
  J2 : 600 ≤ J
  big : Big P J
  bad : ∀ (q : Wts d J) (i : ℕ), i < J / 2 →
    badProb (S ∩ Di k J q i) (Vi k J q i) (1 / (J : ℝ) ^ pp d) ≤ Real.exp (-Real.exp (J / 6))
  box : (S ∩ BoxJ P J).Finite ∧
    ((S ∩ BoxJ P J).ncard : ℝ) ≤ (J : ℝ) ^ 2 * (Real.exp (J + P.c₂) * ((J : ℝ) ^ (4 * d + 1) + 1))
  dep : ∀ D : Finset S, IsLowerSet (D : Set S) → ∀ F ⊆ D,
    (∀ x ∈ F, L₀ ≤ U.v (x : Mink d).t ∧ ‖(x : Mink d).x‖ ≤ U.v (x : Mink d).t ^ 4) →
    (∀ x ∈ F, ∀ y ∈ F, (∀ i, ⌊(x : Mink d).x i⌋ = ⌊(y : Mink d).x i⌋) → x = y) →
    ∑ x ∈ F, Real.exp (U.v (x : Mink d).t) ≤ C * D.card
  C_pos : 0 < C
  hC : 2 * C ≤ Real.exp P.c₂
  num0 : L₀ ≤ J / 4
  num1 : 4 * Real.log J ≤ J / 12
  num2 : (J : ℝ) ^ 2 * (Real.exp (J + P.c₂) * ((J : ℝ) ^ (4 * d + 1) + 1)) * Real.exp (-Real.exp (J / 6)) ≤ gap J / 2
  num3 : (J : ℝ) ^ 8 ≤ Real.exp (J / 3)

/-- The down-set at the step `i`. -/
structure Inv (k : KPar P) (J : ℕ) (q : Wts d J) (S : Set (Mink d)) (i : ℕ) (D : Finset S) : Prop where
  lower : IsLowerSet (D : Set S)
  lo : Real.exp (lev J i) * (1 - 4 * i * gap J) ≤ D.card
  hi : (D.card : ℝ) ≤ 2 * Real.exp (lev J i)
  ceil : ∀ x ∈ D, (x : Mink d) ∈ Hi P J i → Real.exp (U.v (x : Mink d).t - lev J i) / Phi k J q x ≤ 1

namespace Sit

variable {k : KPar P} {C L₀ : ℝ} {J : ℕ} {S : Set (Mink d)} (h : Sit k C L₀ J S)
include h

lemma two_le : 2 ≤ J := by have := h.J2; omega
lemma Jr : (600 : ℝ) ≤ J := by exact_mod_cast h.J2

lemma geom {i : ℕ} (hi : i ≤ J / 2) {x : Mink d} (hx : x ∈ Hi P J i) :
    J / 4 ≤ U.v x.t ∧ ‖x.x‖ ≤ U.v x.t ^ 4 := by
  have hJ := h.Jr
  have hg := U.g₀_pos
  obtain ⟨h1, h2⟩ := lev_mem h.two_le hi
  have h3 := v_start U J i
  have h4 := U.v_sub_ge hx.1.le
  have h5 := U.v_strictMono hx.1
  have h6 := h.num1
  have hv : J / 4 ≤ U.v x.t := by linarith
  refine ⟨hv, ?_⟩
  have l := lvl k h.two_le h.big (fun _ => 0) hi
  have h7 := l.rad'_le.1
  have h8 : 0 ≤ (4 * Real.log J + P.c₂ + 1) / U.g₀ := div_nonneg (by linarith [l.log0, P.hc]) hg.le
  have h9 : x.t - start U J i ≤ J * U.v x.t := by
    have h10 : x.t - start U J i ≤ U.g₀⁻¹ * U.v x.t := by
      rw [← div_eq_inv_mul, le_div_iff₀ hg]
      linarith [l.t₀_ge.1]
    exact h10.trans (mul_le_mul_of_nonneg_right h.big.g₀J (by linarith))
  have h11 : ‖x.x‖ ≤ d * (2 * (J : ℝ) ^ 2 + J * U.v x.t) := by
    refine norm_le_of_coord fun j => (hx.2 j).le.trans ?_
    rw [Par.rad'] at h7; linarith
  refine h11.trans ?_
  have hv0 : 150 ≤ U.v x.t := by linarith
  have hJ4 : (J : ℝ) ≤ 4 * U.v x.t := by linarith
  calc (d : ℝ) * (2 * (J : ℝ) ^ 2 + J * U.v x.t)
      ≤ (4 * U.v x.t) * (2 * (4 * U.v x.t) ^ 2 + 4 * U.v x.t * U.v x.t) := by
        have := h.big.dJ
        have h12 : (d : ℝ) ≤ 4 * U.v x.t := by linarith
        gcongr
    _ = 144 * U.v x.t ^ 3 := by ring
    _ ≤ U.v x.t * U.v x.t ^ 3 := by gcongr; linarith
    _ = U.v x.t ^ 4 := by ring

/-- The elements of a down-set are not much higher than its size. -/
lemma dep_one {D : Finset S} (hD : IsLowerSet (D : Set S)) {x : S} (hx : x ∈ D) {i : ℕ}
    (hc : (D.card : ℝ) ≤ 2 * Real.exp (lev J i)) (h1 : J / 4 ≤ U.v (x : Mink d).t)
    (h2 : ‖(x : Mink d).x‖ ≤ U.v (x : Mink d).t ^ 4) : U.v (x : Mink d).t ≤ lev J i + P.c₂ := by
  have h3 := h.dep D hD {x} (Finset.singleton_subset_iff.2 hx)
    (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact ⟨h.num0.trans h1, h2⟩)
    (fun y hy z hz _ => by rw [Finset.mem_singleton.1 hy, Finset.mem_singleton.1 hz])
  rw [Finset.sum_singleton] at h3
  refine Real.exp_le_exp.1 (h3.trans ?_)
  rw [Real.exp_add]
  have h4 := mul_le_mul_of_nonneg_left hc h.C_pos.le
  have h5 := mul_le_mul_of_nonneg_left h.hC (Real.exp_pos (lev J i)).le
  linarith

lemma Di_sub (q : Wts d J) {i : ℕ} (hi : i ≤ J / 2) : Di k J q i ⊆ BoxJ P J := fun z hz => by
  have l := lvl k h.two_le h.big q hi
  have h1 := l.reg_sub hz.1 (e := 0) (by rw [add_zero]; exact hz.2.1) (by norm_num)
  exact ⟨hz.2.1.trans (by linarith [l.yu]),
    (norm_snd_le (z : ℝ × EuclideanSpace ℝ (Fin d))).trans (l.bdd_bx h1)⟩

lemma four_i_gap {i : ℕ} (hi : i ≤ J / 2) : 4 * i * gap J ≤ 1 / 2 := by
  have hJ := h.Jr
  have h2 : (i : ℝ) ≤ J / 2 := (Nat.cast_le.2 hi).trans Nat.cast_div_le
  have h1 := gap_pos h.two_le
  calc 4 * i * gap J ≤ 4 * (J / 2) * gap J := by gcongr
    _ = 2 / J := by rw [gap]; field_simp; norm_num
    _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Under the ceiling after one more step. -/
def Under (k : KPar P) (J : ℕ) (q : Wts d J) (S : Set (Mink d)) (i : ℕ) (D : Finset S) : Prop :=
  ∀ x ∈ D, U.v (x : Mink d).t ≤ lev J i + P.c₂ →
    Real.exp (U.v (x : Mink d).t - lev J i) / Phi k J q x ≤ 1 / 2 + gap J

/-- **One step.** -/
lemma step (q : Wts d J) {i : ℕ} (hi : i < J / 2) {D : Finset S} (hD : Inv k J q S i D) (B : Set S) :
    ∃ A : Finset S, Inv k J q S (i + 1) A ∧ Under k J q S i A ∧ massIn D B ≤ massIn A B + gap J := by
  have hJ := h.Jr
  have hJ0 : (0 : ℝ) < J := by linarith
  have h2 := h.two_le
  have l := lvl k h2 h.big q hi.le
  have hgp := gap_pos h2
  have hgl := gap_le h2
  have hlev := (lev_mem h2 hi.le).1
  have h4 := h.four_i_gap hi.le
  have hE : Real.exp (J / 3) ≤ Real.exp (lev J i) := Real.exp_le_exp.2 hlev
  have hcard : Real.exp (J / 3) / 2 ≤ D.card := by
    refine le_trans ?_ hD.lo
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - 4 * i * gap J by linarith) (Real.exp_pos (lev J i)).le
    linarith
  have hDpos : (0 : ℝ) < D.card := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨t, ht⟩ : ∃ t, t = (D.card : ℝ) / J ^ 3 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hJ3 : 8 ≤ (J : ℝ) ^ 3 := by have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ J by linarith) 3; linarith
  have ht1 : t < D.card / 2 := by
    rw [ht]; exact div_lt_div_of_pos_left hDpos two_pos (by linarith)
  have hR : ∀ x ∈ D, (x : Mink d) ∈ Hi P J i → (x : Mink d) ∈ Di k J q i := fun x hx hxH => by
    obtain ⟨g1, g2⟩ := h.geom hi.le hxH
    exact ⟨hxH, h.dep_one hD.lower hx hD.hi g1 g2, hD.ceil x hx hxH⟩
  have hsub : S ∩ Di k J q i ⊆ S ∩ BoxJ P J := inter_subset_inter_right _ (h.Di_sub q hi.le)
  have herr : ((S ∩ Di k J q i).ncard : ℝ) * Real.exp (-Real.exp (J / 6)) + D.card / (4 * t ^ 2) ≤ gap J := by
    have e1 : ((S ∩ Di k J q i).ncard : ℝ) ≤ (S ∩ BoxJ P J).ncard := by
      exact_mod_cast ncard_le_ncard hsub h.box.1
    have e2 := mul_le_mul_of_nonneg_right (e1.trans h.box.2) (Real.exp_pos (-Real.exp ((J : ℝ) / 6))).le
    have e3 : (D.card : ℝ) / (4 * t ^ 2) ≤ gap J / 2 := by
      have e4 : (D.card : ℝ) / (4 * t ^ 2) = (J : ℝ) ^ 6 / (4 * D.card) := by rw [ht]; field_simp
      have e5 : gap J / 2 = (J : ℝ) ^ 6 / (2 * (J : ℝ) ^ 8) := by rw [gap]; field_simp
      rw [e4, e5]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have := h.num3; linarith
    linarith [h.num2]
  have hg6 : 1 / (J : ℝ) ^ pp d ≤ gap J / 2 := by
    have e : gap J / 2 = 1 / (2 * J ^ 2) := by rw [gap]; field_simp
    rw [e]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 2 * (J : ℝ) ^ 2 ≤ J * J ^ 2 := by gcongr; linarith
      _ = (J : ℝ) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold pp; omega)
  have hbad := h.bad q i hi
  obtain ⟨g', hg'⟩ : ∃ g', g' = 1 / (J : ℝ) ^ pp d := ⟨_, rfl⟩
  rw [← hg'] at hg6 hbad
  obtain ⟨A, -, hA2, hA3, hA4, hA5⟩ := descentStep (Mink d) S (Hi P J i) (Di k J q i) D (Vi k J q i)
    g' (Real.exp (-Real.exp (J / 6))) t hD.lower Lvl.upper_reg (fun z hz => hz.1)
    (h.box.1.subset hsub) hR hbad ht0 ht1 (by linarith) B
  have hU : Under k J q S i A := fun x hx hv => by
    have e0 : Real.exp (U.v (x : Mink d).t - lev J i) / Phi k J q x = l.cfg.W x := rfl
    by_cases hxH : (x : Mink d) ∈ Hi P J i
    · have h5 := hA4 x hx hxH
      rw [Vi] at h5
      linarith
    · have hg : gap J = ((J : ℝ)⁻¹) ^ 2 := rfl
      by_cases h5 : start U J i < (x : Mink d).t
      · have h6 : ∃ j, P.rad J (lev J i) ≤ |(x : Mink d).x j| := by
          by_contra h7
          push Not at h7
          exact hxH ⟨h5, fun j => (h7 j).trans_le (by linarith)⟩
        obtain ⟨j, hj⟩ := h6
        have h7 := l.W_side hv (i := j) (by linarith)
        rw [e0]; rw [← hg] at h7; linarith
      · have h6 := U.v_strictMono.monotone (not_lt.1 h5)
        rw [v_start] at h6
        have h7 := l.W_bottom (z := x) (by linarith [l.g₁0])
        rw [e0]; rw [← hg] at h7; linarith
  have hA3' := abs_le.1 hA3
  have ht2 : t ≤ D.card * gap J := by
    rw [ht, gap, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hDpos.le
    rw [← inv_pow]
    have : (J : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact pow_le_pow_of_le_one (by positivity) this (by norm_num)
  have hhi : (A.card : ℝ) ≤ 2 * Real.exp (lev J (i + 1)) := by
    rw [exp_lev_succ h2]
    have := mul_le_mul_of_nonneg_right hD.hi (show 0 ≤ 1 / 2 + gap J by linarith)
    linarith
  refine ⟨A, ⟨hA2, ?_, hhi, fun x hx hxH => ?_⟩, hU, hA5.trans (by linarith)⟩
  · rw [exp_lev_succ h2]
    have h5 := mul_le_mul_of_nonneg_right hD.lo (show 0 ≤ 1 / 2 - gap J by linarith)
    have h6 : Real.exp (lev J i) * ((1 / 2 + gap J) * (1 - 4 * (i + 1) * gap J)) ≤
        Real.exp (lev J i) * ((1 - 4 * i * gap J) * (1 / 2 - gap J)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact step_alg (Nat.cast_nonneg i) hgp.le
    push_cast
    linarith
  · obtain ⟨g1, g2⟩ := h.geom (by omega : i + 1 ≤ J / 2) hxH
    have h5 := h.dep_one hA2 hx hhi g1 g2
    have h6 : lev J (i + 1) ≤ lev J i := by rw [lev_succ]; linarith [(log_gap h2).2]
    have h7 := hU x hx (by linarith)
    have h8 : Real.exp (U.v (x : Mink d).t - lev J (i + 1)) / Phi k J q x =
        Real.exp (U.v (x : Mink d).t - lev J i) / Phi k J q x / (1 / 2 + gap J) := by
      rw [Real.exp_sub, Real.exp_sub, exp_lev_succ h2]; field_simp
    rw [h8, div_le_one (by linarith)]; exact h7

/-- **All the steps.** -/
lemma steps (q : Wts d J) {D : Finset S} (hD : Inv k J q S 0 D) (B : Set S) {m : ℕ} (hm : m + 1 ≤ J / 2) :
    ∃ A : Finset S, Inv k J q S (m + 1) A ∧ Under k J q S m A ∧
      massIn D B ≤ massIn A B + (m + 1 : ℕ) * gap J := by
  induction m with
  | zero =>
    obtain ⟨A, h1, h2, h3⟩ := h.step q (by omega : 0 < J / 2) hD B
    exact ⟨A, h1, h2, by simpa using h3⟩
  | succ m ih =>
    obtain ⟨A, h1, -, h3⟩ := ih (by omega)
    obtain ⟨A', h4, h5, h6⟩ := h.step q (by omega : m + 1 < J / 2) h1 B
    exact ⟨A', h4, h5, by push_cast at h3 ⊢; linarith⟩

end Sit

end UniverseBirth
