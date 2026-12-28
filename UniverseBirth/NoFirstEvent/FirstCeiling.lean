/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Descent

/-!
# The first ceiling, and what the last one gives
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {U : Uni d} {P : Par U}

/-- The cell of an event. -/
noncomputable def cellOf (z : Mink d) : Fin d → ℤ := fun i => ⌊z.x i⌋

/-- The total weight. -/
noncomputable def Cw (P : Par U) (C : ℝ) : ℝ := (1 + Real.exp (P.c₂ + 1)) * (2 * C)

lemma phi_nonneg_parts {k : KPar P} {J : ℕ} (hJ : 2 ≤ J) (hB : Big P J) (q : Wts d J) {z : Mink d}
    (hz : U.v z.t < J + P.c₂ + 1) :
    (kpart k J q).f (U.v z.t) z.x ≤ Phi k J q z := by
  have l := lvl k hJ hB q (Nat.zero_le _)
  rw [Phi, P.jet_f]
  have h1 := l.walls_nonneg (U.v z.t) z.x
  have h2 := mul_pos (inv_pos.2 l.J0) (Real.exp_pos ((J : ℝ)⁻¹ * (J - U.v z.t)))
  linarith

namespace Sit

variable {k : KPar P} {C L₀ : ℝ} {J : ℕ} {S : Set (Mink d)} (h : Sit k C L₀ J S)
include h

lemma cell_mem {z : Mink d} (hz : z ∈ Hi P J 0) (hv : U.v z.t ≤ J + P.c₂) : cellOf z ∈ cells d J := by
  have l := lvl k h.two_le h.big (fun _ => 0) (Nat.zero_le _)
  have h1 := l.reg_sub hz (e := 0) (by rw [add_zero, lev_zero]; exact hv) (by norm_num)
  have h2 := l.rad'_le.1
  have hJ := h.Jr
  rw [cells, Finset.mem_Icc]
  have h3 : ∀ i, -(4 * (J : ℝ) ^ 2) ≤ ((⌊z.x i⌋ : ℤ) : ℝ) ∧ ((⌊z.x i⌋ : ℤ) : ℝ) ≤ 4 * (J : ℝ) ^ 2 := fun i => by
    have h4 := abs_le.1 ((h1.2.2 i).trans h2)
    have h5 := Int.floor_le (z.x i)
    have h6 := Int.lt_floor_add_one (z.x i)
    constructor <;> nlinarith
  exact ⟨fun i => by exact_mod_cast (h3 i).1, fun i => by exact_mod_cast (h3 i).2⟩

/-- **The first ceiling.** -/
lemma start_inv (hnum : (k.A + 8 * (U.g₀⁻¹) ^ 2 * (2 * P.c₂ + 2 + Real.log J) + d) ^ k.a ≤ (J : ℝ) ^ (k.b / 2))
    {D : Finset S} (hD : IsLowerSet (D : Set S)) (h1 : Real.exp J ≤ D.card)
    (h2 : (D.card : ℝ) ≤ 2 * Real.exp J) :
    ∃ q : Wts d J, Inv k J q S 0 D ∧ ∑ j, ((q j : ℕ) : ℝ) / J ≤ Cw P C := by
  classical
  have hJ := h.Jr
  have hJ0 : (0 : ℝ) < J := by linarith
  have hc := P.hc
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (J : ℝ)⁻¹ * Real.exp (-(P.c₂ + 1)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have h2' : (D.card : ℝ) ≤ 2 * Real.exp (lev J 0) := by rw [lev_zero]; exact h2
  have hv : ∀ x ∈ D, (x : Mink d) ∈ Hi P J 0 → U.v (x : Mink d).t ≤ J + P.c₂ := fun x hx hxH => by
    obtain ⟨g1, g2⟩ := h.geom (Nat.zero_le _) hxH
    have := h.dep_one hD hx h2' g1 g2
    rwa [lev_zero] at this
  let D₁ : Finset S := D.filter fun x : S => (x : Mink d) ∈ Hi P J 0 ∧ κ < Real.exp (U.v (x : Mink d).t - J)
  let I : Finset (Fin d → ℤ) := D₁.image fun x : S => cellOf (x : Mink d)
  have hmax : ∀ c, ∃ x : S, c ∈ I → x ∈ D₁ ∧ cellOf (x : Mink d) = c ∧
      ∀ y ∈ D₁, cellOf (y : Mink d) = c → U.v (y : Mink d).t ≤ U.v (x : Mink d).t := fun c => by
    by_cases hcI : c ∈ I
    · obtain ⟨x₀, hx₀, hx₀c⟩ := Finset.mem_image.1 hcI
      obtain ⟨x, hx, hxm⟩ := Finset.exists_max_image (D₁.filter fun x : S => cellOf (x : Mink d) = c)
        (fun x : S => U.v (x : Mink d).t) ⟨x₀, Finset.mem_filter.2 ⟨hx₀, hx₀c⟩⟩
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact ⟨x, fun _ => ⟨hx1, hx2, fun y hy hyc => hxm y (Finset.mem_filter.2 ⟨hy, hyc⟩)⟩⟩
    · have : Nonempty S := by
        have : 0 < D.card := by exact_mod_cast (Real.exp_pos (J : ℝ)).trans_le h1
        obtain ⟨x, _⟩ := Finset.card_pos.1 this
        exact ⟨x⟩
      exact ⟨this.some, fun h => absurd h hcI⟩
  choose f hf using hmax
  have hD₁ : ∀ x ∈ D₁, x ∈ D ∧ (x : Mink d) ∈ Hi P J 0 ∧ κ < Real.exp (U.v (x : Mink d).t - J) := fun x hx => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hx; exact ⟨a, b.1, b.2⟩
  have hexpc : Real.exp P.c₂ ≤ J / 4 := by
    have := h.big.expJ
    have : Real.exp P.c₂ ≤ Real.exp (U.g₁ + 2 * P.c₂ + 2) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 < U.g₁ := U.g₀_pos.trans_le ((U.g_ge 0).trans (U.g_le 0))
      linarith
    linarith
  have hq : ∀ c, (if c ∈ I then ⌈(J : ℝ) * Real.exp (U.v (f c : Mink d).t - J)⌉₊ else 0) < J ^ 2 + 1 := fun c => by
    split_ifs with hcI
    · obtain ⟨a1, a2, _⟩ := hD₁ _ (hf c hcI).1
      refine Nat.lt_succ_of_le (Nat.ceil_le.2 ?_)
      have h3 : Real.exp (U.v (f c : Mink d).t - J) ≤ Real.exp P.c₂ := Real.exp_le_exp.2 (by linarith [hv _ a1 a2])
      push_cast
      calc (J : ℝ) * Real.exp (U.v (f c : Mink d).t - J) ≤ J * J := by gcongr; linarith
        _ = _ := by ring
    · positivity
  let q : Wts d J := fun j => ⟨_, hq (j : Fin d → ℤ)⟩
  have hqv : ∀ j : cells d J, (q j : ℕ) = if (j : Fin d → ℤ) ∈ I then
      ⌈(J : ℝ) * Real.exp (U.v (f j : Mink d).t - J)⌉₊ else 0 := fun j => rfl
  refine ⟨q, ⟨hD, ?_, h2', fun x hx hxH => ?_⟩, ?_⟩
  · rw [lev_zero]; simpa using h1
  · have hvx := hv x hx hxH
    have hvV : U.v (x : Mink d).t < J + P.c₂ + 1 := by linarith
    have l := lvl k h.two_le h.big q (Nat.zero_le _)
    have hP : κ ≤ Phi k J q x := by rw [hκ]; exact l.f_low hvV _
    rw [lev_zero, div_le_one (hκ0.trans_le hP)]
    by_cases hx1 : Real.exp (U.v (x : Mink d).t - J) ≤ κ
    · exact hx1.trans hP
    push Not at hx1
    have hxD : x ∈ D₁ := Finset.mem_filter.2 ⟨hx, hxH, hx1⟩
    have hcI : cellOf (x : Mink d) ∈ I := Finset.mem_image_of_mem _ hxD
    have hcc := h.cell_mem hxH hvx
    refine le_trans ?_ (phi_nonneg_parts h.two_le h.big q hvV)
    have hM : 0 ≤ 8 * (U.g₀⁻¹) ^ 2 := by positivity
    rw [kpart_f]
    have h3 := Finset.single_le_sum (f := fun j : cells d J => (J : ℝ) ^ (k.b / 2) * ((q j : ℕ) : ℝ) / J *
      (Jet.ker k.a k.b k.A (8 * (U.g₀⁻¹) ^ 2) ((U.g₁⁻¹) ^ 2) (J + P.c₂ + 1) (ctr j)).f (U.v (x : Mink d).t) (x : Mink d).x)
      (fun j _ => mul_nonneg (coef_nonneg k q j) ((k.good _ _).f_nonneg _ hvV _)) (Finset.mem_univ ⟨_, hcc⟩)
    refine le_trans ?_ h3
    simp only [hqv, ite_eq_left hcI]
    obtain ⟨f1, f2, f3⟩ := hf _ hcI
    have h4 := f3 x hxD rfl
    have h5 : Real.exp (U.v (x : Mink d).t - J) ≤
        ((⌈(J : ℝ) * Real.exp (U.v (f (cellOf (x : Mink d)) : Mink d).t - J)⌉₊ : ℕ) : ℝ) / J := by
      rw [le_div_iff₀ hJ0, mul_comm]
      refine le_trans ?_ (Nat.le_ceil _)
      gcongr
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = k.A + 8 * (U.g₀⁻¹) ^ 2 * (2 * P.c₂ + 2 + Real.log J) + d := ⟨_, rfl⟩
    have hτ0 : 0 < τ := by
      have := l.log0; have := k.A1
      have : 0 ≤ 8 * (U.g₀⁻¹) ^ 2 * (2 * P.c₂ + 2 + Real.log J) := mul_nonneg hM (by linarith)
      rw [hτ]; positivity
    have h6 : ‖(x : Mink d).x - ctr (cellOf (x : Mink d))‖ ^ 2 ≤ d := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have : ∀ i ∈ Finset.univ, ((x : Mink d).x - ctr (cellOf (x : Mink d))) i ^ 2 ≤ (1 : ℝ) := fun i _ => by
        change ((x : Mink d).x i - ((⌊(x : Mink d).x i⌋ : ℤ) : ℝ)) ^ 2 ≤ 1
        have h7 := Int.floor_le ((x : Mink d).x i)
        have h8 := Int.lt_floor_add_one ((x : Mink d).x i)
        nlinarith
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
      simp
    have h7 : (J : ℝ) + P.c₂ + 1 - U.v (x : Mink d).t ≤ 2 * P.c₂ + 2 + Real.log J := by
      have h8 : κ = Real.exp (-Real.log J - (P.c₂ + 1)) := by
        rw [hκ, sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log J), Real.exp_log hJ0]
      rw [h8] at hx1
      have := Real.exp_lt_exp.1 hx1; linarith
    have h8 := ker_ge k (x : Mink d).x (ctr (cellOf (x : Mink d))) (c := (U.g₁⁻¹) ^ 2) hM hvV.le (τ := τ) (by
      rw [hτ]; have := mul_le_mul_of_nonneg_left h7 hM; linarith)
    have h9 : 1 ≤ (J : ℝ) ^ (k.b / 2) * τ ^ (-k.a) := by
      rw [Real.rpow_neg hτ0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hτ0 _), hτ]
      exact hnum
    obtain ⟨w, hw⟩ : ∃ w, w = ((⌈(J : ℝ) * Real.exp (U.v (f (cellOf (x : Mink d)) : Mink d).t - J)⌉₊ : ℕ) : ℝ) / J :=
      ⟨_, rfl⟩
    rw [← hw] at h5
    have hw0 : 0 ≤ w := (Real.exp_pos _).le.trans h5
    rw [mul_div_assoc, ← hw]
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ (J : ℝ) ^ (k.b / 2) * w by positivity)
    refine le_trans ?_ h10
    have h11 := mul_le_mul_of_nonneg_left h9 hw0
    linarith
  · -- the total weight
    have h3 : ∀ j : cells d J, ((q j : ℕ) : ℝ) / J ≤ if (j : Fin d → ℤ) ∈ I then
        (1 + Real.exp (P.c₂ + 1)) * Real.exp (U.v (f j : Mink d).t - J) else 0 := fun j => by
      rw [hqv]
      split_ifs with hcI
      · obtain ⟨-, -, a3⟩ := hD₁ _ (hf j hcI).1
        rw [div_le_iff₀ hJ0]
        refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
        have h4 : 1 ≤ J * (Real.exp (P.c₂ + 1) * Real.exp (U.v (f j : Mink d).t - J)) := by
          have h5 := mul_le_mul_of_nonneg_left a3.le (show 0 ≤ J * Real.exp (P.c₂ + 1) by positivity)
          have h6 : J * Real.exp (P.c₂ + 1) * κ = 1 := by
            rw [hκ, Real.exp_neg]; field_simp
          rw [h6] at h5; linarith
        linarith
      · simp
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    rw [Finset.sum_coe_sort (cells d J) fun c => if c ∈ I then
        (1 + Real.exp (P.c₂ + 1)) * Real.exp (U.v (f c : Mink d).t - J) else 0, ← Finset.sum_filter]
    have h4 : (cells d J).filter (· ∈ I) ⊆ I := fun c hc => (Finset.mem_filter.1 hc).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg h4 fun c _ _ => by positivity).trans ?_
    have hinj : Set.InjOn f (I : Set (Fin d → ℤ)) := fun c hc c' hc' hcc => by
      rw [← (hf c hc).2.1, ← (hf c' hc').2.1, hcc]
    have h5 := h.dep D hD (I.image f) (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact (hD₁ _ (hf c hc).1).1) (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨g1, g2⟩ := h.geom (Nat.zero_le _) (hD₁ _ (hf c hc).1).2.1
      exact ⟨h.num0.trans g1, g2⟩) (fun x hx y hy hxy => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hy
      have : c = c' := by rw [← (hf c hc).2.1, ← (hf c' hc').2.1]; exact funext hxy
      rw [this])
    rw [Finset.sum_image hinj] at h5
    rw [← Finset.mul_sum, Cw]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 : ∑ c ∈ I, Real.exp (U.v (f c : Mink d).t - J) = (∑ c ∈ I, Real.exp (U.v (f c : Mink d).t)) * (Real.exp J)⁻¹ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by rw [Real.exp_sub, div_eq_mul_inv]
    rw [h6, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_left h2 h.C_pos.le
    linarith

end Sit

end UniverseBirth
