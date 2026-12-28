/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.PastVolumes

/-!
# Theorem B (1), departure

The columns under the elements of a down-set `D` contain only elements of `D`. One of them alone
shows that `D` is low; and each event is in a bounded number of the columns under elements which are in
distinct cells of mesh `ℓ(J)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

namespace RDep

variable {d : ℕ} (U : Reg d)

/-- The integer level used for the column under an event of level `s`. -/
noncomputable def lev (z : Mink d) : ℕ := ⌊U.v z.t⌋₊ - 1

lemma lev_spec {z : Mink d} (hz : 1 ≤ U.v z.t) :
    (lev U z : ℝ) + 1 ≤ U.v z.t ∧ U.v z.t < lev U z + 2 := by
  have h1 : 1 ≤ ⌊U.v z.t⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have h2 : ((lev U z : ℕ) : ℝ) = ⌊U.v z.t⌋₊ - 1 := by rw [lev, Nat.cast_sub h1, Nat.cast_one]
  rw [h2]
  constructor
  · linarith [Nat.floor_le (show 0 ≤ U.v z.t by linarith)]
  · linarith [Nat.lt_floor_add_one (U.v z.t)]

/-- The column under an event. -/
noncomputable def under (z : Mink d) : Set (Mink d) :=
  column (U.time (lev U z)) (mesh U (lev U z)) fun i => ⌊z.x i / mesh U (lev U z)⌋

/-- The levels from `k₁` on have enough events. -/
structure Rich (S : Set (Mink d)) (k₁ : ℕ) : Prop where
  start : U.v U.η₁ ≤ k₁
  large : ∀ k : ℕ, k₁ ≤ k → Real.exp (9 / 10 * k) ≤ mass U k
  many : ∀ k : ℕ, k₁ ≤ k → ∀ j ∈ cells d (radius U k), ∀ n : ℕ,
    (S ∩ column (U.time k) (mesh U k) j).encard ≤ n → mass U k / 2 < n

lemma ae_rich {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∃ k₁, Rich U (X ω) k₁ := by
  filter_upwards [ae_not_poor U hX] with ω hω
  obtain ⟨k₁, hk⟩ := eventually_atTop.1 (hω.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_mass U)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (U.v U.η₁)))))
  refine ⟨k₁, (hk k₁ le_rfl).2.2, fun k h => (hk k h).2.1, fun k h j hj n hn => ?_⟩
  have h1 : ⌊mass U k / 2⌋₊ < n := by
    by_contra hc
    exact (hk k h).1 ⟨j, hj, hn.trans (by exact_mod_cast not_lt.1 hc)⟩
  exact (Nat.floor_lt (div_nonneg ((Real.exp_pos _).le.trans (hk k h).2.1) zero_le_two)).1 h1

variable {U} {S : Set (Mink d)} {k₁ : ℕ}

open Classical in
/-- **The past of an element of `D`** has at least half of the expected number of events. -/
lemma Rich.le_card (h : Rich U S k₁) {D : Finset S} (hD : IsLowerSet (D : Set S)) {z : S} (hz : z ∈ D)
    (hv : 1 ≤ U.v (z : Mink d).t) (hk : k₁ ≤ lev U z)
    (hx : ‖(z : Mink d).x‖ ≤ (2 * U.v (z : Mink d).t) ^ 4) :
    mass U (lev U z) / 2 ≤ (D.filter fun w : S => (w : Mink d) ∈ under U (z : Mink d)).card := by
  obtain ⟨h1, h2⟩ := lev_spec U hv
  have hm := mesh_pos U (lev U z)
  have hstart : U.v U.η₁ ≤ lev U z := h.start.trans (by exact_mod_cast hk)
  refine (h.many _ hk (fun i => ⌊(z : Mink d).x i / mesh U (lev U z)⌋) (mem_cells hm ?_) _ ?_).le
  · refine le_trans (div_le_div_of_nonneg_right (hx.trans ?_) hm.le) (Nat.le_ceil _)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  · have h3 : S ∩ under U z ⊆ Subtype.val ''
        ((D.filter fun w : S => (w : Mink d) ∈ under U z : Finset S) : Set S) := by
      rintro w ⟨hw, hwc⟩
      refine ⟨⟨w, hw⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, hwc⟩), rfl⟩
      have h4 := elapsed U hstart
      have h5 := sqrt_mul_mesh_le U (lev U z)
      have h6 : U.time (lev U z + 1) ≤ (z : Mink d).t := U.time_le_iff.2 h1
      have h7 : w ≤ (z : Mink d) := column_subset_Iic hm (fun i => rfl) (by linarith) hwc
      exact hD (show (⟨w, hw⟩ : S) ≤ z from h7) hz
    refine (encard_le_encard h3).trans ((encard_image_le _ _).trans ?_)
    rw [encard_coe_eq_coe_finsetCard]

/-- An element of a set of at most `2 e^J` elements has a level at most `(10/9) J + 4`. -/
lemma Rich.lev_le (h : Rich U S k₁) {D : Finset S} (hD : IsLowerSet (D : Set S)) {z : S} (hz : z ∈ D)
    (hv : 1 ≤ U.v (z : Mink d).t) (hk : k₁ ≤ lev U z)
    (hx : ‖(z : Mink d).x‖ ≤ (2 * U.v (z : Mink d).t) ^ 4) {J : ℝ}
    (hJ : (D.card : ℝ) ≤ 2 * Real.exp J) : 9 / 10 * (lev U z : ℝ) ≤ J + 2 := by
  classical
  have h1 := h.le_card hD hz hv hk hx
  have h2 := h.large _ hk
  have h3 : ((D.filter fun w : S => (w : Mink d) ∈ under U (z : Mink d)).card : ℝ) ≤ D.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have h4 : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
  rw [← Real.exp_nat_mul] at h4
  rw [← Real.exp_le_exp, Real.exp_add]
  have h5 : (4 : ℝ) ≤ Real.exp 2 := by convert h4 using 1 <;> norm_num
  nlinarith [Real.exp_pos J]

/-- **The first conclusion**: a down-set of at most `2 e^J` elements is low far from the center. -/
lemma Rich.far (h : Rich U S k₁) {D : Finset S} (hD : IsLowerSet (D : Set S)) {J : ℝ}
    (hJ : (D.card : ℝ) ≤ 2 * Real.exp J) (hJ8 : 8 ≤ J) (hJk : k₁ ≤ J) : U.Far J D := by
  intro z hz hx
  by_contra hc
  push Not at hc
  set r := ‖(z : Mink d).x‖ ^ (1 / 3 : ℝ)
  have hx0 : 0 ≤ ‖(z : Mink d).x‖ := norm_nonneg _
  have hr0 : 0 ≤ r := Real.rpow_nonneg hx0 _
  have hr : r ^ 3 = ‖(z : Mink d).x‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hrJ : 2 * J < r := by
    by_contra h1
    have h2 := pow_le_pow_left₀ hr0 (not_lt.1 h1) 3
    have h3 : (2 * J) ^ 3 ≤ J ^ 4 := by
      have : 0 ≤ J ^ 3 * (J - 8) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    linarith
  have hv : 1 ≤ U.v (z : Mink d).t := by linarith
  obtain ⟨h1, h2⟩ := lev_spec U hv
  have hk : k₁ ≤ lev U z := by
    have : (k₁ : ℝ) ≤ lev U z := by linarith
    exact_mod_cast this
  have hx' : ‖(z : Mink d).x‖ ≤ (2 * U.v (z : Mink d).t) ^ 4 := by
    rw [← hr]
    calc r ^ 3 ≤ (2 * U.v (z : Mink d).t) ^ 3 := pow_le_pow_left₀ hr0 (by linarith) 3
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3 := h.lev_le hD hz hv hk hx' hJ
  linarith

/-! ### The sum -/

variable (U) in
/-- The factor by which `ℓ` can change when the level is multiplied by at most `4`. -/
noncomputable def lam : ℝ := Real.exp (|U.C₀| * Real.log 4)

lemma len_le_lam {a b : ℝ} (ha : U.v U.η₁ ≤ a) (hb : U.v U.η₁ ≤ b) (hab : a ≤ 4 * b) (hba : b ≤ 4 * a) :
    U.len a ≤ lam U * U.len b := by
  have h1 := one_le_start U
  have key : ∀ x y : ℝ, U.v U.η₁ ≤ x → x ≤ y → y ≤ 4 * x →
      |Real.log (U.len y) - Real.log (U.len x)| ≤ |U.C₀| * Real.log 4 := fun x y hx hxy hyx => by
    refine (regular_abs U hx hxy).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [← Real.log_div (by linarith) (by linarith)]
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_iff₀ (by linarith)]; exact hyx
  have h2 : |Real.log (U.len a) - Real.log (U.len b)| ≤ |U.C₀| * Real.log 4 := by
    rcases le_total a b with h | h
    · rw [abs_sub_comm]; exact key a b ha h hba
    · exact key b a hb h hab
  have hl : 0 < lam U := Real.exp_pos _
  rw [← Real.log_le_log_iff (U.len_pos a) (mul_pos hl (U.len_pos b)),
    Real.log_mul hl.ne' (U.len_pos b).ne', lam, Real.log_exp]
  linarith [(abs_le.1 h2).2]

open Classical in
/-- An event is in a bounded number of columns under elements in distinct cells of mesh `L`. -/
lemma card_under_le {F : Finset S} {L : ℝ} (hL : 0 < L) {M : ℕ}
    (hF : ∀ x ∈ F, ∀ y ∈ F, (∀ i, ⌊(x : Mink d).x i / L⌋ = ⌊(y : Mink d).x i / L⌋) → x = y)
    (hm : ∀ x ∈ F, mesh U (lev U x) ≤ M * L) (w : S) :
    (F.filter fun x : S => (w : Mink d) ∈ under U (x : Mink d)).card ≤ (2 * M + 1) ^ d := by
  let T : Finset (Fin d → ℤ) := Fintype.piFinset fun i =>
    Finset.Icc (⌊(w : Mink d).x i / L⌋ - M) (⌊(w : Mink d).x i / L⌋ + M)
  have hT : T.card = (2 * M + 1) ^ d := by
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin d, (Finset.Icc (⌊(w : Mink d).x i / L⌋ - (M : ℤ))
        (⌊(w : Mink d).x i / L⌋ + M)).card = 2 * M + 1 := fun i => by rw [Int.card_Icc]; omega
    simp [this]
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun (x : S) i => ⌊(x : Mink d).x i / L⌋) (fun x hx => ?_)
    fun x hx y hy hxy => hF x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
      fun i => congrFun hxy i
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
  refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
  have h1 := abs_sub_lt_of_cell (mesh_pos U (lev U x)) hx2.2 (fun _ => rfl) i
  have h2 : |(w : Mink d).x i / L - (x : Mink d).x i / L| ≤ M := by
    rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL]
    exact h1.le.trans (hm x hx1)
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  constructor
  · rw [sub_le_iff_le_add, ← Int.floor_add_natCast]
    exact Int.floor_le_floor (by linarith)
  · rw [← Int.floor_add_natCast]
    exact Int.floor_le_floor (by linarith)

variable (U) in
/-- The number of cells that a column can meet, in each direction. -/
noncomputable def width : ℕ := ⌈lam U⌉₊

variable (U) in
/-- The constant of the departure. -/
noncomputable def depC : ℝ := 4 * Real.exp 2 * (lam U * q U) ^ d * (2 * width U + 1) ^ d

lemma depC_pos : 0 < depC U := by
  have h1 : 0 < lam U := Real.exp_pos _
  have h2 := one_pos.trans_le (one_le_q U)
  unfold depC; positivity

/-- **The second conclusion**: the volumes before the elements of `F` add up to `O(e^J)`. -/
lemma Rich.sum_le (h : Rich U S k₁) {D : Finset S} (hD : IsLowerSet (D : Set S)) {J : ℝ}
    (hJ : (D.card : ℝ) ≤ 2 * Real.exp J) (hJ8 : 8 ≤ J) (hJk : 4 * k₁ ≤ J) {F : Finset S} (hFD : F ⊆ D)
    (hF1 : ∀ x ∈ F, ‖(x : Mink d).x‖ ≤ J ^ 4 ∧ J / 2 ≤ U.v (x : Mink d).t)
    (hF2 : ∀ x ∈ F, ∀ y ∈ F,
      (∀ i, ⌊(x : Mink d).x i / U.len J⌋ = ⌊(y : Mink d).x i / U.len J⌋) → x = y) :
    ∑ x ∈ F, Real.exp (U.v (x : Mink d).t) * U.len J ^ d ≤ depC U * Real.exp J := by
  classical
  have hk0 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
  have hq := one_pos.trans_le (one_le_q U)
  have hlam : 0 < lam U := Real.exp_pos _
  have hL := U.len_pos J
  have hJs : U.v U.η₁ ≤ J := h.start.trans (by linarith)
  -- the levels
  have hlev : ∀ x ∈ F, 1 ≤ U.v (x : Mink d).t ∧ k₁ ≤ lev U x ∧ J ≤ 4 * (lev U x : ℝ) ∧
      (lev U x : ℝ) ≤ 4 * J ∧ ‖(x : Mink d).x‖ ≤ (2 * U.v (x : Mink d).t) ^ 4 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hF1 x hx
    have hv : 1 ≤ U.v (x : Mink d).t := by linarith
    obtain ⟨h3, h4⟩ := lev_spec U hv
    have h5 : J ≤ 4 * (lev U x : ℝ) := by linarith
    have h6 : k₁ ≤ lev U x := by
      have : (k₁ : ℝ) ≤ lev U x := by linarith
      exact_mod_cast this
    have h7 := h1.trans (pow_le_pow_left₀ (by linarith)
      (show J ≤ 2 * U.v (x : Mink d).t by linarith) 4)
    have h8 := h.lev_le hD (hFD hx) hv h6 h7 hJ
    exact ⟨hv, h6, h5, by linarith, h7⟩
  -- one element
  have h1 : ∀ x ∈ F, Real.exp (U.v (x : Mink d).t) * U.len J ^ d ≤ 2 * Real.exp 2 * (lam U * q U) ^ d *
      (D.filter fun w : S => (w : Mink d) ∈ under U (x : Mink d)).card := by
    intro x hx
    obtain ⟨hv, h2, h3, h4, h5⟩ := hlev x hx
    have h6 := h.le_card hD (hFD hx) hv h2 h5
    have hs : U.v U.η₁ ≤ lev U x := h.start.trans (by exact_mod_cast h2)
    have h7 := len_le_lam hJs hs h3 h4
    have h8 : U.len J ≤ lam U * q U * mesh U (lev U x) := by
      rw [mesh, mul_assoc, mul_div_cancel₀ _ hq.ne']; exact h7
    have h9 : Real.exp (U.v (x : Mink d).t) ≤ Real.exp 2 * Real.exp (lev U x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(lev_spec U hv).2])
    calc _ ≤ Real.exp 2 * Real.exp (lev U x) * (lam U * q U * mesh U (lev U x)) ^ d :=
          mul_le_mul h9 (pow_le_pow_left₀ hL.le h8 d) (by positivity) (by positivity)
      _ = 2 * Real.exp 2 * (lam U * q U) ^ d * (mass U (lev U x) / 2) := by
          rw [mul_pow _ (mesh U _), mass]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  -- each event is counted a bounded number of times
  have h2 : ∑ x ∈ F, (D.filter fun w : S => (w : Mink d) ∈ under U (x : Mink d)).card
      ≤ D.card * (2 * width U + 1) ^ d := by
    have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := D)
      (fun x w : S => (w : Mink d) ∈ under U x)
    refine (le_of_eq h3).trans ((Finset.sum_le_card_nsmul _ _ _ fun w _ => ?_).trans_eq
      (smul_eq_mul _ _))
    refine card_under_le hL hF2 (fun x hx => ?_) w
    obtain ⟨hv, h2, h3, h4, h5⟩ := hlev x hx
    have hs : U.v U.η₁ ≤ lev U x := h.start.trans (by exact_mod_cast h2)
    refine (mesh_le U _).trans ((len_le_lam hs hJs h4 h3).trans ?_)
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  have h3 : (∑ x ∈ F, ((D.filter fun w : S => (w : Mink d) ∈ under U (x : Mink d)).card : ℝ))
      ≤ D.card * (2 * width U + 1) ^ d := by exact_mod_cast h2
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  calc _ ≤ 2 * Real.exp 2 * (lam U * q U) ^ d * (2 * Real.exp J * (2 * width U + 1) ^ d) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hJ (by positivity)))
          (by positivity)
    _ = _ := by rw [depC]; ring

/-- **Departure.** -/
theorem regDeparture (d : ℕ) : RegDeparture.{u} d := by
  intro _ U
  refine ⟨depC U, depC_pos, fun Ω _ Pr _ X hX => ?_⟩
  filter_upwards [ae_rich U hX] with ω hω
  obtain ⟨k₁, h⟩ := hω
  have hk0 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
  refine ⟨max 8 (4 * k₁), fun J hJ D hD hc => ?_⟩
  have h1 := (le_max_left _ _).trans hJ
  have h2 := (le_max_right _ _).trans hJ
  exact ⟨h.far hD hc h1 (by linarith), fun F hF hF1 hF2 => h.sum_le hD hc h1 h2 hF hF1 hF2⟩

end RDep

end UniverseBirth
