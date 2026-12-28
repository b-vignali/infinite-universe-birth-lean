/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Outline

/-!
# Theorem A: departure

Space is cut into unit cells. Up to an integer time `k`, the column over a cell has the volume
`e^{v k}`, so it rarely has less than half of that number of events. The number of cells concerned
at the level `k` is polynomial in `k`, and Borel–Cantelli applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {d : ℕ}

/-- The unit cell of space with the corner `j`. -/
def depCell (j : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, ⌊y i⌋ = j i}

/-- The column over a unit cell, up to the time `s`. -/
def depColumn (s : ℝ) (j : Fin d → ℤ) : Set (Mink d) := {z | z.t ≤ s ∧ z.x ∈ depCell j}

lemma depCell_eq (j : Fin d → ℤ) : depCell j =
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (univ.pi fun i => Ico (j i : ℝ) (j i + 1)) := by
  ext y
  simp only [mem_preimage, mem_univ_pi, mem_Ico]
  exact forall_congr' fun i => Int.floor_eq_iff

lemma measurableSet_depCell (j : Fin d → ℤ) : MeasurableSet (depCell j) := by
  rw [depCell_eq]
  exact (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi fun i => measurableSet_Ico)

lemma volume_depCell (j : Fin d → ℤ) : volume (depCell j) = 1 := by
  rw [depCell_eq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).measure_preimage_equiv, Real.volume_pi_Ico]
  simp

lemma measurableSet_depColumn (s : ℝ) (j : Fin d → ℤ) : MeasurableSet (depColumn s j) :=
  (Mink.continuous_t.measurable measurableSet_Iic).inter
    (Mink.continuous_x.measurable (measurableSet_depCell j))

lemma norm_sub_le_of_depCell {j : Fin d → ℤ} {y z : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ depCell j) (hz : z ∈ depCell j) : ‖y - z‖ ≤ √d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(y - z) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |y i - z i| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor ((hy i).trans (hz i).symm)
        change ‖y i - z i‖ ^ 2 ≤ 1
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (y i - z i)]
    _ = d := by simp

lemma depColumn_subset_Iic {j : Fin d → ℤ} {s : ℝ} {z : Mink d} (hz : z.x ∈ depCell j)
    (hs : s ≤ z.t - √d) : depColumn s j ⊆ Iic z := by
  rintro w ⟨h1, h2⟩
  change ‖z.x - w.x‖ ≤ z.t - w.t
  have := norm_sub_le_of_depCell hz h2
  linarith

namespace Uni

variable (U : Uni d)

lemma dep_v_sub_le {t t' : ℝ} (h : t ≤ t') : U.v t' - U.v t ≤ U.g₁ * (t' - t) :=
  image_sub_le_mul_sub_of_deriv_le (fun x => (U.deriv_v x).differentiableAt)
    (fun x => (U.deriv_v x).deriv ▸ U.g_le x) h

lemma dep_le_v_sub {t t' : ℝ} (h : t ≤ t') : U.g₀ * (t' - t) ≤ U.v t' - U.v t :=
  mul_sub_le_image_sub_of_le_deriv (fun x => (U.deriv_v x).differentiableAt)
    (fun x => (U.deriv_v x).deriv ▸ U.g_ge x) h

lemma dep_strictMono_v : StrictMono U.v := fun t t' h => by
  have := U.dep_le_v_sub h.le
  have := mul_pos U.g₀_pos (sub_pos.2 h)
  linarith

lemma dep_g₁_pos : 0 < U.g₁ := U.g₀_pos.trans_le ((U.g_ge 0).trans (U.g_le 0))

lemma measure_depColumn {s : ℝ} (hs : U.η₁ ≤ s) (j : Fin d → ℤ) :
    U.μ (depColumn s j) = ENNReal.ofReal (Real.exp (U.v s)) := by
  have := U.vol s hs _ (measurableSet_depCell j)
  rwa [volume_depCell, mul_one] at this

/-- The cells at distance at most `(B (k + 1)) ^ 4`. -/
def depCells (d B k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(((B * (k + 1)) ^ 4 : ℕ) : ℤ)) ((B * (k + 1)) ^ 4 : ℕ)

lemma card_depCells_le {B : ℕ} (hB : 1 ≤ B) (k : ℕ) :
    ((depCells d B k).card : ℝ) ≤ (3 * (B : ℝ) ^ 4) ^ d * ((k + 1 : ℕ) : ℝ) ^ (4 * d) := by
  have h1 : (depCells d B k).card ≤ (3 * (B * (k + 1)) ^ 4) ^ d := by
    rw [depCells, Fintype.card_piFinset_const, Int.card_Icc]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ (B * (k + 1)) ^ 4 := Nat.one_le_pow _ _ (by positivity)
    omega
  calc ((depCells d B k).card : ℝ) ≤ ((3 * (B * (k + 1)) ^ 4) ^ d : ℕ) := by exact_mod_cast h1
    _ = _ := by push_cast; rw [pow_mul, ← mul_pow]; ring

/-- Some column at the level `k` has at most half of the expected number of events. -/
def depPoor {Ω : Type*} (X : Ω → Set (Mink d)) (B k : ℕ) : Set Ω :=
  {ω | U.η₁ ≤ k ∧ ∃ j ∈ depCells d B k, (X ω ∩ depColumn k j).encard ≤ ⌊Real.exp (U.v k) / 2⌋₊}

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (Mink d)}

lemma prob_depPoor (hX : IsPoissonProcess U.μ Pr X) {B : ℕ} (hB : 1 ≤ B) (k : ℕ) :
    Pr (U.depPoor X B k) ≤ ENNReal.ofReal ((3 * (B : ℝ) ^ 4) ^ d * ((k + 1 : ℕ) : ℝ) ^ (4 * d) *
      Real.exp (-(Real.exp (U.v 0) * U.g₀ / 8 * k))) := by
  by_cases hk : U.η₁ ≤ k
  swap
  · have : U.depPoor X B k = ∅ := eq_empty_of_forall_notMem fun ω h => hk h.1
    rw [this, measure_empty]; exact zero_le
  have h1 : U.depPoor X B k ⊆ ⋃ j ∈ depCells d B k,
      {ω | (X ω ∩ depColumn k j).encard ≤ ⌊Real.exp (U.v k) / 2⌋₊} := by
    rintro ω ⟨-, j, hj, h⟩
    exact mem_iUnion₂.2 ⟨j, hj, h⟩
  have h2 : ∀ j ∈ depCells d B k, Pr {ω | (X ω ∩ depColumn k j).encard ≤ ⌊Real.exp (U.v k) / 2⌋₊}
      ≤ ENNReal.ofReal (Real.exp (-(Real.exp (U.v 0) * U.g₀ / 8 * k))) := by
    intro j _
    have h3 := U.measure_depColumn hk j
    have h4 : (U.μ (depColumn (k : ℝ) j)).toReal = Real.exp (U.v k) := by
      rw [h3, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    refine (prob_few hX (measurableSet_depColumn _ j) (h3 ▸ ENNReal.ofReal_lt_top) ?_).trans ?_
    · rw [h4]
      have := Nat.floor_le (show 0 ≤ Real.exp (U.v k) / 2 by positivity)
      linarith
    · rw [h4]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h5 := U.dep_le_v_sub (Nat.cast_nonneg (α := ℝ) k)
      have h6 : Real.exp (U.v 0) * (U.g₀ * k) ≤ Real.exp (U.v k) := by
        calc _ ≤ Real.exp (U.v 0) * Real.exp (U.g₀ * k) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              linarith [Real.add_one_le_exp (U.g₀ * k)]
          _ = Real.exp (U.v 0 + U.g₀ * k) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      linarith
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum h2).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (card_depCells_le hB k) (Real.exp_pos _).le)

lemma ae_not_depPoor (hX : IsPoissonProcess U.μ Pr X) {B : ℕ} (hB : 1 ≤ B) :
    ∀ᵐ ω ∂Pr, ∀ᶠ k in atTop, ω ∉ U.depPoor X B k := by
  refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (tsum_le_tsum (U.prob_depPoor hX hB)))
  set r := Real.exp (U.v 0) * U.g₀ / 8
  have hr : 0 < r := by have := U.g₀_pos; positivity
  have h1 := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul (4 * d) hr)
  refine Summable.tsum_ofReal_ne_top ?_
  refine (h1.mul_left ((3 * (B : ℝ) ^ 4) ^ d * Real.exp r)).congr fun k => ?_
  have h2 : Real.exp (-(r * k)) = Real.exp r * Real.exp (-r * ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [h2]; ring

/-- The cell of a point at bounded distance is among the cells considered. -/
lemma floor_mem_depCells {B k : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (h : ‖y‖ ≤ ((B : ℝ) * (k + 1)) ^ 4) : (fun i => ⌊y i⌋) ∈ depCells d B k := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 : |y i| ≤ (((B * (k + 1)) ^ 4 : ℕ) : ℝ) := by
    push_cast; exact (PiLp.norm_apply_le y i).trans h
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  refine ⟨Int.le_floor.2 (by push_cast at h2 ⊢; exact h2), ?_⟩
  have := (Int.floor_le (y i)).trans h3
  exact_mod_cast this

end Uni

/-- The columns under the elements of `F` are disjoint and contained in `D`. -/
lemma dep_sum_le_card {Y : Set (Mink d)} (D F : Finset Y) (hD : IsLowerSet (D : Set Y))
    (hF : ∀ x ∈ F, ∀ y ∈ F, (∀ i, ⌊(x : Mink d).x i⌋ = ⌊(y : Mink d).x i⌋) → x = y)
    (hFD : F ⊆ D) (s w : Y → ℝ) (hs : ∀ x ∈ F, s x ≤ (x : Mink d).t - √d)
    (hw : ∀ x ∈ F, ∀ n : ℕ, (Y ∩ depColumn (s x) fun i => ⌊(x : Mink d).x i⌋).encard ≤ n → w x ≤ n) :
    ∑ x ∈ F, w x ≤ D.card := by
  classical
  let G : Y → Finset Y := fun x =>
    D.filter fun y => (y : Mink d) ∈ depColumn (s x) fun i => ⌊(x : Mink d).x i⌋
  have h1 : ∀ x ∈ F, w x ≤ (G x).card := by
    intro x hx
    refine hw x hx _ ?_
    have h2 : (Y ∩ depColumn (s x) fun i => ⌊(x : Mink d).x i⌋) ⊆ Subtype.val '' (G x : Set Y) := by
      rintro y ⟨hy, hyc⟩
      refine ⟨⟨y, hy⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, hyc⟩), rfl⟩
      have h3 : y ≤ (x : Mink d) := depColumn_subset_Iic (fun i => rfl) (hs x hx) hyc
      exact hD (show (⟨y, hy⟩ : Y) ≤ x from h3) (hFD hx)
    refine (encard_le_encard h2).trans ((encard_image_le _ _).trans ?_)
    rw [encard_coe_eq_coe_finsetCard]
  have h2 : (F.biUnion G).card = ∑ x ∈ F, (G x).card := by
    refine Finset.card_biUnion fun x hx y hy hxy => Finset.disjoint_left.2 fun z hz hz' => hxy ?_
    exact hF x hx y hy fun i =>
      ((Finset.mem_filter.1 hz).2.2 i).symm.trans ((Finset.mem_filter.1 hz').2.2 i)
  calc ∑ x ∈ F, w x ≤ ∑ x ∈ F, ((G x).card : ℝ) := Finset.sum_le_sum h1
    _ = ((F.biUnion G).card : ℝ) := by rw [h2]; push_cast; rfl
    _ ≤ D.card := by
      exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.2 fun x _ => Finset.filter_subset _ _)

/-- **Departure.** -/
theorem departure (d : ℕ) : Departure.{u} d := by
  intro U
  refine ⟨2 * Real.exp (U.g₁ * (√d + 1)), by positivity, fun Ω _ Pr _ X hX => ?_⟩
  have hg := U.dep_g₁_pos
  obtain ⟨B, hB⟩ := exists_nat_ge (|U.v 0| + U.g₁ * (√d + 1) + 1)
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ B := by nlinarith [abs_nonneg (U.v 0), mul_nonneg hg.le hsd]
    exact_mod_cast this
  filter_upwards [U.ae_not_depPoor hX hB1] with ω hω
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hω
  let k₂ := max k₁ ⌈U.η₁⌉₊
  refine ⟨max 0 (U.v (k₂ + √d)), fun D hD F hFD hF hinj => ?_⟩
  let k : X ω → ℕ := fun x => ⌊(x : Mink d).t - √d⌋₊
  have hk : ∀ x ∈ F, k₂ ≤ k x ∧ (k x : ℝ) ≤ (x : Mink d).t - √d ∧
      (x : Mink d).t - √d < k x + 1 := by
    intro x hx
    have h1 := U.dep_strictMono_v.le_iff_le.1 ((le_max_right _ _).trans (hF x hx).1)
    have h2 : (k₂ : ℝ) ≤ (x : Mink d).t - √d := by linarith
    exact ⟨Nat.le_floor h2, Nat.floor_le ((Nat.cast_nonneg _).trans h2), Nat.lt_floor_add_one _⟩
  have key := dep_sum_le_card D F hD hinj hFD (fun x => k x)
    (fun x => Real.exp (U.v (x : Mink d).t) / (2 * Real.exp (U.g₁ * (√d + 1))))
    (fun x hx => (hk x hx).2.1) (fun x hx n hn => ?_)
  · rw [← Finset.sum_div, div_le_iff₀ (by positivity)] at key
    linarith
  obtain ⟨h1, h2, h3⟩ := hk x hx
  have hv : U.v (x : Mink d).t ≤ U.v (k x) + U.g₁ * (√d + 1) := by
    have h4 := U.dep_v_sub_le (show (k x : ℝ) ≤ (x : Mink d).t by linarith)
    have h5 : U.g₁ * ((x : Mink d).t - k x) ≤ U.g₁ * (√d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hg.le
    linarith
  have hcell : (fun i => ⌊(x : Mink d).x i⌋) ∈ Uni.depCells d B (k x) := by
    refine Uni.floor_mem_depCells ((hF x hx).2.trans ?_)
    refine pow_le_pow_left₀ ((le_max_left _ _).trans (hF x hx).1) ?_ 4
    have h4 := U.dep_v_sub_le (Nat.cast_nonneg (α := ℝ) (k x))
    have h5 : (0 : ℝ) ≤ k x := Nat.cast_nonneg _
    have h6 := le_abs_self (U.v 0)
    have h7 : U.g₁ ≤ B := by nlinarith [abs_nonneg (U.v 0), mul_nonneg hg.le hsd]
    have h8 := mul_le_mul_of_nonneg_right h7 h5
    linarith
  have hη : U.η₁ ≤ k x := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right k₁ ⌈U.η₁⌉₊).trans h1)
  have h4 := hk₁ (k x) ((le_max_left _ _).trans h1)
  have h5 : ⌊Real.exp (U.v (k x)) / 2⌋₊ < n := by
    by_contra h
    exact h4 ⟨hη, _, hcell, hn.trans (by exact_mod_cast not_lt.1 h)⟩
  have h6 : Real.exp (U.v (k x)) / 2 < n := (Nat.floor_lt (by positivity)).1 h5
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (U.v (x : Mink d).t) ≤ Real.exp (U.v (k x)) * Real.exp (U.g₁ * (√d + 1)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 hv
    _ ≤ n * 2 * Real.exp (U.g₁ * (√d + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by ring

end UniverseBirth
