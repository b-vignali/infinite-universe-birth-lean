/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.LowCeilingGeometry

/-!
# Counting under a low ceiling: averaging over translations
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Classical

/-- **Counting in the future of the places.** Same as `counting_bad`, but only the elements above
one of the places are counted. -/
lemma counting_above {M : Type*} [PartialOrder M] {S : Set M} {ι : Type*} (Y : Finset ι)
    (C B : ι → Set M) {K : ℕ} (hK : 0 < K) {ε : ℝ} (h : ∀ y ∈ Y, Bad S (C y) (B y) K ε)
    (hB : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → Disjoint (B y) (B z)) :
    ∃ V : Finset M, (∀ x ∈ V, x ∈ S ∧ (∃ y ∈ Y, x ∈ C y) ∧ ∃ y ∈ Y, ∃ p ∈ B y, p ≤ x) ∧
      ε * K * Y.card ≤ V.card := by
  have h' : ∀ y, ∃ D : Finset M, y ∈ Y → (D : Set M) ⊆ S ∩ C y ∧
      (∀ x ∈ D, ∀ z ∈ S, z ≤ x → z ∈ D) ∧ D.card = K ∧ ε < massIn D (B y) := fun y => by
    by_cases hy : y ∈ Y
    · obtain ⟨D, hD⟩ := h y hy; exact ⟨D, fun _ => hD⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose D hD using h'
  let i : S ↪o M := OrderEmbedding.subtype _
  let D₁ : ι → Finset S := fun y => (D y).subtype (· ∈ S)
  have hD₁ : ∀ y ∈ Y, (D₁ y).map i.toEmbedding = D y := fun y hy =>
    Finset.subtype_map_of_mem fun x hx => ((hD y hy).1 hx).1
  have hc : ∀ y ∈ Y, (D₁ y).card = K := fun y hy => by
    rw [← (hD y hy).2.2.1, ← hD₁ y hy, Finset.card_map]
  have hl : ∀ y ∈ Y, IsLowerSet (D₁ y : Set S) := fun y hy x z hzx hx =>
    Finset.mem_coe.2 (Finset.mem_subtype.2
      ((hD y hy).2.1 x (Finset.mem_subtype.1 (Finset.mem_coe.1 hx)) z z.2 hzx))
  have hm : ∀ y ∈ Y, ε ≤ massIn (D₁ y) (i ⁻¹' B y) := fun y hy => by
    have := (hD y hy).2.2.2
    rw [← hD₁ y hy, massIn_map] at this
    exact this.le
  set U := Y.biUnion D₁
  have hU : IsLowerSet (U : Set S) := by
    intro x z hzx hx
    obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, hy, hl y hy hzx hx⟩)
  -- the elements above one of the places
  set F : Finset S := U.filter fun x : S => ∃ y ∈ Y, ∃ p ∈ B y, p ≤ (x : M)
  have hFU : F ⊆ U := Finset.filter_subset _ _
  have hG : IsLowerSet ((U \ F : Finset S) : Set S) := by
    intro x z hzx hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)
    have hz := hU hzx (Finset.mem_coe.2 hx1)
    refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hz, fun hz' => hx2 ?_⟩)
    obtain ⟨-, y, hy, p, hp, hpz⟩ := Finset.mem_filter.1 hz'
    exact Finset.mem_filter.2 ⟨hx1, y, hy, p, hp, hpz.trans hzx⟩
  have hF : ∑ x ∈ F, r U x ≤ F.card := by
    have h1 : ((U \ F).card : ℝ) ≤ ∑ x ∈ U \ F, r U x := by
      rcases (U \ F).eq_empty_or_nonempty with h0 | hne
      · rw [h0]; simp
      · rw [← sum_r (U \ F)]
        exact Finset.sum_le_sum (contraction Finset.sdiff_subset hne hG hU).1
    have h2 := Finset.sum_sdiff (f := r U) hFU
    have h3 : ((U \ F).card : ℝ) + F.card = U.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hFU
    rw [sum_r] at h2
    linarith
  have h1 : ∀ y ∈ Y, ε * K ≤ ∑ x ∈ U with x ∈ i ⁻¹' B y, r U x := by
    intro y hy
    have hne : (D₁ y).Nonempty := Finset.card_pos.1 ((hc y hy).symm ▸ hK)
    have hs : D₁ y ⊆ U := Finset.subset_biUnion_of_mem D₁ hy
    calc ε * K ≤ massIn (D₁ y) (i ⁻¹' B y) * K :=
          mul_le_mul_of_nonneg_right (hm y hy) (Nat.cast_nonneg _)
      _ = ∑ x ∈ D₁ y with x ∈ i ⁻¹' B y, r (D₁ y) x := by
        rw [massIn, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [r, hc y hy, mul_comm]
      _ ≤ ∑ x ∈ D₁ y with x ∈ i ⁻¹' B y, r U x := Finset.sum_le_sum fun x hx =>
        (contraction hs hne (hl y hy) hU).1 x (Finset.mem_filter.1 hx).1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hs)
        fun x _ _ => r_nonneg U x
  refine ⟨F.map i.toEmbedding, fun x hx => ?_, ?_⟩
  · obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx'
    obtain ⟨y, hy, hx3⟩ := Finset.mem_biUnion.1 hx1
    exact ⟨x.2, ⟨y, hy, ((hD y hy).1 (Finset.mem_subtype.1 hx3)).2⟩, hx2⟩
  · rw [Finset.card_map]
    calc ε * K * Y.card = ∑ y ∈ Y, ε * K := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ Y, ∑ x ∈ U with x ∈ i ⁻¹' B y, r U x := Finset.sum_le_sum h1
      _ = ∑ x ∈ Y.biUnion (fun y => U.filter (· ∈ i ⁻¹' B y)), r U x := by
        rw [Finset.sum_biUnion]
        intro y hy z hz hyz
        refine Finset.disjoint_left.2 fun x hx hx' => ?_
        exact Set.disjoint_left.1 (hB y hy z hz hyz) (Finset.mem_filter.1 hx).2
          (Finset.mem_filter.1 hx').2
      _ ≤ ∑ x ∈ F, r U x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => r_nonneg U x
        obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hx1, y, hy, x, hx2, le_rfl⟩
      _ ≤ _ := hF

variable {d : ℕ}

/-- Translation in space. -/
noncomputable def mshift (y : EuclideanSpace ℝ (Fin d)) : Mink d ≃o Mink d where
  toFun p := (p.t, p.x + y)
  invFun p := (p.t, p.x - y)
  left_inv p := Mink.ext rfl (add_sub_cancel_right _ _)
  right_inv p := Mink.ext rfl (sub_add_cancel _ _)
  map_rel_iff' {p q} := by
    change ‖q.x + y - (p.x + y)‖ ≤ q.t - p.t ↔ ‖q.x - p.x‖ ≤ q.t - p.t
    rw [add_sub_add_right_eq_sub]

@[simp] lemma mshift_t (y : EuclideanSpace ℝ (Fin d)) (p : Mink d) : (mshift y p).t = p.t := rfl
@[simp] lemma mshift_x (y : EuclideanSpace ℝ (Fin d)) (p : Mink d) :
    (mshift y p).x = p.x + y := rfl

lemma measurable_mt : Measurable (Mink.t : Mink d → ℝ) := Mink.continuous_t.measurable
lemma measurable_mx : Measurable (Mink.x : Mink d → EuclideanSpace ℝ (Fin d)) :=
  Mink.continuous_x.measurable

/-- Translation, as a measurable equivalence. -/
noncomputable def mshiftEquiv (y : EuclideanSpace ℝ (Fin d)) : Mink d ≃ᵐ Mink d :=
  ⟨(mshift y).toEquiv, (measurable_mt.prodMk (measurable_mx.add_const y) :),
    (measurable_mt.prodMk (measurable_mx.sub_const y) :)⟩

lemma measurableEmbedding_mshift (y : EuclideanSpace ℝ (Fin d)) :
    MeasurableEmbedding (mshift y : Mink d → Mink d) := (mshiftEquiv y).measurableEmbedding

lemma Uni.measure_mshift (U : Uni d) (y : EuclideanSpace ℝ (Fin d)) (A : Set (Mink d)) :
    U.μ (mshift y ⁻¹' A) = U.μ A := by
  have hmp : MeasurePreserving (mshiftEquiv y) U.μ U.μ :=
    ⟨(mshiftEquiv y).measurable, Measure.ext fun A hA => by
      rw [Measure.map_apply (mshiftEquiv y).measurable hA]; exact U.trans y A hA⟩
  exact hmp.measure_preimage_equiv A

/-- Times at most `T`, positions of norm at most `Λ`. -/
def mbox (d : ℕ) (T Λ : ℝ) : Set (Mink d) := {z | z.t ≤ T ∧ z.x ∈ Metric.closedBall 0 Λ}

lemma mem_mbox {T Λ : ℝ} {z : Mink d} : z ∈ mbox d T Λ ↔ z.t ≤ T ∧ ‖z.x‖ ≤ Λ := by
  rw [← mem_closedBall_zero_iff]; rfl

lemma measurableSet_mbox (T Λ : ℝ) : MeasurableSet (mbox d T Λ) :=
  (measurable_mt measurableSet_Iic).inter (measurable_mx measurableSet_closedBall)

lemma Uni.measure_mbox_lt (U : Uni d) (T Λ : ℝ) : U.μ (mbox d T Λ) < ∞ := by
  have h1 : mbox d T Λ ⊆ {z | z.t ≤ max T U.η₁ ∧ z.x ∈ Metric.closedBall 0 Λ} :=
    fun z hz => ⟨hz.1.trans (le_max_left _ _), hz.2⟩
  refine (measure_mono h1).trans_lt ?_
  rw [U.vol _ (le_max_right _ _) _ measurableSet_closedBall]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (Mink d)}

/-- Invariance, for a region contained in a box. -/
lemma Uni.prob_bad_mshift (U : Uni d) (hX : IsPoissonProcess U.μ Pr X)
    (y : EuclideanSpace ℝ (Fin d)) {C B : Set (Mink d)} (hC : MeasurableSet C)
    (hB : MeasurableSet B) {T Λ : ℝ} (hCb : C ⊆ mbox d T Λ) (K : ℕ) (ε : ℝ) :
    NullMeasurableSet {ω | Bad (X ω) C B K ε} Pr ∧
    Pr {ω | Bad (X ω) (mshift y '' C) (mshift y '' B) K ε} = Pr {ω | Bad (X ω) C B K ε} :=
  prob_bad Mink.measurableSet_le' hX (mshift y) (measurableEmbedding_mshift _)
    (U.measure_mshift y) (A := fun j : ℕ => mbox d T (Λ + j)) (fun j => measurableSet_mbox _ _)
    (fun j => U.measure_mbox_lt _ _)
    (fun i j hij q hq => ⟨hq.1, Metric.closedBall_subset_closedBall
      (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith) hq.2⟩)
    (fun q hq => ⟨(hCb hq).1, Metric.closedBall_subset_closedBall (by simp) (hCb hq).2⟩)
    (fun x hx z hz => by
      obtain ⟨j, hj⟩ := exists_nat_ge (‖z.x‖ - Λ)
      have h1 : ‖x.x - z.x‖ ≤ x.t - z.t := hz
      have h2 := norm_nonneg (x.x - z.x)
      exact ⟨j, mem_mbox.2 ⟨by linarith [(hCb hx).1], by linarith⟩⟩)
    hC hB K ε

/-- The late events over the cube. -/
def lateCube (d : ℕ) (s : ℕ) (τ : ℝ) : Set (Mink d) := {z | τ ≤ z.t} ∩ slabCube d s

lemma measurableSet_slabCube (s : ℕ) : MeasurableSet (slabCube d s) := by
  have : slabCube d s = ⋂ i, (fun p : Mink d => p.x i) ⁻¹' Ico (-(s : ℝ)) s := by
    ext p; simp [slabCube]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have h : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i := by fun_prop
  exact (h.comp measurable_mx) measurableSet_Ico

lemma measurableSet_lateCube (s : ℕ) (τ : ℝ) : MeasurableSet (lateCube d s τ) :=
  (measurable_mt measurableSet_Ici).inter (measurableSet_slabCube s)

/-- The points of the grid. -/
noncomputable def grid (s : ℕ) {n : ℕ} (k : Fin d → Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => 2 * s * (k i : ℝ)

lemma grid_apply (s : ℕ) {n : ℕ} (k : Fin d → Fin n) (i : Fin d) :
    grid s k i = 2 * s * (k i : ℝ) := rfl

lemma disjoint_grid {s : ℕ} (hs : 0 < s) (τ : ℝ) {n : ℕ} {k k' : Fin d → Fin n} (hkk : k ≠ k') :
    Disjoint (mshift (grid s k) '' lateCube d s τ) (mshift (grid s k') '' lateCube d s τ) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  refine hkk (funext fun i => ?_)
  have h1 := ha.2 i
  have h2 := hb.2 i
  have h3 : b.x i + 2 * s * (k' i : ℝ) = a.x i + 2 * s * (k i : ℝ) := by
    have := congrArg (fun q : Mink d => q.x i) hab
    simpa [grid_apply] using this
  have h4 : |((k i : ℕ) : ℝ) - (k' i : ℕ)| < 1 := by
    have : 2 * s * (((k i : ℕ) : ℝ) - (k' i : ℕ)) = b.x i - a.x i := by linarith
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h5 : |((k i : ℕ) : ℤ) - (k' i : ℕ)| < 1 := by exact_mod_cast h4
  have h6 := Int.abs_lt_one_iff.1 h5
  exact Fin.ext (by omega)

/-- **Averaging over translations.** If the events under a translated ceiling and above a
translated cube stay under the time `T` within the distance `R`, the bad event is rare. -/
lemma Uni.prob_bad_late (U : Uni d) (hX : IsPoissonProcess U.μ Pr X) {K : ℕ} (hK : 0 < K)
    {s : ℕ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) {C : Set (Mink d)} (hC : MeasurableSet C)
    {T' Λ : ℝ} (hCb : C ⊆ mbox d T' Λ) {τ T R : ℝ} (hT : U.η₁ ≤ T) {n : ℕ}
    (hgeom : ∀ k k' : Fin d → Fin n, ∀ p ∈ mshift (grid s k) '' lateCube d s τ,
      ∀ z ∈ mshift (grid s k') '' C, p ≤ z → z.t ≤ T ∧ ‖z.x‖ ≤ R) :
    ENNReal.ofReal (ε * K) * ((n : ℝ≥0∞) ^ d * Pr {ω | Bad (X ω) C (lateCube d s τ) K ε})
      ≤ ENNReal.ofReal (Real.exp (U.v T)) * ENNReal.ofReal (2 * R) ^ d := by
  set B := lateCube d s τ
  have hB : MeasurableSet B := measurableSet_lateCube s τ
  set p := Pr {ω | Bad (X ω) C B K ε}
  have hinv := fun k : Fin d → Fin n => (U.prob_bad_mshift hX (grid s k) hC hB hCb K ε).2
  have hnull : ∀ k : Fin d → Fin n, NullMeasurableSet {ω | Bad (X ω) (mshift (grid s k) '' C)
      (mshift (grid s k) '' B) K ε} Pr := fun k => by
    refine (U.prob_bad_mshift hX 0 ((measurableEmbedding_mshift _).measurableSet_image.2 hC)
      ((measurableEmbedding_mshift _).measurableSet_image.2 hB)
      (T := T') (Λ := Λ + ‖grid s k‖) ?_ K ε).1
    rintro _ ⟨z, hz, rfl⟩
    have h1 := mem_mbox.1 (hCb hz)
    exact mem_mbox.2 ⟨h1.1, (norm_add_le _ _).trans (by linarith [h1.2])⟩
  let Ev : (Fin d → Fin n) → Set Ω := fun k => {ω | Bad (X ω) (mshift (grid s k) '' C)
      (mshift (grid s k) '' B) K ε}
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Icc (-R) R}
  have hQ : MeasurableSet Q := by
    have : Q = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Icc (-R) R := by
      ext p; simp [Q]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have h : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i := by fun_prop
    exact h measurableSet_Icc
  let W : Set (Mink d) := {z | z.t ≤ T ∧ z.x ∈ Q}
  have hW : MeasurableSet W := (measurable_mt measurableSet_Iic).inter (measurable_mx hQ)
  have hWm : U.μ W = ENNReal.ofReal (Real.exp (U.v T)) * ENNReal.ofReal (2 * R) ^ d := by
    rw [U.vol T hT Q hQ, volume_cube]; congr 3; ring
  have hWf : U.μ W < ∞ := by
    rw [hWm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hεK : 0 < ε * K := mul_pos hε (by exact_mod_cast hK)
  have hpt : ∀ ω, ENNReal.ofReal (ε * K) * ∑ k, (Ev k).indicator 1 ω
      ≤ ((X ω ∩ W).encard : ℝ≥0∞) := by
    intro ω
    let Y : Finset (Fin d → Fin n) := Finset.univ.filter fun k => ω ∈ Ev k
    obtain ⟨V, hV, hVc⟩ := counting_above (S := X ω) Y (fun k => mshift (grid s k) '' C)
      (fun k => mshift (grid s k) '' B) hK (ε := ε)
      (fun k hk => (Finset.mem_filter.1 hk).2) fun k _ k' _ h => disjoint_grid hs τ h
    have h1 : ∑ k, (Ev k).indicator (1 : Ω → ℝ≥0∞) ω = (Y.card : ℝ≥0∞) := by
      simp only [indicator_apply, Pi.one_apply, Finset.sum_boole, Y]
    have h2 : (V : Set (Mink d)) ⊆ X ω ∩ W := by
      intro z hz
      obtain ⟨h3, ⟨k', _, hz'⟩, k, _, q, hq, hqz⟩ := hV z hz
      obtain ⟨h4, h5⟩ := hgeom k k' q hq z hz' hqz
      exact ⟨h3, h4, fun i => abs_le.1 ((abs_coord_le z.x i).trans h5)⟩
    rw [h1]
    calc ENNReal.ofReal (ε * K) * (Y.card : ℝ≥0∞) = ENNReal.ofReal (ε * K * Y.card) := by
          rw [ENNReal.ofReal_mul hεK.le, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal V.card := ENNReal.ofReal_le_ofReal hVc
      _ = ((V : Set (Mink d)).encard : ℝ≥0∞) := by
          rw [ENNReal.ofReal_natCast, encard_coe_eq_coe_finsetCard]; simp
      _ ≤ _ := by exact_mod_cast encard_le_encard h2
  rw [← hWm, ← lintegral_encard hX hW hWf]
  refine le_trans (le_of_eq ?_) (lintegral_mono hpt)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∀ k, AEMeasurable (fun ω => (Ev k).indicator (1 : Ω → ℝ≥0∞) ω) Pr := fun k =>
    (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ (hnull k)
  rw [lintegral_finsetSum' _ fun k _ => h1 k]
  congr 1
  have h2 : ∀ k, ∫⁻ ω, (Ev k).indicator (1 : Ω → ℝ≥0∞) ω ∂Pr = p := fun k =>
    (lintegral_indicator_one₀ (hnull k)).trans (hinv k)
  simp [h2]

end UniverseBirth
