/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Translation
public import UniverseBirth.Basic.TranslationInvariance

/-!
# The counting criterion

`sparse S T Q K` is the set of events of `S` with time at most `T` and position in `Q` whose past
has at most `K` elements. If, for a sequence `K → ∞`, their mean number per unit of comoving volume
is `o(K)`, then first births escape uniformly and there is no order-invariant measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Classical Expansion

variable {E : Expansion} {d : ℕ}

/-- The events of `S` up to time `T` over `Q` with at most `K` events of `S` in their past. -/
def sparse (S : Set (E.Spacetime d)) (T : ℝ) (Q : Set (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    Set (E.Spacetime d) :=
  {x ∈ S | x.time ≤ T ∧ x.position ∈ Q ∧ (S ∩ Iic x).encard ≤ K}

/-- The counting inequality for the event `Bad`. -/
lemma counting_bad {M : Type*} [PartialOrder M] {S : Set M} {ι : Type*} (Y : Finset ι)
    (C B : ι → Set M) {K : ℕ} (hK : 0 < K) {ε : ℝ} (h : ∀ y ∈ Y, Bad S (C y) (B y) K ε)
    (hB : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → Disjoint (B y) (B z)) :
    ∃ U : Finset M, (∀ x ∈ U, x ∈ S ∧ (∃ y ∈ Y, x ∈ C y) ∧ (S ∩ Iic x).encard ≤ K) ∧
      ε * K * Y.card ≤ U.card := by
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
  have hc := counting (P := S) Y D₁ (fun y => i ⁻¹' B y) hK
    (fun y hy => by rw [← (hD y hy).2.2.1, ← hD₁ y hy, Finset.card_map])
    (fun y hy x z hzx hx => Finset.mem_coe.2 (Finset.mem_subtype.2
      ((hD y hy).2.1 x (Finset.mem_subtype.1 (Finset.mem_coe.1 hx)) z z.2 hzx)))
    (fun y hy z hz hyz => (hB y hy z hz hyz).preimage i) (ε := ε) (fun y hy => by
      have := (hD y hy).2.2.2
      rw [← hD₁ y hy, massIn_map] at this
      exact this.le)
  refine ⟨(Y.biUnion D₁).map i.toEmbedding, fun x hx => ?_, by rw [Finset.card_map]; convert hc⟩
  obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨y, hy, hx'⟩ := Finset.mem_biUnion.1 hx'
  have hx : (x : M) ∈ D y := Finset.mem_subtype.1 hx'
  refine ⟨x.2, ⟨y, hy, ((hD y hy).1 hx).2⟩, ?_⟩
  have h1 : S ∩ Iic (x : M) ⊆ D y := fun z hz => (hD y hy).2.1 x hx z hz.1 hz.2
  refine (encard_le_encard h1).trans ?_
  rw [encard_coe_eq_coe_finsetCard, (hD y hy).2.2.1]

lemma abs_coord_le (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

/-- The window of times at most `T` and positions of norm at most `Λ`. -/
def window (E : Expansion) (d : ℕ) (T Λ : ℝ) : Set (E.Spacetime d) :=
  {p | p.time ∈ Iic T ∧ p.position ∈ Metric.closedBall 0 Λ}

/-- The events over the cube `[-s, s)^d`. -/
def overCube (E : Expansion) (d : ℕ) (s : ℝ) : Set (E.Spacetime d) :=
  {p | ∀ i, p.position i ∈ Ico (-s) s}

lemma measurableSet_window (T Λ : ℝ) : MeasurableSet (window E d T Λ) :=
  (measurable_time measurableSet_Iic).inter (measurable_position measurableSet_closedBall)

lemma measurable_coord (i : Fin d) : Measurable fun p : E.Spacetime d => p.position i := by
  have h : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i := by fun_prop
  exact h.comp measurable_position

lemma measurableSet_overCube (s : ℝ) : MeasurableSet (overCube E d s) := by
  have : overCube E d s = ⋂ i, (fun p : E.Spacetime d => p.position i) ⁻¹' Ico (-s) s := by
    ext p; simp [overCube]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_coord i measurableSet_Ico

lemma vol_window (hE : E.FinitePasts d) {T : ℝ} (hT : T ∈ E.I) (Λ : ℝ) :
    E.vol d (window E d T Λ) < ∞ := by
  rw [window, vol_prod measurableSet_Iic measurableSet_closedBall]
  exact ENNReal.mul_lt_top (V_lt_top hE hT) measure_closedBall_lt_top

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (E.Spacetime d)}

/-- **Averaging over translations.** -/
lemma prob_bad_le (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X) {K : ℕ}
    (hK : 0 < K) {μ : ℝ} (hμ : 0 ≤ μ) {T : ℝ} (hT : T ∈ E.I)
    (h : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q →
      ∫⁻ ω, ((sparse (X ω) T Q K).encard : ℝ≥0∞) ∂Pr ≤ ENNReal.ofReal μ * volume Q)
    {s : ℝ} (hs : 0 < s) {Λ : ℝ} (hΛ : 0 ≤ Λ) {ε : ℝ} (hε : 0 < ε) :
    Pr {ω | Bad (X ω) (window E d T Λ) (overCube E d s) K ε}
      ≤ ENNReal.ofReal (μ * (4 * s) ^ d / (ε * K)) := by
  set p := Pr {ω | Bad (X ω) (window E d T Λ) (overCube E d s) K ε}
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (Λ / s))
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hnΛ : Λ ≤ s * n := by
    have := (le_max_right _ _).trans hn
    rwa [div_le_iff₀ hs, mul_comm] at this
  let y : (Fin d → Fin n) → EuclideanSpace ℝ (Fin d) := fun k =>
    WithLp.toLp 2 fun i => 2 * s * (k i : ℝ)
  have hy : ∀ k i, y k i = 2 * s * (k i : ℝ) := fun k i => rfl
  have hinv := fun k => prob_bad measurableSet_le hX (shift (y k)) (measurableEmbedding_shift _)
    (vol_shift (y k)) (A := fun j : ℕ => window E d T (Λ + j)) (C := window E d T Λ)
    (B := overCube E d s) (fun j => measurableSet_window _ _) (fun j => vol_window hE hT _)
    (fun i j hij q hq => ⟨hq.1, Metric.closedBall_subset_closedBall
      (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith) hq.2⟩)
    (fun q hq => ⟨hq.1, Metric.closedBall_subset_closedBall (by simp) hq.2⟩)
    (fun x hx z hz => by
      obtain ⟨j, hj⟩ := exists_nat_ge ‖z.position‖
      exact ⟨j, le_trans hz.1 hx.1, by
        rw [mem_closedBall_zero_iff]; linarith⟩)
    (measurableSet_window _ _) (measurableSet_overCube _) K ε
  have hnull : ∀ k, NullMeasurableSet {ω | Bad (X ω) (shift (y k) '' window E d T Λ)
      (shift (y k) '' overCube E d s) K ε} Pr := fun k => by
    have him : ∀ A : Set (E.Spacetime d), shift (y k) '' A = (shift (y k)).symm ⁻¹' A := fun A =>
      (shift (y k)).image_eq_preimage_symm A
    refine (prob_bad measurableSet_le hX (OrderIso.refl _) MeasurableEmbedding.id (fun _ => rfl)
      (A := fun j : ℕ => shift (y k) '' window E d T (Λ + j)) (fun j => ?_) (fun j => ?_)
      (fun i j hij => ?_) ?_ ?_ ?_ ?_ K ε).1
    · exact (measurableEmbedding_shift _).measurableSet_image.2 (measurableSet_window _ _)
    · rw [← vol_shift (y k), preimage_image_eq _ (shift (y k)).injective]
      exact vol_window hE hT _
    · refine image_mono fun q hq => ⟨hq.1, Metric.closedBall_subset_closedBall ?_ hq.2⟩
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    · exact image_mono fun q hq => ⟨hq.1, Metric.closedBall_subset_closedBall (by simp) hq.2⟩
    · rintro _ ⟨x, hx, rfl⟩ z hz
      obtain ⟨j, hj⟩ := exists_nat_ge ‖((shift (y k)).symm z).position‖
      refine ⟨j, (shift (y k)).symm z, ⟨le_trans hz.1 hx.1, ?_⟩, (shift (y k)).apply_symm_apply z⟩
      rw [mem_closedBall_zero_iff]; linarith
    · exact (measurableEmbedding_shift _).measurableSet_image.2 (measurableSet_window _ _)
    · exact (measurableEmbedding_shift _).measurableSet_image.2 (measurableSet_overCube _)
  let Ev : (Fin d → Fin n) → Set Ω := fun k => {ω | Bad (X ω) (shift (y k) '' window E d T Λ)
      (shift (y k) '' overCube E d s) K ε}
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Icc (-Λ) (2 * s * n + Λ)}
  have hQ : MeasurableSet Q := by
    have : Q = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Icc (-Λ) (2 * s * n + Λ) := by
      ext p; simp [Q]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have h : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i := by fun_prop
    exact h measurableSet_Icc
  have hεK : 0 < ε * K := mul_pos hε (by exact_mod_cast hK)
  -- the disjoint places
  have hdisj : ∀ k k' : Fin d → Fin n, k ≠ k' →
      Disjoint (shift (y k) '' overCube E d s) (shift (y k') '' overCube E d s) := by
    intro k k' hkk
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    refine hkk (funext fun i => ?_)
    have h1 := ha i
    have h2 := hb i
    have h3 : b.position i + 2 * s * (k' i : ℝ) = a.position i + 2 * s * (k i : ℝ) := by
      have := congrArg (fun q : E.Spacetime d => q.position i) hab
      simpa [hy] using this
    have h4 : |((k i : ℕ) : ℝ) - (k' i : ℕ)| < 1 := by
      have : 2 * s * (((k i : ℕ) : ℝ) - (k' i : ℕ)) = b.position i - a.position i := by linarith
      rw [abs_lt]
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : |((k i : ℕ) : ℤ) - (k' i : ℕ)| < 1 := by exact_mod_cast h4
    have h6 := Int.abs_lt_one_iff.1 h5
    exact Fin.ext (by omega)
  have hpt : ∀ ω, ENNReal.ofReal (ε * K) * ∑ k, (Ev k).indicator 1 ω
      ≤ ((sparse (X ω) T Q K).encard : ℝ≥0∞) := by
    intro ω
    let Y : Finset (Fin d → Fin n) := Finset.univ.filter fun k => ω ∈ Ev k
    obtain ⟨U, hU, hUc⟩ := counting_bad (S := X ω) Y (fun k => shift (y k) '' window E d T Λ)
      (fun k => shift (y k) '' overCube E d s) hK (ε := ε)
      (fun k hk => (Finset.mem_filter.1 hk).2) fun k _ k' _ h => hdisj k k' h
    have h1 : ∑ k, (Ev k).indicator (1 : Ω → ℝ≥0∞) ω = (Y.card : ℝ≥0∞) := by
      simp only [indicator_apply, Pi.one_apply, Finset.sum_boole, Y]
    have h2 : (U : Set (E.Spacetime d)) ⊆ sparse (X ω) T Q K := by
      intro x hx
      obtain ⟨h3, ⟨k, _, z, hz, rfl⟩, h5⟩ := hU x hx
      refine ⟨h3, hz.1, fun i => ?_, h5⟩
      have h6 := (abs_coord_le z.position i).trans
        (mem_closedBall_zero_iff.1 hz.2)
      have h7 := abs_le.1 h6
      have h8 : ((k i : ℕ) : ℝ) ≤ n := by exact_mod_cast (k i).2.le
      have h9 : (0 : ℝ) ≤ (k i : ℕ) := Nat.cast_nonneg _
      change z.position i + 2 * s * _ ∈ _
      constructor <;> nlinarith [h7.1, h7.2]
    rw [h1]
    calc ENNReal.ofReal (ε * K) * (Y.card : ℝ≥0∞) = ENNReal.ofReal (ε * K * Y.card) := by
          rw [ENNReal.ofReal_mul hεK.le, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal U.card := ENNReal.ofReal_le_ofReal hUc
      _ = ((U : Set (E.Spacetime d)).encard : ℝ≥0∞) := by
          rw [ENNReal.ofReal_natCast, encard_coe_eq_coe_finsetCard]; simp
      _ ≤ _ := by exact_mod_cast encard_le_encard h2
  have hsum : ENNReal.ofReal (ε * K) * ((n : ℝ≥0∞) ^ d * p) ≤ ENNReal.ofReal μ * volume Q := by
    refine le_trans (le_of_eq ?_) ((lintegral_mono hpt).trans (h Q hQ))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : ∀ k, AEMeasurable (fun ω => (Ev k).indicator (1 : Ω → ℝ≥0∞) ω) Pr := fun k =>
      (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ (hnull k)
    rw [lintegral_finsetSum' _ fun k _ => h1 k]
    congr 1
    have h2 : ∀ k, ∫⁻ ω, (Ev k).indicator (1 : Ω → ℝ≥0∞) ω ∂Pr = p := fun k =>
      (lintegral_indicator_one₀ (hnull k)).trans (hinv k).2
    simp [h2]
  have hvQ : volume Q ≤ ENNReal.ofReal ((4 * s * n) ^ d) := by
    rw [volume_cube, ← ENNReal.ofReal_pow (by nlinarith)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by nlinarith) (by linarith) d)
  have hpf : p ≠ ∞ := measure_ne_top _ _
  have hreal : ε * K * (n ^ d * p.toReal) ≤ μ * (4 * s * n) ^ d := by
    have h1 := hsum.trans (mul_le_mul_right hvQ _)
    rw [← ENNReal.ofReal_mul hμ, ← ENNReal.ofReal_toReal hpf, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hεK.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  rw [← ENNReal.ofReal_toReal hpf]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hεK]
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  rw [mul_pow] at hreal
  refine le_of_mul_le_mul_right ?_ hnd
  linarith

/-- The same bound without restriction on the region of the down-set. -/
lemma prob_bad_univ_le (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X) {K : ℕ}
    (hK : 0 < K) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ T ∈ E.I, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q →
      ∫⁻ ω, ((sparse (X ω) T Q K).encard : ℝ≥0∞) ∂Pr ≤ ENNReal.ofReal μ * volume Q)
    {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    Pr {ω | Bad (X ω) univ (overCube E d s) K ε} ≤ ENNReal.ofReal (μ * (4 * s) ^ d / (ε * K)) := by
  obtain ⟨T, hT1, hT2, hT3⟩ := E.exists_times
  have h1 : {ω | Bad (X ω) univ (overCube E d s) K ε}
      ⊆ ⋃ j : ℕ, {ω | Bad (X ω) (window E d (T j) j) (overCube E d s) K ε} := by
    rintro ω ⟨D, h1, h2, h3, h4⟩
    have h5 : ∀ᶠ j : ℕ in atTop, ∀ x ∈ D, x ∈ window E d (T j) j := by
      refine (Finset.eventually_all D).2 fun x _ => ?_
      obtain ⟨n, hn⟩ := hT3 x.time x.time_mem
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x.position‖
      filter_upwards [eventually_ge_atTop n, eventually_ge_atTop k] with j hj hj'
      exact ⟨hn.le.trans (hT1 hj), mem_closedBall_zero_iff.2 (hk.trans (by exact_mod_cast hj'))⟩
    obtain ⟨j, hj⟩ := h5.exists
    exact mem_iUnion.2 ⟨j, D, fun x hx => ⟨(h1 hx).1, hj x hx⟩, h2, h3, h4⟩
  refine (measure_mono h1).trans ?_
  rw [Monotone.measure_iUnion]
  · exact iSup_le fun j => prob_bad_le hE hX hK hμ (hT2 j) (h _ (hT2 j)) hs (Nat.cast_nonneg _) hε
  · rintro i j hij ω ⟨D, h1, h2, h3, h4⟩
    refine ⟨D, fun x hx => ⟨(h1 hx).1, ?_⟩, h2, h3, h4⟩
    exact ⟨le_trans (h1 hx).2.1 (hT1 hij), Metric.closedBall_subset_closedBall
      (by exact_mod_cast hij) (h1 hx).2.2⟩

/-- First births escape uniformly. -/
def Escapes (S : Set (E.Spacetime d)) : Prop :=
  ∀ B : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
    ∀ D : Finset S, IsLowerSet (D : Set S) → K ≤ D.card → firstIn D B ≤ ε

lemma firstIn_eq {S : Set (E.Spacetime d)} (D : Finset S) (B : Set (EuclideanSpace ℝ (Fin d))) :
    firstIn D B = massIn D {x : S | (x : E.Spacetime d).position ∈ B} := by
  unfold firstIn massIn
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma massIn_mono {P : Type*} [PartialOrder P] (D : Finset P) {B B' : Set P} (h : B ⊆ B') :
    massIn D B ≤ massIn D B' :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, h (Finset.mem_filter.1 hx).2⟩)
    fun x _ _ => firstProb_nonneg D x

lemma exists_cube {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Bornology.IsBounded B) :
    ∃ s : ℕ, 0 < s ∧ ∀ x ∈ B, ∀ i, x i ∈ Ico (-(s : ℝ)) s := by
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  obtain ⟨s, hs⟩ := exists_nat_gt (max R 0)
  refine ⟨s, by exact_mod_cast (le_max_right _ _).trans_lt hs, fun x hx i => ?_⟩
  have h1 := (abs_coord_le x i).trans (hR x hx)
  have h2 := (h1.trans (le_max_left _ _)).trans_lt hs
  exact ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2⟩

lemma no_measure_of_escape {P : Type*} [PartialOrder P] [Countable P] [MeasurableSpace P]
    [DiscreteMeasurableSpace P] (g : P → ℝ) (h : ∀ j : ℕ, ∃ K : ℕ, ∀ D : Finset P,
      IsLowerSet (D : Set P) → K ≤ D.card → massIn D {x | g x ≤ j} ≤ 1 / 4) :
    ¬ ∃ μ : Measure (ℕ → P), IsOrderInvariant μ := by
  rintro ⟨μ, hμ⟩
  have := hμ.isProbabilityMeasure
  have hCm : Monotone fun j : ℕ => {ω : ℕ → P | ω 0 ∈ {x | g x ≤ j}} := by
    intro i j hij ω hω
    have h1 : g (ω 0) ≤ i := hω
    have h2 : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact h1.trans h2
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hCm
  have h2 : ⋃ j : ℕ, {ω : ℕ → P | ω 0 ∈ {x | g x ≤ j}} = univ := eq_univ_of_forall fun ω => by
    obtain ⟨j, hj⟩ := exists_nat_ge (g (ω 0))
    exact mem_iUnion.2 ⟨j, hj⟩
  rw [h2, measure_univ] at h1
  obtain ⟨j, hj⟩ := (h1.eventually (lt_mem_nhds
    (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top : (1 / 2 : ℝ≥0∞) < 1))).exists
  obtain ⟨K, hK⟩ := h j
  obtain ⟨D, hD1, hD2, hD3⟩ := exists_downset hμ hj (Nat.succ_pos K)
  have h3 := hK D hD2 (hD1 ▸ Nat.le_succ K)
  have h5 : (1 / 2 : ℝ) ≤ massIn D {x | g x ≤ j} := by
    refine hD3.trans_eq ?_
    unfold massIn
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  linarith

/-- If first births escape uniformly, there is no order-invariant measure. -/
lemma Escapes.no_measure {S : Set (E.Spacetime d)} (hS : S.Countable) (h : Escapes S) :
    ¬ ∃ μ : Measure (ℕ → S), IsOrderInvariant μ := by
  have : Countable S := hS.to_subtype
  have : MeasurableSingletonClass (E.Spacetime d) :=
    inferInstanceAs (MeasurableSingletonClass (Subtype _))
  have key : ∀ j : ℕ, ∃ K : ℕ, ∀ D : Finset S, IsLowerSet (D : Set S) → K ≤ D.card →
      massIn D {x : S | ‖(x : E.Spacetime d).position‖ ≤ j} ≤ 1 / 4 := by
    intro j
    obtain ⟨K, hK⟩ := h (Metric.closedBall 0 j) Metric.isBounded_closedBall (1 / 4) (by norm_num)
    refine ⟨K, fun D hD hKD => ?_⟩
    have h3 := hK D hD hKD
    rw [firstIn_eq] at h3
    have h4 : {x : S | (x : E.Spacetime d).position ∈ Metric.closedBall 0 (j : ℝ)}
        = {x : S | ‖(x : E.Spacetime d).position‖ ≤ j} := by
      ext x; exact mem_closedBall_zero_iff
    rwa [h4] at h3
  exact no_measure_of_escape _ key

/-- **Counting criterion.** -/
theorem escapes_of_sparse (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X)
    {K : ℕ → ℕ} {μ : ℕ → ℝ} (hK : ∀ m, 0 < K m) (hμ : ∀ m, 0 ≤ μ m)
    (hlim : Tendsto (fun m => μ m / K m) atTop (𝓝 0))
    (h : ∀ m, ∀ T ∈ E.I, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q →
      ∫⁻ ω, ((sparse (X ω) T Q (K m)).encard : ℝ≥0∞) ∂Pr ≤ ENNReal.ofReal (μ m) * volume Q) :
    ∀ᵐ ω ∂Pr, (¬ ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ∧ Escapes (X ω) := by
  have h1 : ∀ᵐ ω ∂Pr, ∀ s : ℕ, 0 < s → ∀ j : ℕ, ∃ m,
      ¬ Bad (X ω) univ (overCube E d s) (K m) (1 / (j + 1)) := by
    refine ae_all_iff.2 fun s => ?_
    by_cases hs : 0 < s
    swap; · exact Eventually.of_forall fun ω h => absurd h hs
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have : ∀ᵐ ω ∂Pr, ∀ j : ℕ, ∃ m, ¬ Bad (X ω) univ (overCube E d s) (K m) (1 / (j + 1)) := by
      refine ae_all_iff.2 fun j => ?_
      have hj : (0 : ℝ) < 1 / (j + 1) := by positivity
      rw [ae_iff]
      refine le_antisymm ?_ zero_le
      have h2 : Tendsto (fun m => ENNReal.ofReal (μ m * (4 * s) ^ d / (1 / (j + 1) * K m))) atTop
          (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have := (hlim.mul_const (((4 : ℝ) * s) ^ d)).mul_const ((j : ℝ) + 1)
        rw [zero_mul, zero_mul] at this
        refine this.congr fun m => ?_
        have : (K m : ℝ) ≠ 0 := by exact_mod_cast (hK m).ne'
        field_simp
      refine ge_of_tendsto' h2 fun m => (measure_mono fun ω hω => ?_).trans
        (prob_bad_univ_le hE hX (hK m) (hμ m) (h m) hs' hj)
      simp only [not_exists, not_not, mem_ofPred_eq] at hω
      exact hω m
    filter_upwards [this] with ω hω _ using hω
  filter_upwards [h1, ae_finite_past hE hX] with ω hω h2
  have hesc : Escapes (X ω) := by
    intro B hB ε hε
    obtain ⟨s, hs, hsB⟩ := exists_cube hB
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := hω s hs j
    refine ⟨K m, fun D hD hKD => ?_⟩
    by_contra hc
    push Not at hc
    rw [firstIn_eq] at hc
    obtain ⟨A, -, hA2, hA3, hA4⟩ := exists_card_eq hD (hK m) hKD (hj.trans hc)
    let i : X ω ↪o E.Spacetime d := OrderEmbedding.subtype _
    refine hm ⟨A.map i.toEmbedding, ?_, ?_, by rw [Finset.card_map, hA3], ?_⟩
    · intro x hx
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
      exact ⟨x.2, mem_univ _⟩
    · intro x hx z hz hzx
      obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_map.2 ⟨⟨z, hz⟩, hA2 (show (⟨z, hz⟩ : X ω) ≤ x from hzx) hx', rfl⟩
    · rw [massIn_map]
      exact hA4.trans_le (massIn_mono A fun x hx => hsB _ hx)
  exact ⟨hesc.no_measure h2.1, hesc⟩

end UniverseBirth
