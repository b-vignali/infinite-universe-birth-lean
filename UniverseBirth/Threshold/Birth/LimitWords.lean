/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.LimitMeasure

/-!
# The limit for Theorem B (1), first part: mixtures of uniform orders

`D n` is, up to a small probability, a mixture of uniform orders of finite sets `A`. If almost all
of each `A` is in a fixed finite set, no mass is lost at infinity (`tight_of_mix`). If each `A` has
fewer than `k ≤ |A|` elements outside the future of `p`, then `p` is among the first `k` elements
of every order of `A`, and `p` is born in the limit (`born_of_mix`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UniverseBirth.Born

open Classical

variable {P : Type*} [PartialOrder P]

/-- The first `k` elements of a uniform order of `A` are in `G` with probability at least this
product. -/
lemma words_in {A G : Finset P} (hG : RelLower G A) {k : ℕ} (hk : k ≤ G.card) :
    ∏ i ∈ Finset.range k, ((G.card : ℝ) - i) / ((A.card : ℝ) - i) ≤
      ∑ u ∈ Fintype.piFinset (fun _ : Fin k => G), wordProb A u := by
  rw [← mul_one (∏ i ∈ Finset.range k, _), ← sum_wordProb hk, Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu => word_contraction_rel hG hk u fun i => Fintype.mem_piFinset.1 hu i

/-- **Lemma on words.** -/
lemma words_in_ge {A G : Finset P} (hG : RelLower G A) {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hc : (1 - δ) * A.card ≤ G.card) (hk : (k : ℝ) / δ + 1 ≤ A.card) :
    (1 - 2 * δ) ^ k ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin k => G), wordProb A u := by
  have h0 : (0 : ℝ) ≤ k := by positivity
  have hd0 : (0 : ℝ) < A.card := by
    have : (0 : ℝ) ≤ k / δ := by positivity
    linarith
  have hkd : (k : ℝ) ≤ δ * A.card := by
    have h1 : (k : ℝ) / δ ≤ A.card := by linarith
    rwa [div_le_iff₀ hδ0, mul_comm] at h1
  have hkG : k ≤ G.card := by
    have : (k : ℝ) ≤ G.card := by nlinarith
    exact_mod_cast this
  refine le_trans ?_ (words_in hG hkG)
  rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range]
  refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i hi => ?_
  have hik : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.1 hi).le
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have : (0 : ℝ) < A.card - i := by nlinarith
  rw [le_div_iff₀ this]
  nlinarith

/-- The order of `D` is, up to the probability `ε`, a mixture of uniform orders of the sets in `𝒜`. -/
structure Mix (D : Finset P) (ε : ℝ) (𝒜 : Finset (Finset P)) (w : Finset P → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ w A
  mass : 1 - ε ≤ ∑ A ∈ 𝒜, w A
  word : ∀ (k : ℕ) (p : Fin k → P), (∀ A ∈ 𝒜, k ≤ A.card) →
    ∑ A ∈ 𝒜, w A * wordProb A p ≤ wordProb D p

lemma Mix.sum_ge {D : Finset P} {ε : ℝ} {𝒜 : Finset (Finset P)} {w : Finset P → ℝ} (h : Mix D ε 𝒜 w)
    {k : ℕ} (hk : ∀ A ∈ 𝒜, k ≤ A.card) {W : Finset (Fin k → P)} {c : ℝ} (hc : 0 ≤ c)
    (hW : ∀ A ∈ 𝒜, c ≤ ∑ u ∈ W, wordProb A u) : (1 - ε) * c ≤ ∑ u ∈ W, wordProb D u := by
  calc (1 - ε) * c ≤ (∑ A ∈ 𝒜, w A) * c := mul_le_mul_of_nonneg_right h.mass hc
    _ = ∑ A ∈ 𝒜, w A * c := Finset.sum_mul _ _ _
    _ ≤ ∑ A ∈ 𝒜, w A * ∑ u ∈ W, wordProb A u :=
        Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hW A hA) (h.nonneg A)
    _ = ∑ u ∈ W, ∑ A ∈ 𝒜, w A * wordProb A u := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun u _ => h.word k u hk

/-- **No mass is lost.** -/
theorem tight_of_mix {D : ℕ → Finset P} (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℝ, ∃ G : Finset P,
    ∀ᶠ n in atTop, ∃ 𝒜 w, Mix (D n) ε 𝒜 w ∧ ∀ A ∈ 𝒜, N ≤ A.card ∧
      ∃ B ⊆ G, RelLower B A ∧ (1 - ε) * A.card ≤ B.card) : Tight D := by
  intro k ε hε
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ δ < ε / 2 ∧
      1 - ε / 2 ≤ (1 - 2 * δ) ^ k := by
    have : Tendsto (fun δ : ℝ => (1 - 2 * δ) ^ k) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Continuous fun δ : ℝ => (1 - 2 * δ) ^ k := by fun_prop
      have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / 4 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε / 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    obtain ⟨δ, h4, h5, h6, h7⟩ := ((this.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith))).and
      (h2.and (h3.and self_mem_nhdsWithin))).exists
    exact ⟨δ, h7, h5, h6, h4.le⟩
  obtain ⟨G, hG⟩ := h δ hδ0 (k / δ + 1)
  refine ⟨Fintype.piFinset fun _ => G, ?_⟩
  filter_upwards [hG] with n ⟨𝒜, w, hM, hA⟩
  have hk : ∀ A ∈ 𝒜, k ≤ A.card := fun A h1 => by
    have h2 := (hA A h1).1
    have h3 : (k : ℝ) ≤ k / δ := by
      rw [le_div_iff₀ hδ0]
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    have : (k : ℝ) ≤ A.card := by linarith
    exact_mod_cast this
  have h0 : 0 ≤ (1 - 2 * δ) ^ k := pow_nonneg (by linarith) _
  have h1 : (1 - 2 * δ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine le_trans ?_ (hM.sum_ge hk h0 fun A h2 => ?_)
  · nlinarith
  · obtain ⟨h5, B, hB, h3, h4⟩ := hA A h2
    refine (words_in_ge h3 hδ0 hδ1 h4 h5).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Fintype.piFinset_subset _ _ fun _ => hB) fun u _ _ => wordProb_nonneg _ _

/-- If fewer than `k ≤ |A|` elements of `A` are not above `p`, then `p` is among the first `k`
elements of `A`. -/
lemma mem_of_few {A : Finset P} (hA : IsLowerSet (A : Set P)) {k : ℕ} {p : P}
    (hp : (A.filter fun z => ¬ p ≤ z).card < k) {u : Fin k → P} (hu : wordProb A u ≠ 0) :
    ∃ i, u i = p := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := mem_of_wordProb_ne hu
  refine absurd hp (not_lt.2 ?_)
  rw [← card_of_mem_LinExt h1]
  refine Finset.card_le_card fun z hz => Finset.mem_filter.2 ⟨h2.1 hz, fun hpz => hcon ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h2.2 z hz p (hA hpz (h2.1 hz)) hpz)
  exact ⟨i, hi⟩

lemma Mix.avoid {D : Finset P} {ε : ℝ} {𝒜 : Finset (Finset P)} {w : Finset P → ℝ} (h : Mix D ε 𝒜 w)
    {k : ℕ} {p : P} (hA : ∀ A ∈ 𝒜, IsLowerSet (A : Set P) ∧ k ≤ A.card ∧
      (A.filter fun z => ¬ p ≤ z).card < k)
    {W : Finset (Fin k → P)} (hW : ∀ u ∈ W, ∀ i, u i ≠ p) : ∑ u ∈ W, wordProb D u ≤ ε := by
  let V : Finset (Fin k → P) :=
    (Fintype.piFinset fun _ => 𝒜.biUnion id).filter fun u => ∃ i, u i = p
  have h1 := h.sum_ge (fun A h1 => (hA A h1).2.1) (W := V) zero_le_one fun A h1 => by
    obtain ⟨h2, h3, h4⟩ := hA A h1
    rw [← sum_wordProb h3, ← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => wordProb_nonneg _ _
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
      Finset.mem_biUnion.2 ⟨A, h1, Fintype.mem_piFinset.1 h5 i⟩, mem_of_few h2 h4 h6⟩
  have h2 : Disjoint W V := Finset.disjoint_left.2 fun u h3 h4 => by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 h4).2
    exact hW u h3 i hi
  have h3 := sum_wordProb_le D (W ∪ V)
  rw [Finset.sum_union h2] at h3
  linarith

variable [Countable P] [MeasurableSpace P] [DiscreteMeasurableSpace P]

omit [MeasurableSpace P] [DiscreteMeasurableSpace P] in
/-- **Every element is born.** -/
theorem born_of_mix [MeasurableSpace P] {D : ℕ → Finset P} {μ : Measure (ℕ → P)}
    [IsProbabilityMeasure μ] {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hlim : ∀ k (w : Fin k → P), Tendsto (fun n => wordProb (D n) w) U
      (𝓝 (μ.real {x | ∀ i : Fin k, x i = w i})))
    {p : P} (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ n in atTop, ∃ 𝒜 w, Mix (D n) ε 𝒜 w ∧
      ∀ A ∈ 𝒜, IsLowerSet (A : Set P) ∧ k ≤ A.card ∧ (A.filter fun z => ¬ p ≤ z).card < k) :
    ∀ᵐ x ∂μ, ∃ i, x i = p := by
  have key : ∀ ε : ℝ, 0 < ε → μ {x | ¬ ∃ i, x i = p} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := h ε hε
    let I : Set (Fin k → P) := {u | ∀ i, u i ≠ p}
    have h1 : ({x | ¬ ∃ i, x i = p} : Set (ℕ → P)) ⊆ ⋃ u ∈ I, {x | ∀ i : Fin k, x i = u i} :=
      fun x hx => mem_iUnion₂.2 ⟨fun i => x i, fun i hi => hx ⟨i, hi⟩, fun _ => rfl⟩
    refine (measure_mono h1).trans ((measure_biUnion_le _ (Set.to_countable _) _).trans ?_)
    refine tsum_le_of_sums fun s => ?_
    have h2 : ∑ u ∈ s.map (Function.Embedding.subtype _),
        μ.real {x | ∀ i : Fin k, x i = u i} ≤ ε := by
      refine le_of_tendsto (tendsto_finsetSum _ fun u _ => hlim k u) ?_
      filter_upwards [hU hk] with n ⟨𝒜, w, hM, hA⟩
      refine hM.avoid hA fun u hu => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hu
      exact v.2
    rw [Finset.sum_map] at h2
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h2)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
    exact Finset.sum_congr rfl fun u _ => (ofReal_measureReal (μ := μ)).symm
  refine ae_iff.2 ?_
  by_contra hne
  have h1 : 0 < (μ {x | ¬ ∃ i, x i = p}).toReal := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (key _ (half_pos h1))
  linarith

end UniverseBirth.Born
