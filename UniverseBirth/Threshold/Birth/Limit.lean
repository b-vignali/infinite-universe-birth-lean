/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.LimitCount
public import UniverseBirth.Threshold.Birth.LimitWords

/-!
# Theorem B (1), existence: the limit

`NearLaw` gives a faithful order-invariant measure. The future of an event `p` contains all but
fewer than `c₁ e^v` elements of each set `A` of `NearLaw`: the exceptions are the few elements
outside the cone, the early events, the events under the ceiling at distance at least `ρ`, and a
finite number of events at distance less than `ρ`, which does not depend on `v`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth.Born

open Classical

variable {d : ℕ}

/-- In `NearLaw` the elements of `A` outside the cone are counted by their images in the spacetime.
The number is the same. -/
lemma card_lift {M : Type*} {S : Set M} (A : Finset S) (f : M → Prop) :
    ((do let a ← A; pure (a : M) : Finset M).filter f).card = (A.filter fun z : S => f z).card := by
  have h : (do let a ← A; pure (a : M) : Finset M) = A.map (Function.Embedding.subtype _) := by
    ext z; simp [Finset.bind_def, Finset.pure_def]
  rw [h, Finset.filter_map, Finset.card_map]
  rfl

lemma tail_anti (U : Reg d) {s t : ℝ} (h : s ≤ t) : U.tail t ≤ U.tail s :=
  lintegral_mono_set (Ici_subset_Ici.2 h)

/-- An element of the cone, under the ceiling and not above `p`, is in one of three regions. -/
lemma mem_regions (U : Reg d) (hU : U.tail U.η₁ < ∞) {c : ℝ} (hc : 0 ≤ c) {J ρ : ℕ}
    (hJ : -U.η₁ ≤ (J : ℝ) ^ 4 / 2) {p z : Mink d} (hpz : ¬ p ≤ z)
    (h1 : ‖z.x‖ + z.t < (J : ℝ) ^ 4 / 2)
    (h2 : ‖z.x‖ ≤ (J : ℝ) ^ 4 → U.score c z ≤ J + 1 / J) :
    z ∈ early U ((J : ℝ) ^ 4 / 2) ∨ z ∈ under U (c * (U.tail U.η₁).toReal) ρ J ∨
      ‖z.x‖ + z.t ≤ p.t + ‖p.x‖ + 2 * ρ := by
  rcases le_or_gt z.t U.η₁ with h3 | h3
  · exact Or.inl ⟨h3, h1.le⟩
  refine Or.inr ?_
  rcases le_or_gt (ρ : ℝ) ‖z.x‖ with h4 | h4
  · refine Or.inl ⟨h3.le, h4, ?_⟩
    have h5 := h2 (by linarith)
    have h6 : (1 : ℝ) / J ≤ 1 := by
      rcases Nat.eq_zero_or_pos J with h | h
      · simp [h]
      · exact (div_le_one (by exact_mod_cast h)).2 (by exact_mod_cast h)
    have h7 : (U.tail z.t).toReal ≤ (U.tail U.η₁).toReal :=
      ENNReal.toReal_mono hU.ne (tail_anti U h3.le)
    have h8 := mul_le_mul_of_nonneg_left h7 hc
    unfold Reg.score at h5
    linarith
  · refine Or.inr ?_
    have h5 : z.t - p.t < ‖z.x - p.x‖ := not_le.1 hpz
    have h6 := norm_sub_le z.x p.x
    linarith

/-- **Few elements are outside the future of `p`.** -/
lemma few_outside (U : Reg d) (hU : U.tail U.η₁ < ∞) {c : ℝ} (hc : 0 ≤ c) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (c₂ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∀ p : X ω, ∀ ε : ℝ, 0 ≤ ε → ε * (|c₂| + 1) ≤ c₁ / 4 → ∀ᶠ J : ℕ in atTop,
      ∀ A : Finset (X ω), A.card ≤ c₂ * Real.exp J →
        ((A.filter fun z : X ω => (J : ℝ) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t).card : ℝ)
          ≤ ε * A.card →
        (∀ z ∈ A, ‖(z : Mink d).x‖ + (z : Mink d).t < (J : ℝ) ^ 4 / 2 →
          ‖(z : Mink d).x‖ ≤ (J : ℝ) ^ 4 → U.score c z ≤ J + 1 / J) →
        ((A.filter fun z => ¬ p ≤ z).card : ℝ) < c₁ * Real.exp J := by
  set δ := c₁ / 32 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ, hρ⟩ := measure_under U (c * (U.tail U.η₁).toReal) hδ
  filter_upwards [ae_finite_past U hX,
    ae_count hX (fun J => measurableSet_early U _) (earlyBound_nonneg U) (measure_early U) hδ,
    ae_count hX (fun J => measurableSet_under U _ ρ J) (fun J => by positivity) hρ hδ]
    with ω ⟨_, h1⟩ h2 h3
  intro p ε hε hεc
  have h4 := h1 ((p : Mink d).t + ‖(p : Mink d).x‖ + 2 * ρ)
  have hexp : Tendsto (fun J : ℕ => δ * Real.exp J) atTop atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  have hpow : Tendsto (fun J : ℕ => (J : ℝ) ^ 4 / 2) atTop atTop :=
    ((tendsto_pow_atTop four_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  filter_upwards [h2, h3, eventually_earlyBound U hδ, hexp.eventually_ge_atTop
      ((X ω ∩ {z : Mink d | ‖z.x‖ + z.t ≤ (p : Mink d).t + ‖(p : Mink d).x‖ + 2 * ρ}).ncard : ℝ),
    hpow.eventually_ge_atTop (-U.η₁)] with J ⟨h5, h6⟩ ⟨h7, h8⟩ h9 h10 h11 A h12 h13 h14
  have hsub : (A.filter fun z => ¬ p ≤ z) ⊆
      (A.filter fun z : X ω => (J : ℝ) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t) ∪
      ((A.filter fun z : X ω => (z : Mink d) ∈ early U ((J : ℝ) ^ 4 / 2)) ∪
      ((A.filter fun z : X ω => (z : Mink d) ∈ under U (c * (U.tail U.η₁).toReal) ρ J) ∪
        A.filter fun z : X ω => (z : Mink d) ∈
          {z : Mink d | ‖z.x‖ + z.t ≤ (p : Mink d).t + ‖(p : Mink d).x‖ + 2 * ρ})) := by
    intro z hz
    obtain ⟨hzA, hpz⟩ := Finset.mem_filter.1 hz
    simp only [Finset.mem_union, Finset.mem_filter, hzA, true_and]
    rcases le_or_gt ((J : ℝ) ^ 4 / 2) (‖(z : Mink d).x‖ + (z : Mink d).t) with h | h
    · exact Or.inl h
    · exact Or.inr (mem_regions U hU hc h11 (fun h' => hpz h') h (h14 z hzA h))
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  have g1 := card_le_ncard (A.filter fun z : X ω => (z : Mink d) ∈ early U ((J : ℝ) ^ 4 / 2))
    (fun z hz => (Finset.mem_filter.1 hz).2) h5
  have g2 := card_le_ncard
    (A.filter fun z : X ω => (z : Mink d) ∈ under U (c * (U.tail U.η₁).toReal) ρ J)
    (fun z hz => (Finset.mem_filter.1 hz).2) h7
  have g3 := card_le_ncard (A.filter fun z : X ω => (z : Mink d) ∈
      {z : Mink d | ‖z.x‖ + z.t ≤ (p : Mink d).t + ‖(p : Mink d).x‖ + 2 * ρ})
    (fun z hz => (Finset.mem_filter.1 hz).2) h4
  have hcard' : ((A.filter fun z => ¬ p ≤ z).card : ℝ) ≤ _ := Nat.cast_le.2 hcard
  push_cast at hcard'
  have g1' : (_ : ℝ) ≤ _ := Nat.cast_le.2 g1
  have g2' : (_ : ℝ) ≤ _ := Nat.cast_le.2 g2
  have g3' : (_ : ℝ) ≤ _ := Nat.cast_le.2 g3
  have hE := Real.exp_pos (J : ℝ)
  have g4 : ε * A.card ≤ c₁ / 4 * Real.exp J := by
    calc ε * A.card ≤ ε * ((|c₂| + 1) * Real.exp J) := by
          refine mul_le_mul_of_nonneg_left (h12.trans ?_) hε
          exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self c₂]) hE.le
      _ = ε * (|c₂| + 1) * Real.exp J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεc hE.le
  have g5 : δ * Real.exp J = c₁ * Real.exp J / 32 := by rw [hδdef]; ring
  have g6 : 0 < c₁ * Real.exp J := by positivity
  linarith

/-- **The limit.** -/
theorem birthOfNear (d : ℕ) : BirthOfNear.{u} d := by
  intro hN hd U hU Ω _ Pr _ X hX
  obtain ⟨c, c₁, c₂, hc, hc₁, H⟩ := hN hd U hU
  filter_upwards [H Ω Pr X hX, ae_finite_past U hX, few_outside U hU hc hc₁ c₂ hX]
    with ω ⟨D, hDl, hDx, hD⟩ ⟨hcount, hfin⟩ hfew
  have : Countable (X ω) := hcount.to_subtype
  have hexp : Tendsto (fun J : ℕ => c₁ * Real.exp J) atTop atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁
  -- there are infinitely many events
  have : Infinite (X ω) := by
    by_contra hni
    have := not_infinite_iff_finite.1 hni
    have := Fintype.ofFinite (X ω)
    obtain ⟨v, h1, h2⟩ := ((hD (1 / 2) (by norm_num)).and
      (hexp.eventually_gt_atTop (Fintype.card (X ω) : ℝ))).exists
    obtain ⟨n, 𝒜, w, -, h3, -, h4⟩ := h1.exists
    have : 𝒜.Nonempty := by
      by_contra h5
      rw [Finset.not_nonempty_iff_eq_empty.1 h5, Finset.sum_empty] at h3
      norm_num at h3
    obtain ⟨A, hA⟩ := this
    have h5 := (h4 A hA).2.1
    have h6 : (A.card : ℝ) ≤ Fintype.card (X ω) := by exact_mod_cast Finset.card_le_univ A
    linarith
  have ht : Tight D := by
    refine tight_of_mix fun ε hε N => ?_
    obtain ⟨v, h1, h2⟩ := ((hD ε hε).and (hexp.eventually_ge_atTop N)).exists
    have hf : ((↑) ⁻¹' {z : Mink d | ‖z.x‖ + z.t < (v : ℝ) ^ 4 / 2} : Set (X ω)).Finite :=
      ((hfin ((v : ℝ) ^ 4 / 2)).preimage Subtype.val_injective.injOn).subset
        fun z hz => ⟨z.2, show ‖(z : Mink d).x‖ + (z : Mink d).t ≤ (v : ℝ) ^ 4 / 2 from
          le_of_lt (show ‖(z : Mink d).x‖ + (z : Mink d).t < (v : ℝ) ^ 4 / 2 from hz)⟩
    refine ⟨hf.toFinset, ?_⟩
    filter_upwards [h1] with n ⟨𝒜, w, h3, h4, h5, h6⟩
    refine ⟨𝒜, w, ⟨h3, h4, h5⟩, fun A hA => ?_⟩
    obtain ⟨-, h7, -, h8, -⟩ := h6 A hA
    rw [card_lift] at h8
    refine ⟨h2.trans h7,
      A.filter fun z : X ω => ¬ (v : ℝ) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t, fun x hx =>
        hf.mem_toFinset.2 (not_le.1 (Finset.mem_filter.1 hx).2),
      ⟨Finset.filter_subset _ _, fun x hx y hy hyx => Finset.mem_filter.2 ⟨hy, not_le.2 ?_⟩⟩, ?_⟩
    · exact (sum_le_of_le (show (y : Mink d) ≤ x from hyx)).trans_lt
        (not_le.1 (Finset.mem_filter.1 hx).2)
    · have h10 := Finset.card_filter_add_card_filter_not (s := A)
        fun z : X ω => (v : ℝ) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t
      have h11 : ((A.filter fun z : X ω => (v : ℝ) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t).card : ℝ) +
          (A.filter fun z : X ω => ¬ (v : ℝ) ^ 4 / 2 ≤ ‖(z : Mink d).x‖ + (z : Mink d).t).card = A.card := by
        exact_mod_cast h10
      linarith
  obtain ⟨μ, hμ, 𝒰, h𝒰, hlim⟩ := exists_limit hDl hDx ht
  have := hμ.isProbabilityMeasure
  refine ⟨μ, hμ, ae_all_iff.2 fun p => born_of_mix h𝒰 hlim fun ε hε => ?_⟩
  -- a smaller `ε`
  set ε' := min ε (c₁ / (4 * (|c₂| + 1))) with hε'
  have h0 : 0 < ε' := lt_min hε (by positivity)
  have h1 : ε' * (|c₂| + 1) ≤ c₁ / 4 := by
    have h2 : ε' ≤ c₁ / (4 * (|c₂| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨v, h2, h3⟩ := ((hD ε' h0).and (hfew p ε' h0.le h1)).exists
  refine ⟨⌈c₁ * Real.exp v⌉₊, ?_⟩
  filter_upwards [h2] with n ⟨𝒜, w, h4, h5, h6, h7⟩
  refine ⟨𝒜, w, ⟨h4, le_trans (by linarith [min_le_left ε (c₁ / (4 * (|c₂| + 1)))]) h5, h6⟩,
    fun A hA => ?_⟩
  obtain ⟨h8, h9, h10, h11, h12⟩ := h7 A hA
  rw [card_lift] at h11
  exact ⟨h8, Nat.ceil_le.2 h9, Nat.lt_ceil.2 (h3 A h10 h11 h12)⟩

end UniverseBirth.Born
