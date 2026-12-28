/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.ConformalVolume

/-!
# Transfer: Theorem A from the statement in conformal coordinates
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

open Expansion

/-- The image of a Poisson process by an injective map. -/
lemma IsPoissonProcess.image {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] {m : Measure M}
    {n : Measure N} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : Ω → Set M}
    (hX : IsPoissonProcess m Pr X) {f : M → N} (hf : Measurable f) (hi : Function.Injective f)
    (hm : ∀ A, MeasurableSet A → m (f ⁻¹' A) = n A) :
    IsPoissonProcess n Pr fun ω => f '' X ω := by
  have key : ∀ ω A, (f '' X ω ∩ A).encard = (X ω ∩ f ⁻¹' A).encard := fun ω A => by
    rw [← image_inter_preimage, hi.injOn.encard_image]
  refine ⟨fun A hA => ?_, fun A hA hAf k => ?_, fun k A hA hd => ?_⟩
  · simp only [key]; exact hX.measurable_count _ (hf hA)
  · simp only [key]
    rw [hX.law_count _ (hf hA) (by rw [hm A hA]; exact hAf), hm A hA]
  · simp only [key]
    exact hX.indep_count k (fun i => f ⁻¹' A i) (fun i => hf (hA i))
      fun i j hij => (hd hij).preimage f

/-- **Transfer.** -/
theorem transfer : Transfer.{u} := by
  intro hU d hd E hmin hmax hE hC Ω _ Pr _ X hX
  by_cases hslow : ∀ L t₀ : ℝ, ∃ t, t₀ ≤ t ∧ L < E.ell d t
  · exact theoremA_slow d hd E hmin hmax hE hC hslow Ω Pr X hX
  push Not at hslow
  obtain ⟨L, t₂, hL⟩ := hslow
  obtain ⟨t', C', hC'⟩ := hC
  -- late times
  let t₁ := max (max t' 1) t₂
  have h : E.Late t₁ |C'| := by
    refine ⟨fun t ht => ⟨?_, ?_⟩, abs_nonneg _, ?_⟩
    · rw [hmin]
      exact_mod_cast one_pos.trans_le (((le_max_right _ _).trans (le_max_left _ _)).trans ht)
    · rw [hmax]; exact EReal.coe_lt_top t
    · filter_upwards [hC'] with t ht h
      exact (ht (((le_max_left _ _).trans (le_max_left _ _)).trans h)).trans (le_abs_self _)
  have h₀ := h.mem t₁ le_rfl
  let U := E.toUni d h hE (lt_max_of_lt_right one_pos : 0 < max L 1)
    fun t ht => (hL t ((le_max_right _ _).trans ht)).trans (le_max_left _ _)
  let f := confEmb d h₀
  have hX' : IsPoissonProcess U.μ Pr fun ω => f '' X ω :=
    hX.image (measurable_conf h₀) f.injective fun A hA => vol_conf h₀ hA
  filter_upwards [hU d hd U Ω Pr _ hX', ae_finite_past hE hX] with ω h1 h2
  have hesc : Escapes (X ω) := by
    intro B hB ε hε
    obtain ⟨s, -, hsB⟩ := exists_cube hB
    obtain ⟨K, hK⟩ := h1 s ε hε
    refine ⟨K, fun D hD hKD => ?_⟩
    let e : X ω ≃o f '' X ω :=
      ⟨Equiv.Set.image f (X ω) f.injective, fun {a b} => f.le_iff_le⟩
    have h3 := hK (D.map e.toOrderEmbedding.toEmbedding) (fun y z hzy hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
      exact Finset.mem_coe.2 (Finset.mem_map.2
        ⟨e.symm z, hD ((e.symm_apply_le).2 hzy) hx, e.apply_symm_apply z⟩))
      (by rw [Finset.card_map]; exact hKD)
    rw [massIn_map] at h3
    rw [firstIn_eq]
    exact (massIn_mono D fun x hx => hsB _ hx).trans h3
  exact ⟨hesc.no_measure h2.1, hesc⟩

end UniverseBirth
