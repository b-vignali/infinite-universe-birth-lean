/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Horizon.TheoremB2
public import UniverseBirth.Threshold.Birth.Descent
public import UniverseBirth.Threshold.Birth.ExplicitCeilingStep
public import UniverseBirth.Threshold.Birth.HalfLaw
public import UniverseBirth.Threshold.Birth.Limit
public import UniverseBirth.Threshold.BirthBlur
public import UniverseBirth.Threshold.ConformalCoordinates
public import UniverseBirth.Threshold.LogRegularity

/-!
# Theorem B (1), existence

If the birth blur is finite, there is an order-invariant and faithful measure.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace UniverseBirth

open RConf Expansion

/-- **Existence, regular expansions in conformal coordinates.** -/
theorem regBirth (d : ℕ) : RegBirth.{u} d :=
  Born.birthOfNear d (Near.nearOfStep d Half.halvingLaw (Stat.staticStep d))

/-- **Existence.** A late-time regular expansion with a finite birth blur has a faithful birth. -/
theorem birth_of_blur_lt_top (d : ℕ) (hd : 1 ≤ d) (E : Expansion) (hE : E.FinitePasts d)
    (hR : E.RegularLate d) (hb : E.blur d < ∞) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (X : Ω → Set (E.Spacetime d)) (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, ∃ m : Measure (ℕ → X ω), IsOrderInvariant m ∧ IsFaithful m := by
  by_cases hH : E.Horizon
  · exact theoremB2 d hd E hE hH hR.1 Ω Pr X hX
  by_cases hell : EllBounded E d
  · obtain ⟨t₁, C, L, h⟩ := exists_start Hyp.regLog hd hE hR hH hell
    let f := confEmb d h.mem
    have hf : MeasurableEmbedding f := (measurable_conf h.mem).measurableEmbedding f.injective
    have hX' : IsPoissonProcess h.toReg.μ Pr fun ω => f '' X ω :=
      hX.image (measurable_conf h.mem) f.injective fun _ hA => vol_conf h.mem hA
    let e : ∀ ω, X ω ≃ᵐ f '' X ω := fun ω => hf.equivImage (X ω)
    have he : ∀ ω a b, e ω a ≤ e ω b ↔ a ≤ b := fun ω a b => f.le_iff_le
    have he' : ∀ ω a b, (e ω).symm a ≤ (e ω).symm b ↔ a ≤ b := fun ω a b => by
      rw [← he, (e ω).apply_symm_apply, (e ω).apply_symm_apply]
    filter_upwards [regBirth d hd h.toReg (h.blur_lt_top_iff.1 hb) Ω Pr _ hX'] with ω h1
    obtain ⟨m, hm, hm'⟩ := h1
    exact ⟨_, isOrderInvariant_map (e ω).symm (he' ω) hm, isFaithful_map (e ω).symm hm'⟩
  · exact (hb.ne (Hyp.unboundedBlur d hd E hE hR hell)).elim

end UniverseBirth
