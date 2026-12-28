/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.OneCode

/-!
# One code: with a large probability
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

section Count

variable {M : Type*} [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
  [IsProbabilityMeasure Pr] {μ : Measure M} {X : Ω → Set M}

/-- Too many points in a set: unlikely. -/
lemma count_tail (hX : IsPoissonProcess μ Pr X) {W : Set M} (hW : MeasurableSet W) (hf : μ W < ∞)
    {c R h : ℝ} (hc : (μ W).toReal ≤ c) (hcR : (μ W).toReal ≤ R) (hh : 0 ≤ h) (hhR : h ≤ R) (hR : 0 < R) :
    Pr.real {ω | c + h ≤ (X ω ∩ W).ncard} ≤ 2 * Real.exp (-(h ^ 2 / (4 * R))) := by
  refine le_trans ?_ (poisson_tail (μ W).toNNReal hcR hh hhR hR)
  rw [← map_ncard hX hW hf, map_measureReal_apply (measurable_ncard hX hW) (by measurability)]
  refine measureReal_mono fun ω hω => ?_
  change h ≤ |((X ω ∩ W).ncard : ℝ) - (μ W).toReal|
  have h1 : c + h ≤ ((X ω ∩ W).ncard : ℝ) := hω
  exact le_trans (by linarith) (le_abs_self _)

end Count

namespace Setup

variable {s : Setup d} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- All the errors. -/
noncomputable def err (s : Setup d) (Rr h : ℝ) : ℝ :=
  s.errMean + 10 * h * Real.log (s.m * (2 * Rr)) + 10 * h * Real.log (s.m' * (2 * Rr)) +
    (2 * s.ϱ₁ * (s.bandVol + s.lostVol) + h) * Real.log (2 * Rr)

/-- **One code, with a large probability.** -/
theorem Means.likely [NullSingletonClass s.μ] {b : Bounds (Mink d) s.m} (hb : Fine s b)
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess s.μ Pr X) {e : ℝ} {b' : Bounds (Mink d) s.m'}
    {G K W : Set (Mink d)} (H : s.Means b Pr X e b' G K W) {Rr h : ℝ}
    (hDf : s.μ s.D < ∞) (hR : (s.μ s.D).toReal ≤ Rr) (hR2 : 2 ≤ Rr) (hh : 1 ≤ h) (hhR : h ≤ Rr)
    (hp : 4 * Real.exp (-(h ^ 2 / (4 * Rr))) * (1300 * (s.m : ℝ) ^ 2 * Rr ^ 4) ≤ 1)
    (hp' : 4 * Real.exp (-(h ^ 2 / (4 * Rr))) * (1300 * (s.m' : ℝ) ^ 2 * Rr ^ 4) ≤ 1)
    (hBV : 0 ≤ s.bandVol + s.lostVol) :
    Pr.real {ω | -(s.γ * ∫ v, deficit b s.U s.𝒯 e v) + s.err Rr h <
      b.logVol (X ω ∩ s.D) - Real.log (Z (X ω ∩ s.D))} ≤ 12 * Real.exp (-(h ^ 2 / (4 * Rr))) := by
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast b.m_pos 0
  have hm1' : (1 : ℝ) ≤ s.m' := by exact_mod_cast b'.m_pos 0
  have hϱ₁ := s.nice.ϱ₁_pos
  have hGf : s.μ G < ∞ := (measure_mono H.G_sub).trans_lt hDf
  have hKf : s.μ K < ∞ := (measure_mono H.K_sub).trans_lt hGf
  have hWD := H.W_sub.trans inter_subset_left
  have hWf : s.μ W < ∞ := (measure_mono hWD).trans_lt hDf
  have le1 : ∀ {E : Set (Mink d)}, E ⊆ s.D → (s.μ E).toReal ≤ Rr := fun h =>
    (ENNReal.toReal_mono hDf.ne (measure_mono h)).trans hR
  have c1 := ((b.slowlyVarying measurableSet_le' hb.lo_meas hb.hi_meas).concentration hm1 hX H.G_meas
    hGf (le1 H.G_sub) hR2 hh hhR hp).2
  have c2 := ((b'.slowlyVarying measurableSet_le' H.lo_meas H.hi_meas).concentration hm1' hX H.K_meas
    hKf (le1 (H.K_sub.trans H.G_sub)) hR2 hh hhR hp').2
  have c3 := count_tail hX s.measD hDf hR hR (by linarith) hhR (by linarith)
  have hWm : (s.μ W).toReal ≤ 2 * s.ϱ₁ * (s.bandVol + s.lostVol) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (s.hμA W (H.W_sub.trans inter_subset_right) H.W_meas).trans ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * s.ϱ₁ by positivity)]
    exact mul_le_mul_right H.W_vol _
  have c4 := count_tail hX H.W_meas hWf hWm (le1 hWD) (by linarith : 0 ≤ h) hhR (by linarith)
  set E1 := {ω | 10 * h * Real.log (s.m * (2 * Rr)) ≤
    |b.logVol (X ω ∩ G) - ∫ ω', b.logVol (X ω' ∩ G) ∂Pr|}
  set E2 := {ω | 10 * h * Real.log (s.m' * (2 * Rr)) ≤
    |b'.logVol (X ω ∩ K) - ∫ ω', b'.logVol (X ω' ∩ K) ∂Pr|}
  set E3 := {ω | Rr + h ≤ ((X ω ∩ s.D).ncard : ℝ)}
  set E4 := {ω | 2 * s.ϱ₁ * (s.bandVol + s.lostVol) + h ≤ ((X ω ∩ W).ncard : ℝ)}
  set E5 := {ω | ¬ (X ω ∩ s.D).Finite}
  have c5 : Pr.real E5 = 0 := by
    rw [Measure.real, show Pr E5 = 0 from ae_iff.1 (hX.ae_finite s.measD hDf)]; rfl
  have hsub : {ω | -(s.γ * ∫ v, deficit b s.U s.𝒯 e v) + s.err Rr h <
      b.logVol (X ω ∩ s.D) - Real.log (Z (X ω ∩ s.D))} ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro ω hω
    by_contra hne
    simp only [mem_union, not_or] at hne
    obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hne
    have n5 : (X ω ∩ s.D).Finite := not_not.1 n5
    simp only [E1, mem_ofPred_eq, not_le] at n1
    simp only [E2, mem_ofPred_eq, not_le] at n2
    replace n1 := (abs_lt.1 n1).2
    replace n2 := (abs_lt.1 n2).1
    have n3 : ((X ω ∩ s.D).ncard : ℝ) ≤ 2 * Rr := by
      have : ((X ω ∩ s.D).ncard : ℝ) < Rr + h := not_le.1 n3
      linarith
    have n4 : ((X ω ∩ W).ncard : ℝ) ≤ 2 * s.ϱ₁ * (s.bandVol + s.lostVol) + h := (not_le.1 n4).le
    have hcmp := compare b b' (S := X ω ∩ s.D) (G := G) (K := K)
      (O := {v | s.U v - e ≤ b.lo v / s.m}) n5
      (disjoint_left.2 fun y hy hyO => by
        have h1 := H.good y hy
        have h2 : (b.lo y : ℝ) / s.m ≤ b.hi y / s.m := by
          gcongr; exact_mod_cast (by have := b.lt y; omega)
        have h3 : s.U y - e ≤ b.lo y / s.m := hyO
        linarith [s.ω_pos])
      H.K_sub (fun y hy => (H.good y (H.K_sub hy)).le.trans (H.low y hy))
      (fun x hx y hy hyx => (H.high y hy).trans
        ((sub_le_sub_right (s.monoU hyx) e).trans hx)) n3
    have e1 : ∀ {E : Set (Mink d)}, E ⊆ s.D → X ω ∩ s.D ∩ E = X ω ∩ E := fun h => by
      rw [inter_assoc, inter_eq_right.2 h]
    rw [e1 H.G_sub, e1 (H.K_sub.trans H.G_sub)] at hcmp
    have e2 : ((X ω ∩ s.D) \ ({v | s.U v - e ≤ b.lo v / s.m} ∪ K)).ncard ≤ (X ω ∩ W).ncard := by
      refine ncard_le_ncard ?_ (n5.subset (inter_subset_inter_right _ hWD))
      rintro v ⟨⟨hv1, hv2⟩, hv3⟩
      refine ⟨hv1, ?_⟩
      rcases H.cover v hv2 with h | h | h
      · exact h
      · exact absurd (Or.inr h) hv3
      · exact absurd (Or.inl h) hv3
    have hlog : 0 ≤ Real.log (2 * Rr) := Real.log_nonneg (by linarith)
    have e3 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ).2 e2).trans n4) hlog
    have hω' : -(s.γ * ∫ v, deficit b s.U s.𝒯 e v) + s.err Rr h <
      b.logVol (X ω ∩ s.D) - Real.log (Z (X ω ∩ s.D)) := hω
    rw [err] at hω'
    have := H.mean
    linarith
  refine (measureReal_mono hsub).trans ?_
  have u1 := measureReal_union_le (μ := Pr) (E1 ∪ E2 ∪ E3 ∪ E4) E5
  have u2 := measureReal_union_le (μ := Pr) (E1 ∪ E2 ∪ E3) E4
  have u3 := measureReal_union_le (μ := Pr) (E1 ∪ E2) E3
  have u4 := measureReal_union_le (μ := Pr) E1 E2
  linarith

end Setup

end UniverseBirth
