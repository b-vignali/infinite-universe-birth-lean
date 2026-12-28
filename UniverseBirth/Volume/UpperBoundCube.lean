/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.UpperBoundBoxes

/-!
# Upper bound for one cube, conclusion
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω}
  {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr'] {μ : Measure (Mink d)}
  {X : Ω → Set (Mink d)} {P : Ω' → Set (Mink d)}

/-- A cutoff function. -/
structure Cutoff (χ : Mink d → ℝ) : Prop where
  meas : Measurable χ
  nonneg : ∀ w, 0 ≤ χ w
  le_one : ∀ w, χ w ≤ 1
  integrable : Integrable χ
  pos : 0 < ∫ w, χ w

lemma abs_boxFun_le (b : Bounds (Mink d) m) (w : Mink d) (p : ℕ × (ℕ → Mink d)) :
    |boxFun b w p| ≤ m * ((range fun i : Fin p.1 => p.2 i).ncard : ℝ) ^ 2 :=
  (b.comp (shiftBy w) (shiftBy w).monotone).abs_logVol_le (finite_range _)

/-- The half-sum of two pairs of bounds. -/
lemma half_log_Zb_le {M : Type*} [PartialOrder M] {S : Set M} (hS : S.Finite) {l₁ s₁ l₂ s₂ : M → ℝ}
    (h1 : 0 < Zb S l₁ s₁) (h2 : 0 < Zb S l₂ s₂) :
    (Real.log (Zb S l₁ s₁) + Real.log (Zb S l₂ s₂)) / 2 ≤
      Real.log (Zb S (fun x => 1 / 2 * l₁ x + 1 / 2 * l₂ x) (fun x => 1 / 2 * s₁ x + 1 / 2 * s₂ x)) ∧
    0 < Zb S (fun x => 1 / 2 * l₁ x + 1 / 2 * l₂ x) (fun x => 1 / 2 * s₁ x + 1 / 2 * s₂ x) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have a : (l₁, s₁) ∈ {p : (M → ℝ) × (M → ℝ) | 0 < Zb S p.1 p.2} := h1
  have b : (l₂, s₂) ∈ {p : (M → ℝ) × (M → ℝ) | 0 < Zb S p.1 p.2} := h2
  have h3 := (concaveOn_log_Zb hS).2 a b hhalf hhalf (by norm_num)
  have h4 := (concaveOn_log_Zb hS).1 a b hhalf hhalf (by norm_num)
  simp only [smul_eq_mul] at h3
  refine ⟨?_, h4⟩
  rw [show ∀ a b : ℝ, (a + b) / 2 = 1 / 2 * a + 1 / 2 * b from fun a b => by ring]
  exact h3

/-- The probability measure of density `χ / ∫ χ`. -/
noncomputable def cutoffProb (χ : Mink d → ℝ) : Measure (Mink d) :=
  volume.withDensity fun w => ENNReal.ofReal (χ w / ∫ w, χ w)

namespace Cutoff

variable {χ : Mink d → ℝ} (hχ : Cutoff χ)

include hχ

lemma integral_prob (f : Mink d → ℝ) :
    ∫ w, f w ∂cutoffProb χ = (∫ w, χ w)⁻¹ * ∫ w, χ w * f w := by
  have hc0 := hχ.pos
  set c := ∫ w, χ w with hc
  rw [cutoffProb, integral_withDensity_eq_integral_toReal_smul (hχ.meas.div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change (ENNReal.ofReal (χ w / c)).toReal • f w = c⁻¹ * (χ w * f w)
  rw [ENNReal.toReal_ofReal (div_nonneg (hχ.nonneg w) hc0.le), smul_eq_mul]
  ring

lemma isProb : IsProbabilityMeasure (cutoffProb χ) := ⟨by
  have hc0 := hχ.pos
  rw [cutoffProb, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hχ.integrable.div_const _)
      (Filter.Eventually.of_forall fun w => div_nonneg (hχ.nonneg w) hc0.le),
    integral_div, div_self hc0.ne', ENNReal.ofReal_one]⟩

/-- Averages over the reflected positions. -/
lemma sym_avg {T ℓ err : ℝ}
    (hsym : ∀ y : EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ Ioo (-(ℓ / 2)) (ℓ / 2)) →
      ∫ w, |(χ (w - space y) + χ (w + space y)) / 2 - χ w| ≤ err * ∫ w, χ w)
    {f : Mink d → ℝ} (hf : Measurable f) (hb : ∀ w, 0 ≤ f w ∧ f w ≤ 1) {x : Mink d}
    (hx : x ∈ box T ℓ) :
    |(∫ w, f (w + x) ∂cutoffProb χ + ∫ w, f (w + mirror x) ∂cutoffProb χ) / 2 -
      ∫ w, f (w + time x.t) ∂cutoffProb χ| ≤ err := by
  have hν := hχ.integral_prob
  have hc0 := hχ.pos
  set c := ∫ w, χ w with hc
  have hbχ : ∀ {f : Mink d → ℝ}, Measurable f → (∀ w, 0 ≤ f w ∧ f w ≤ 1) → ∀ {g : Mink d → ℝ},
      Integrable g → Integrable fun w => g w * f w := fun hf hb g hg =>
    hg.mul_bdd (c := 1) hf.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hb w).1]; exact (hb w).2)
  have hft : Measurable fun w => f (w + time x.t) := hf.comp (measurable_add_const _)
  have hbt : ∀ w, 0 ≤ f (w + time x.t) ∧ f (w + time x.t) ≤ 1 := fun w => hb _
  have e1 : ∫ w, f (w + x) ∂cutoffProb χ = c⁻¹ * ∫ w, χ (w - space x.x) * f (w + time x.t) := by
    rw [hν, ← integral_add_right_eq_self (μ := volume) (fun w => χ (w - space x.x) *
      f (w + time x.t)) (space x.x)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    change χ w * f (w + x) = χ (w + space x.x - space x.x) * f (w + space x.x + time x.t)
    rw [add_sub_cancel_right, add_assoc, add_comm (space x.x), ← eq_time_add_space]
  have e2 : ∫ w, f (w + mirror x) ∂cutoffProb χ = c⁻¹ * ∫ w, χ (w + space x.x) * f (w + time x.t) := by
    rw [hν, ← integral_sub_right_eq_self (μ := volume) (fun w => χ (w + space x.x) *
      f (w + time x.t)) (space x.x)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    change χ w * f (w + mirror x) = χ (w - space x.x + space x.x) * f (w - space x.x + time x.t)
    rw [sub_add_cancel, mirror_eq]; congr 2; abel
  have i1 : Integrable fun w => χ (w - space x.x) := hχ.integrable.comp_sub_right _
  have i2 : Integrable fun w => χ (w + space x.x) := hχ.integrable.comp_add_right _
  have e3 : (∫ w, f (w + x) ∂cutoffProb χ + ∫ w, f (w + mirror x) ∂cutoffProb χ) / 2 - ∫ w, f (w + time x.t) ∂cutoffProb χ =
      c⁻¹ * ∫ w, ((χ (w - space x.x) + χ (w + space x.x)) / 2 - χ w) * f (w + time x.t) := by
    rw [e1, e2, hν]
    have h1 := hbχ hft hbt i1
    have h2 := hbχ hft hbt i2
    have h3 := hbχ hft hbt hχ.integrable
    have e4 : ∫ w, ((χ (w - space x.x) + χ (w + space x.x)) / 2 - χ w) * f (w + time x.t) =
        ((∫ w, χ (w - space x.x) * f (w + time x.t)) + ∫ w, χ (w + space x.x) * f (w + time x.t)) / 2
          - ∫ w, χ w * f (w + time x.t) := by
      rw [← integral_add h1 h2, ← integral_div]
      refine Eq.trans ?_ (integral_sub ((h1.add h2).div_const 2) h3)
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only; ring
    rw [e4]; ring
  have hd : Integrable fun w => (χ (w - space x.x) + χ (w + space x.x)) / 2 - χ w :=
    ((i1.add i2).div_const 2).sub hχ.integrable
  rw [e3, abs_mul, abs_of_pos (inv_pos.2 hc0), inv_mul_le_iff₀ hc0, mul_comm c]
  refine le_trans ?_ (hsym x.x hx.2)
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun w => abs_nonneg _) hd.abs
    (Filter.Eventually.of_forall fun w => ?_))
  change |_ * _| ≤ |_|
  rw [abs_mul, abs_of_nonneg (hbt w).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hbt w).2

end Cutoff

section Main

variable (b : Bounds (Mink d) m) (hl : Measurable b.lo) (hh : Measurable b.hi) {χ : Mink d → ℝ}

include hl hh

lemma integrable_boxMean (hP : IsPoissonProcess volume Pr' P) {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    (hχ : Cutoff χ) :
    Measurable (b.boxMean Pr' P T ℓ) ∧ Integrable (fun w => χ w * b.boxMean Pr' P T ℓ w) := by
  obtain ⟨Q, hQ, -, hn, hg, -, -⟩ := exists_model b hl hh hP hT hℓ
  have hm : Measurable (b.boxMean Pr' P T ℓ) := by
    have h1 : b.boxMean Pr' P T ℓ = fun w => ∫ p, boxFun b w p ∂Q := funext hg
    rw [h1]
    exact ((measurable_boxFun b hl hh).stronglyMeasurable.integral_prod_right).measurable
  refine ⟨hm, ?_⟩
  refine (hχ.integrable.mul_const (∫ p : ℕ × (ℕ → Mink d),
    m * ((range fun i : Fin p.1 => p.2 i).ncard : ℝ) ^ 2 ∂Q)).mono'
    (hχ.meas.mul hm).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ.nonneg w), hg]
  refine mul_le_mul_of_nonneg_left ?_ (hχ.nonneg w)
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _)
    (hn.const_mul _) (Filter.Eventually.of_forall fun p => abs_boxFun_le b w p)

/-- **Average over the positions of the boxes.** -/
theorem mean_le_average (hX : IsPoissonProcess μ Pr X) [NullSingletonClass μ] {Q : Set (Mink d)}
    (hQm : MeasurableSet Q) (hQf : μ Q < ∞) (hμ : ∀ A ⊆ Q, MeasurableSet A → volume A ≤ μ A)
    (hP : IsPoissonProcess volume Pr' P) {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) (hχ : Cutoff χ)
    (hsupp : ∀ w, χ w ≠ 0 → ∀ z ∈ box T ℓ, w + z ∈ Q) :
    (T * ℓ ^ d) * ∫ ω, b.logVol (X ω ∩ Q) ∂Pr ≤ ∫ w, χ w * b.boxMean Pr' P T ℓ w := by
  classical
  obtain ⟨hgm, hgi⟩ := integrable_boxMean b hl hh hP hT hℓ hχ
  have hF := b.lawF Mink.measurableSet_le' hl hh
  have hg0 : ∀ w, b.boxMean Pr' P T ℓ w ≤ 0 := fun w => by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hP.ae_finite (measurableSet_box T ℓ) (volume_box_lt_top T ℓ)] with ω hω
    exact (b.comp (shiftBy w) (shiftBy w).monotone).logVol_nonpos hω
  set A := ∫ ω, b.logVol (X ω ∩ Q) ∂Pr
  have hA0 : A ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hX.ae_finite hQm hQf] with ω hω
    exact b.logVol_nonpos hω
  have key : ∀ a : Mink d, ∀ s : Finset (Idx d), ∑ k ∈ s,
      ENNReal.ofReal (-(χ (tile T ℓ k + a) * b.boxMean Pr' P T ℓ (tile T ℓ k + a)))
        ≤ ENNReal.ofReal (-A) := by
    intro a s
    have hpos : ∀ w, 0 ≤ -(χ w * b.boxMean Pr' P T ℓ w) := fun w =>
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hχ.nonneg w) (hg0 w))
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hpos _]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_neg_distrib, neg_le_neg_iff]
    let s' := s.filter fun k => χ (tile T ℓ k + a) ≠ 0
    have hs' : ∀ k ∈ s', ∀ z ∈ box T ℓ, tile T ℓ k + a + z ∈ Q := fun k hk =>
      hsupp _ (Finset.mem_filter.1 hk).2
    let B : Idx d → Set (Mink d) := fun k => shiftBy (tile T ℓ k + a) '' box T ℓ
    have hBQ : ∀ k ∈ s', B k ⊆ Q := by rintro k hk _ ⟨z, hz, rfl⟩; exact hs' k hk z hz
    have hBm : ∀ k, MeasurableSet (B k) := fun k =>
      (measurableEmbedding_addLeft (tile T ℓ k + a)).measurableSet_image.2 (measurableSet_box T ℓ)
    have hBd : ∀ j ∈ s', ∀ k ∈ s', j ≠ k → Disjoint (B j) (B k) := by
      intro j _ k _ hjk
      refine (disjoint_tiles hT hℓ a hjk).mono ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        change tile T ℓ j + a + z - (tile T ℓ j + a) ∈ halfBox T ℓ
        rw [add_sub_cancel_left]; exact box_subset_halfBox T ℓ hz
      · rintro _ ⟨z, hz, rfl⟩
        change tile T ℓ k + a + z - (tile T ℓ k + a) ∈ halfBox T ℓ
        rw [add_sub_cancel_left]; exact box_subset_halfBox T ℓ hz
    have hi : ∀ k ∈ s', Integrable (fun ω => b.logVol (X ω ∩ B k)) Pr := fun k hk =>
      b.integrable_logVol hF hX (hBm k) (lt_of_le_of_lt (measure_mono (hBQ k hk)) hQf)
    calc A ≤ ∫ ω, ∑ k ∈ s', b.logVol (X ω ∩ B k) ∂Pr := by
          refine integral_mono_ae (b.integrable_logVol hF hX hQm hQf) (integrable_finsetSum _ hi) ?_
          filter_upwards [hX.ae_finite hQm hQf] with ω hω
          refine (b.logVol_le_sum s' B hBd hω).trans_eq (Finset.sum_congr rfl fun k hk => ?_)
          rw [inter_assoc, inter_eq_right.2 (hBQ k hk)]
      _ = ∑ k ∈ s', ∫ ω, b.logVol (X ω ∩ B k) ∂Pr := integral_finsetSum _ hi
      _ ≤ ∑ k ∈ s', χ (tile T ℓ k + a) * b.boxMean Pr' P T ℓ (tile T ℓ k + a) := by
          refine Finset.sum_le_sum fun k hk => ?_
          refine (mean_box_le b hl hh hX hQf hμ hP (hs' k hk)).trans ?_
          have h1 := hg0 (tile T ℓ k + a)
          have h2 := hχ.le_one (tile T ℓ k + a)
          nlinarith
      _ = _ := by
          refine Finset.sum_filter_of_ne fun k _ hk h0 => hk ?_
          rw [h0, zero_mul]
  have h1 := lintegral_le_of_tiles hT hℓ (hχ.meas.mul hgm).neg.ennreal_ofReal key
  have h2 : volume (halfBox T ℓ : Set (Mink d)) = ENNReal.ofReal (T * ℓ ^ d) := by
    rw [volume_halfBox, ENNReal.ofReal_mul hT.le, ENNReal.ofReal_pow hℓ.le]
  have h3 : 0 ≤ T * ℓ ^ d := by positivity
  rw [h2, ← ENNReal.ofReal_mul h3] at h1
  have h4 := ofReal_integral_eq_lintegral_ofReal hgi.neg (Filter.Eventually.of_forall fun w =>
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hχ.nonneg w) (hg0 w)))
  have h5 : ENNReal.ofReal (∫ w, -(χ w * b.boxMean Pr' P T ℓ w)) ≤ ENNReal.ofReal (T * ℓ ^ d * -A) :=
    h4.trans_le h1
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg h3 (neg_nonneg.2 hA0)), integral_neg] at h5
  linarith

omit hl hh in
lemma boxFun_mirror (w : Mink d) (p : ℕ × (ℕ → Mink d)) :
    ((b.comp (shiftBy w) (shiftBy w).monotone).comp mirror mirror.monotone).logVol
      (range fun i : Fin p.1 => p.2 i) = boxFun b w (p.1, fun i => mirror (p.2 i)) := by
  rw [Bounds.logVol_comp, ← range_comp]; rfl

omit hl hh in
lemma boxFun_mirror_eq (w : Mink d) (p : ℕ × (ℕ → Mink d)) :
    boxFun b w (p.1, fun i => mirror (p.2 i)) =
      Real.log (Zb (range fun i : Fin p.1 => p.2 i) (fun x => (b.lo (w + mirror x) : ℝ) / m)
        (fun x => (b.hi (w + mirror x) : ℝ) / m)) := (boxFun_mirror b w p).symm

omit hl hh in
/-- The averages of two monotone functions between which the labels lie. -/
lemma sym_bounds (ν : Measure (Mink d)) [IsProbabilityMeasure ν] {T ℓ err : ℝ} (hT : 0 < T)
    (herr : 0 < err)
    (havg : ∀ {f : Mink d → ℝ}, Measurable f → (∀ w, 0 ≤ f w ∧ f w ≤ 1) → ∀ x ∈ box T ℓ,
      |(∫ w, f (w + x) ∂ν + ∫ w, f (w + mirror x) ∂ν) / 2 - ∫ w, f (w + time x.t) ∂ν| ≤ err)
    {L S : Mink d → ℝ} (hLm : Measurable L) (hSm : Measurable S) (hLb : ∀ w, 0 ≤ L w ∧ L w ≤ 1)
    (hSb : ∀ w, 0 ≤ S w ∧ S w ≤ 1) (hLS : ∀ w, L w ≤ S w) (hLmono : Monotone L)
    (hSmono : Monotone S) :
    0 < ∫ w, (S (w + time T) - L w) ∂ν + 2 * err ∧ ∀ x ∈ box T ℓ,
      ∫ w, L w ∂ν - err ≤ (1 / 2 : ℝ) * (∫ w, L (w + x) ∂ν) + (1 / 2 : ℝ) * ∫ w, L (w + mirror x) ∂ν ∧
      (1 / 2 : ℝ) * (∫ w, S (w + x) ∂ν) + (1 / 2 : ℝ) * (∫ w, S (w + mirror x) ∂ν) ≤
        ∫ w, L w ∂ν - err + (∫ w, (S (w + time T) - L w) ∂ν + 2 * err) := by
  have hbi : ∀ {f : Mink d → ℝ}, Measurable f → (∀ w, 0 ≤ f w ∧ f w ≤ 1) → Integrable f ν :=
    fun hf hb => Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hb w).1]; exact (hb w).2)
  have htime : ∀ (w : Mink d) {s s' : ℝ}, s ≤ s' → w + time s ≤ w + time s' := fun w s s' h => by
    change ‖(w.x + 0) - (w.x + 0)‖ ≤ (w.t + s') - (w.t + s)
    rw [sub_self, norm_zero]; linarith
  have htime0 : ∀ w : Mink d, w + time 0 = w := fun w => Mink.ext (add_zero _) (add_zero _)
  have hShift : Integrable (fun w => S (w + time T)) ν :=
    hbi (hSm.comp (measurable_add_const _)) fun w => hSb _
  have hWe : ∫ w, (S (w + time T) - L w) ∂ν = ∫ w, S (w + time T) ∂ν - ∫ w, L w ∂ν :=
    integral_sub hShift (hbi hLm hLb)
  rw [hWe]
  refine ⟨?_, fun x hx => ⟨?_, ?_⟩⟩
  · have : ∫ w, L w ∂ν ≤ ∫ w, S (w + time T) ∂ν :=
      integral_mono (hbi hLm hLb) hShift fun w =>
        (hLS w).trans (hSmono (by have := htime w hT.le; rwa [htime0] at this))
    linarith
  · have h1 := (abs_le.1 (havg hLm hLb x hx)).1
    have h2 : ∫ w, L w ∂ν ≤ ∫ w, L (w + time x.t) ∂ν :=
      integral_mono (hbi hLm hLb) (hbi (hLm.comp (measurable_add_const _)) fun w => hLb _)
        fun w => hLmono (by have := htime w hx.1.1.le; rwa [htime0] at this)
    linarith
  · have h1 := (abs_le.1 (havg hSm hSb x hx)).2
    have h2 : ∫ w, S (w + time x.t) ∂ν ≤ ∫ w, S (w + time T) ∂ν :=
      integral_mono (hbi (hSm.comp (measurable_add_const _)) fun w => hSb _) hShift
        fun w => hSmono (htime w hx.1.2.le)
    linarith

/-- The mean over the positions, for a given set of points. -/
lemma inner_le (ν : Measure (Mink d)) [IsProbabilityMeasure ν] {T ℓ err W : ℝ} (hT : 0 < T)
    (herr : 0 < err)
    (havg : ∀ {f : Mink d → ℝ}, Measurable f → (∀ w, 0 ≤ f w ∧ f w ≤ 1) → ∀ x ∈ box T ℓ,
      |(∫ w, f (w + x) ∂ν + ∫ w, f (w + mirror x) ∂ν) / 2 - ∫ w, f (w + time x.t) ∂ν| ≤ err)
    (hWe : W = ∫ w, (((b.hi (w + time T) : ℝ) - b.lo w) / m) ∂ν + 2 * err)
    {p : ℕ × (ℕ → Mink d)} (hp : (range fun i : Fin p.1 => p.2 i) ⊆ box T ℓ) :
    0 < W ∧ (∫ w, boxFun b w p ∂ν + ∫ w, boxFun b w (p.1, fun i => mirror (p.2 i)) ∂ν) / 2 ≤
      logZw W (range fun i : Fin p.1 => p.2 i) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast b.m_pos 0
  have hSb : ∀ w, 0 ≤ (b.hi w : ℝ) / m ∧ (b.hi w : ℝ) / m ≤ 1 := fun w => ⟨by positivity, by
    rw [div_le_one hm]; exact_mod_cast b.le w⟩
  have hLS : ∀ w, (b.lo w : ℝ) / m ≤ (b.hi w : ℝ) / m := fun w => div_le_div_of_nonneg_right
    (by exact_mod_cast (Nat.le_succ _).trans (b.lt w)) hm.le
  obtain ⟨hW, hsb⟩ := sym_bounds ν (L := fun w => (b.lo w : ℝ) / m) (S := fun w => (b.hi w : ℝ) / m)
    hT herr havg (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hl).div_const _)
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hh).div_const _)
    (fun w => ⟨by positivity, (hLS w).trans (hSb w).2⟩) hSb hLS
    (fun x y h => div_le_div_of_nonneg_right (by exact_mod_cast b.lo_mono h) hm.le)
    (fun x y h => div_le_div_of_nonneg_right (by exact_mod_cast b.hi_mono h) hm.le)
  simp only [sub_div] at hWe
  rw [← hWe] at hW hsb
  refine ⟨hW, ?_⟩
  have hF : (range fun i : Fin p.1 => p.2 i).Finite := finite_range _
  have r1 : ∫ w, boxFun b w (p.1, fun i => mirror (p.2 i)) ∂ν = ∫ w,
      Real.log (Zb (range fun i : Fin p.1 => p.2 i) (fun x => (b.lo (w + mirror x) : ℝ) / m)
        (fun x => (b.hi (w + mirror x) : ℝ) / m)) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun w => boxFun_mirror_eq b w p)
  have r2 : ∫ w, boxFun b w p ∂ν = ∫ w,
      Real.log (Zb (range fun i : Fin p.1 => p.2 i) (fun x => (b.lo (w + x) : ℝ) / m)
        (fun x => (b.hi (w + x) : ℝ) / m)) ∂ν := rfl
  rw [r1, r2]
  clear r1 r2
  generalize (range fun i : Fin p.1 => p.2 i) = F at *
  have j1 := integral_log_Zb_le ν hF (m := m) (lo := fun w x => b.lo (w + x))
    (hi := fun w x => b.hi (w + x)) (fun x => hl.comp (measurable_add_const x))
    (fun x => hh.comp (measurable_add_const x))
    (fun w x => (Nat.le_succ _).trans ((b.lt _).trans (b.le _))) (fun w x => b.le _)
    (fun w => (b.comp (shiftBy w) (shiftBy w).monotone).vol_pos hF)
  have j2 := integral_log_Zb_le ν hF (m := m) (lo := fun w x => b.lo (w + mirror x))
    (hi := fun w x => b.hi (w + mirror x)) (fun x => hl.comp (measurable_add_const _))
    (fun x => hh.comp (measurable_add_const _))
    (fun w x => (Nat.le_succ _).trans ((b.lt _).trans (b.le _))) (fun w x => b.le _)
    (fun w => ((b.comp (shiftBy w) (shiftBy w).monotone).comp mirror mirror.monotone).vol_pos hF)
  have j4 := half_log_Zb_le hF j1.2 j2.2
  have j6 := Real.log_le_log j4.2 (Zb_mono (l' := fun _ => ∫ w, (b.lo w : ℝ) / m ∂ν - err)
    (s' := fun _ => ∫ w, (b.lo w : ℝ) / m ∂ν - err + W) (fun x hx => (hsb x (hp hx)).1)
    fun x hx => (hsb x (hp hx)).2)
  rw [Zb_const hF _ hW] at j6
  refine le_trans ?_ (j4.1.trans j6)
  exact div_le_div_of_nonneg_right (add_le_add j1.1 j2.1) zero_le_two

/-- The averaged bounds in a box. `W` is the length of the interval of labels. -/
theorem average_le (hP : IsPoissonProcess volume Pr' P) {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    (hχ : Cutoff χ) {err : ℝ} (herr : 0 < err)
    (hsym : ∀ y : EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ Ioo (-(ℓ / 2)) (ℓ / 2)) →
      ∫ w, |(χ (w - space y) + χ (w + space y)) / 2 - χ w| ≤ err * ∫ w, χ w) :
    ∫ w, χ w * b.boxMean Pr' P T ℓ w ≤ (∫ w, χ w) * ((T * ℓ ^ d) *
      Real.log ((∫ w, χ w)⁻¹ * (∫ w, χ w * (((b.hi (w + time T) : ℝ) - b.lo w) / m)) + 2 * err) +
        ∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr') := by
  have := hχ.isProb
  have hν := hχ.integral_prob
  have hc0 := hχ.pos
  set c := ∫ w, χ w with hc
  set ν := cutoffProb χ
  set W := c⁻¹ * (∫ w, χ w * (((b.hi (w + time T) : ℝ) - b.lo w) / m)) + 2 * err with hW
  have hWe : W = ∫ w, (((b.hi (w + time T) : ℝ) - b.lo w) / m) ∂ν + 2 * err := by rw [hν]
  obtain ⟨Q, hQ, hbox, hn, hg, hg', hlog⟩ := exists_model b hl hh hP hT hℓ
  have inner := fun (p : ℕ × (ℕ → Mink d)) (hp : (range fun i : Fin p.1 => p.2 i) ⊆ box T ℓ) => inner_le b hl hh ν (ℓ := ℓ) (p := p) hT herr
    (fun hf hb x hx => hχ.sym_avg hsym hf hb hx) hWe hp
  have hW0 : 0 < W := by
    obtain ⟨p, hp⟩ := hbox.exists
    exact (inner p hp).1
  let f₁ : Mink d → ℕ × (ℕ → Mink d) → ℝ := boxFun b
  let f₂ : Mink d → ℕ × (ℕ → Mink d) → ℝ := fun w p => boxFun b w (p.1, fun i => mirror (p.2 i))
  have hm1 : Measurable (Function.uncurry f₁) := measurable_boxFun b hl hh
  have hm2 : Measurable (Function.uncurry f₂) := by
    refine (measurable_boxFun b hl hh).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun i => ?_)))
    exact measurePreserving_mirror.measurable.comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hb2 : ∀ w p, |f₂ w p| ≤ m * ((range fun i : Fin p.1 => p.2 i).ncard : ℝ) ^ 2 := fun w p => by
    change |boxFun b w (p.1, fun i => mirror (p.2 i))| ≤ _
    rw [← boxFun_mirror b]
    exact ((b.comp (shiftBy w) (shiftBy w).monotone).comp mirror mirror.monotone).abs_logVol_le
      (finite_range _)
  have hdom : Integrable (fun q : Mink d × (ℕ × (ℕ → Mink d)) =>
      (m : ℝ) * ((range fun i : Fin q.2.1 => q.2.2 i).ncard : ℝ) ^ 2) (ν.prod Q) :=
    (hn.const_mul (m : ℝ)).comp_snd ν
  have hi1 : Integrable (Function.uncurry f₁) (ν.prod Q) :=
    hdom.mono' hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun q => abs_boxFun_le b q.1 q.2)
  have hi2 : Integrable (Function.uncurry f₂) (ν.prod Q) :=
    hdom.mono' hm2.aestronglyMeasurable (Filter.Eventually.of_forall fun q => hb2 q.1 q.2)
  have e0 : ∀ w, b.boxMean Pr' P T ℓ w = (∫ p, f₁ w p ∂Q + ∫ p, f₂ w p ∂Q) / 2 := fun w => by
    have h1 := hg w
    have h2 : b.boxMean Pr' P T ℓ w = ∫ p, f₂ w p ∂Q :=
      (hg' w).trans (integral_congr_ae (Filter.Eventually.of_forall fun p => boxFun_mirror b w p))
    change _ = ∫ p, f₁ w p ∂Q at h1
    linarith
  have e1 : ∫ w, χ w * b.boxMean Pr' P T ℓ w = c * ∫ w, b.boxMean Pr' P T ℓ w ∂ν := by
    rw [hν, mul_inv_cancel_left₀ hc0.ne']
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ hc0.le
  have hκ : (volume (box T ℓ : Set (Mink d))).toReal = T * ℓ ^ d := by
    rw [volume_box, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hT.le,
      ENNReal.toReal_ofReal hℓ.le]
  have hlogW := hlog W hW0
  rw [hκ] at hlogW
  rw [← hlogW.2]
  calc ∫ w, b.boxMean Pr' P T ℓ w ∂ν = (∫ w, ∫ p, f₁ w p ∂Q ∂ν + ∫ w, ∫ p, f₂ w p ∂Q ∂ν) / 2 := by
        simp only [e0]
        rw [integral_div]
        congr 1
        exact integral_add hi1.integral_prod_left hi2.integral_prod_left
    _ = (∫ p, ∫ w, f₁ w p ∂ν ∂Q + ∫ p, ∫ w, f₂ w p ∂ν ∂Q) / 2 := by
        rw [integral_integral_swap hi1, integral_integral_swap hi2]
    _ = ∫ p, (∫ w, f₁ w p ∂ν + ∫ w, f₂ w p ∂ν) / 2 ∂Q := by
        rw [integral_div]
        congr 1
        exact (integral_add hi1.integral_prod_right hi2.integral_prod_right).symm
    _ ≤ _ := by
        refine integral_mono_ae ((hi1.integral_prod_right.add hi2.integral_prod_right).div_const 2)
          hlogW.1 ?_
        filter_upwards [hbox] with p hp
        exact (inner p hp).2

end Main

end UniverseBirth
