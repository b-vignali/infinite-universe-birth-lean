/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.Grid
public import UniverseBirth.Volume.LowerBound
public import UniverseBirth.Volume.UpperBoundFrame

/-!
# The upper bound in a cube of the grid
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m : ℕ}

/-- Taylor's formula. -/
lemma Tame.taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {A B : ℝ} (h : Tame f f' A B) (hB : 0 ≤ B) (w y : E) :
    |f (w + y) - f w - f' w y| ≤ B * ‖y‖ ^ 2 := by
  have := (convex_closedBall w ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (f' := f')
    (φ := f' w) (C := B * ‖y‖) (fun x _ => (h.deriv x).hasFDerivWithinAt)
    (fun x hx => (h.lip x w).trans (mul_le_mul_of_nonneg_left (by
      rwa [Metric.mem_closedBall, dist_eq_norm] at hx) hB))
    (x := w) (y := w + y) (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by ring))

lemma Tame.symm_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {A B : ℝ} (h : Tame f f' A B) (hB : 0 ≤ B) (w y : E) :
    |(f (w - y) + f (w + y)) / 2 - f w| ≤ B * ‖y‖ ^ 2 := by
  have h1 := abs_le.1 (h.taylor hB w y)
  have h2 := abs_le.1 (h.taylor hB w (-y))
  rw [norm_neg, ← sub_eq_add_neg, map_neg] at h2
  exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- A template: a cutoff function supported in the box `box α α`. -/
structure Template (α δ B : ℝ) (χ : Mink d → ℝ) (χ' : Mink d → Mink d →L[ℝ] ℝ) : Prop where
  tame : ∃ A, Tame χ χ' A B
  B_nonneg : 0 ≤ B
  supp : ∀ z, χ z ≠ 0 → z ∈ shrunk α δ
  half : α ^ (d + 1) / 2 ≤ ∫ z, χ z
  α_pos : 0 < α
  δ_pos : 0 < δ

/-- The factor of a frame. -/
noncomputable def dil (d : ℕ) (ϱ : ℝ) : ℝ := ϱ ^ (-(1 : ℝ) / (d + 1))

lemma dil_pos {ϱ : ℝ} (h : 0 < ϱ) : 0 < dil d ϱ := Real.rpow_pos_of_pos h _

lemma frame_eq (ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) :
    frame ϱ p z = dil d ϱ • boost p z := by rw [frame, map_smul, dil]

/-- The box moved to `c`. -/
def boxAt (α : ℝ) (c : Mink d) : Set (Mink d) := {z | z - c ∈ box α α}

lemma measurableSet_boxAt (α : ℝ) (c : Mink d) : MeasurableSet (boxAt α c) :=
  (measurable_sub_const c) (measurableSet_box α α)

lemma volume_boxAt {α : ℝ} (hα : 0 < α) (c : Mink d) :
    volume (boxAt α c) = ENNReal.ofReal (α ^ (d + 1)) := by
  have h : volume (boxAt α c) = volume (box α α : Set (Mink d)) :=
    (measurePreserving_sub_right volume c).measure_preimage (measurableSet_box α α).nullMeasurableSet
  rw [h, volume_box, ← ENNReal.ofReal_pow hα.le, ← ENNReal.ofReal_mul hα.le, pow_succ']

namespace Template

variable {α δ B : ℝ} {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ} (h : Template α δ B χ χ')

include h

lemma continuous : Continuous χ := by
  obtain ⟨A, hA⟩ := h.tame
  exact continuous_iff_continuousAt.2 fun z => (hA.deriv z).continuousAt

lemma nonneg (z : Mink d) : 0 ≤ χ z := by obtain ⟨A, hA⟩ := h.tame; exact hA.nonneg z
lemma le_one (z : Mink d) : χ z ≤ 1 := by obtain ⟨A, hA⟩ := h.tame; exact hA.le_one z

lemma supp' (z : Mink d) (hz : χ z ≠ 0) : z ∈ box α α := by
  rw [← shrunk_zero]; exact shrunk_anti h.δ_pos.le (h.supp z hz)

lemma le_indicator (z : Mink d) : χ z ≤ (box α α).indicator (fun _ => 1) z := by
  by_cases hz : χ z = 0
  · rw [hz]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  · rw [indicator_of_mem (h.supp' z hz)]; exact h.le_one z

omit h in
lemma integrable_box (C : ℝ) : Integrable ((box α α : Set (Mink d)).indicator fun _ => C) :=
  (integrable_indicator_iff (measurableSet_box α α)).2 (integrableOn_const (volume_box_lt_top α α).ne)

lemma integrable : Integrable χ :=
  (integrable_box 1).mono' h.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (h.nonneg z)]; exact h.le_indicator z)

lemma mass_pos : 0 < ∫ z, χ z := by
  have := h.half; have := h.α_pos
  have : 0 < α ^ (d + 1) / 2 := by positivity
  linarith

lemma integral_box : ∫ z, (box α α : Set (Mink d)).indicator (fun _ => (1 : ℝ)) z = α ^ (d + 1) := by
  have h1 := h.α_pos
  rw [integral_indicator (measurableSet_box α α), setIntegral_const, Measure.real, volume_box,
    ← ENNReal.ofReal_pow h1.le, ← ENNReal.ofReal_mul h1.le, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_one, pow_succ']

lemma mass_le : ∫ z, χ z ≤ α ^ (d + 1) := by
  rw [← h.integral_box]
  exact integral_mono h.integrable (integrable_box 1) h.le_indicator

lemma cutoff (c : Mink d) : Cutoff fun v => χ (v - c) where
  meas := h.continuous.measurable.comp (measurable_sub_const c)
  nonneg v := h.nonneg _
  le_one v := h.le_one _
  integrable := h.integrable.comp_sub_right c
  pos := by rw [integral_sub_right_eq_self χ c]; exact h.mass_pos

/-- The defect of symmetry. -/
lemma symm_le (c y : Mink d) (hy : ‖y‖ ≤ δ) :
    ∫ w, |(χ (w - y - c) + χ (w + y - c)) / 2 - χ (w - c)| ≤ 2 * B * ‖y‖ ^ 2 * ∫ w, χ (w - c) := by
  obtain ⟨A, hA⟩ := h.tame
  have hmem : ∀ z e : Mink d, ‖e‖ ≤ δ → z ∈ shrunk α δ → z + e ∈ box α α := by
    intro z e he hz
    have h1 : |e.t| ≤ δ := (norm_fst_le (e : ℝ × EuclideanSpace ℝ (Fin d))).trans he
    have h2 : ∀ i, |e.x i| ≤ δ := fun i => (abs_apply_le e.x i).trans
      ((norm_snd_le (e : ℝ × EuclideanSpace ℝ (Fin d))).trans he)
    refine ⟨⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · have := (abs_le.1 h1).1; have := hz.1.1; rw [t_add]; linarith
    · have := (abs_le.1 h1).2; have := hz.1.2; rw [t_add]; linarith
    · have := (abs_le.1 (h2 i)).1; have := (hz.2 i).1
      change _ < z.x i + e.x i; linarith
    · have := (abs_le.1 (h2 i)).2; have := (hz.2 i).2
      change z.x i + e.x i < _; linarith
  have hC : 0 ≤ B * ‖y‖ ^ 2 := mul_nonneg h.B_nonneg (sq_nonneg _)
  have e1 : ∀ w, w - y - c = (w - c) - y := fun w => by abel
  have e2 : ∀ w, w + y - c = (w - c) + y := fun w => by abel
  simp only [e1, e2]
  rw [integral_sub_right_eq_self (fun z => |(χ (z - y) + χ (z + y)) / 2 - χ z|) c,
    integral_sub_right_eq_self χ c]
  have h1 : ∀ z, |(χ (z - y) + χ (z + y)) / 2 - χ z| ≤
      (box α α : Set (Mink d)).indicator (fun _ => B * ‖y‖ ^ 2) z := by
    intro z
    by_cases hz : z ∈ box α α
    · rw [indicator_of_mem hz]; exact hA.symm_diff h.B_nonneg z y
    · rw [indicator_of_notMem hz]
      have a0 : χ z = 0 := by_contra fun h' => hz (h.supp' z h')
      have a1 : χ (z - y) = 0 := by_contra fun h' => hz (by
        have := hmem _ y hy (h.supp _ h'); rwa [sub_add_cancel] at this)
      have a2 : χ (z + y) = 0 := by_contra fun h' => hz (by
        have := hmem _ (-y) (by rwa [norm_neg]) (h.supp _ h'); rwa [add_neg_cancel_right] at this)
      rw [a0, a1, a2]; simp
  have hc := h.continuous
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
    (integrable_box _) (Filter.Eventually.of_forall h1)).trans ?_
  have h2 : ∫ z, (box α α : Set (Mink d)).indicator (fun _ => B * ‖y‖ ^ 2) z =
      B * ‖y‖ ^ 2 * α ^ (d + 1) := by
    rw [← h.integral_box, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ box α α <;> simp [hz])
  rw [h2]
  have := mul_le_mul_of_nonneg_left h.half hC
  linarith

end Template

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω}
  {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr'] {μ : Measure (Mink d)}
  {X : Ω → Set (Mink d)} {P : Ω' → Set (Mink d)}

/-- **Upper bound for one cube, linearized.** -/
theorem cube_upper {α δ B : ℝ} {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
    (hχ : Template α δ B χ χ') (b : Bounds (Mink d) m) (hl : Measurable b.lo) (hh : Measurable b.hi)
    (hX : IsPoissonProcess μ Pr X) [NullSingletonClass μ] (c : Mink d)
    (hQf : μ (boxAt α c) < ∞) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hμ : ∀ A ⊆ boxAt α c, MeasurableSet A → ENNReal.ofReal ϱ * volume A ≤ μ A)
    (hP : IsPoissonProcess volume Pr' P) (p : EuclideanSpace ℝ (Fin d)) {T ℓ r w : ℝ} (hT : 0 < T)
    (hℓ : 0 < ℓ) (hr0 : 0 < r) (hrδ : r ≤ δ) (hw : 0 < w)
    (hr : ∀ z : Mink d, z.t ∈ Icc 0 T → (∀ i, z.x i ∈ Icc (-(ℓ / 2)) (ℓ / 2)) → ‖frame ϱ p z‖ ≤ r) :
    (T * ℓ ^ d) * ∫ ω, b.logVol (X ω ∩ boxAt α c) ∂Pr ≤
      ϱ * (∫ v, χ v) * ((T * ℓ ^ d) * (Real.log w + 4 * (B + 1) * r ^ 2 / w) +
        ∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr') +
      (T * ℓ ^ d) * (ϱ / w * ((∫ v, χ (v - c) *
        (((b.hi (v + frame ϱ p (time T)) : ℝ) - b.lo v) / m)) - w * ∫ v, χ v)) := by
  have hB := hχ.B_nonneg
  have hI := hχ.mass_pos
  set I := ∫ v, χ v
  have hI' : ∫ v, χ (v - c) = I := integral_sub_right_eq_self χ c
  have hu := upper_cube (χ := fun v => χ (v - c)) b hl hh hX (measurableSet_boxAt α c) hQf hϱ hμ hP p
    hT hℓ (hχ.cutoff c) (fun w hw z hz => ?_) (err := 2 * (B + 1) * r ^ 2) (by positivity)
    (fun y hy => ?_)
  · rw [hI'] at hu
    set M := ∫ v, χ (v - c) * (((b.hi (v + frame ϱ p (time T)) : ℝ) - b.lo v) / m)
    have hM : 0 ≤ M := by
      refine integral_nonneg fun v => mul_nonneg (hχ.nonneg _) (div_nonneg ?_ (Nat.cast_nonneg _))
      have h0 : (0 : Mink d) ≤ time T := by
        change ‖(0 : EuclideanSpace ℝ (Fin d)) - 0‖ ≤ T - 0
        simpa using hT.le
      have h1 : v ≤ v + frame ϱ p (time T) := by
        have h2 := (frame_le_iff hϱ p).2 h0
        have h3 : frame ϱ p (0 : Mink d) = 0 := by rw [frame_eq, map_zero, smul_zero]
        rw [h3] at h2
        have := (shiftBy v).monotone h2
        rwa [shiftBy_apply, shiftBy_apply, add_zero] at this
      have h4 := b.hi_mono h1
      have h5 := b.lt v
      have : (b.lo v : ℝ) ≤ b.hi (v + frame ϱ p (time T)) := by exact_mod_cast (by omega)
      linarith
    have hx : 0 < I⁻¹ * M + 2 * (2 * (B + 1) * r ^ 2) := by positivity
    have hlog : Real.log (I⁻¹ * M + 2 * (2 * (B + 1) * r ^ 2)) ≤
        Real.log w + ((I⁻¹ * M + 2 * (2 * (B + 1) * r ^ 2)) / w - 1) := by
      have := Real.log_le_sub_one_of_pos (div_pos hx hw)
      rw [Real.log_div hx.ne' hw.ne'] at this
      linarith
    refine hu.trans ?_
    have hκ : 0 < T * ℓ ^ d := by positivity
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hlog hκ.le)
      (∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr')) (mul_pos hϱ hI).le
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring
  · have h1 := hχ.supp _ hw
    have h2 := (hr z ⟨hz.1.1.le, hz.1.2.le⟩ fun i => ⟨(hz.2 i).1.le, (hz.2 i).2.le⟩).trans hrδ
    change w + frame ϱ p z - c ∈ box α α
    have h3 : |(frame ϱ p z).t| ≤ δ :=
      (norm_fst_le (frame ϱ p z : ℝ × EuclideanSpace ℝ (Fin d))).trans h2
    have h4 : ∀ i, |(frame ϱ p z).x i| ≤ δ := fun i => (abs_apply_le _ i).trans
      ((norm_snd_le (frame ϱ p z : ℝ × EuclideanSpace ℝ (Fin d))).trans h2)
    rw [show w + frame ϱ p z - c = (w - c) + frame ϱ p z by abel]
    refine ⟨⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · have := (abs_le.1 h3).1; have := h1.1.1; rw [t_add]; linarith
    · have := (abs_le.1 h3).2; have := h1.1.2; rw [t_add]; linarith
    · have := (abs_le.1 (h4 i)).1; have := (h1.2 i).1
      change _ < (w - c).x i + (frame ϱ p z).x i; linarith
    · have := (abs_le.1 (h4 i)).2; have := (h1.2 i).2
      change (w - c).x i + (frame ϱ p z).x i < _; linarith
  · have h1 : ‖frame ϱ p (space y)‖ ≤ r := hr _ ⟨le_rfl, hT.le⟩ fun i => ⟨(hy i).1.le, (hy i).2.le⟩
    refine (hχ.symm_le c _ (h1.trans hrδ)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun v => hχ.nonneg _)
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have : B * ‖frame ϱ p (space y)‖ ^ 2 ≤ B * r ^ 2 := mul_le_mul_of_nonneg_left this hB
    nlinarith [sq_nonneg r]

end UniverseBirth
