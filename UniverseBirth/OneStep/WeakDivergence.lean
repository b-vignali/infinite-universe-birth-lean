/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.Ceiling
public import UniverseBirth.Supersolution.FieldDivergence

/-!
# The divergence in the weak form
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

section Dir

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integration by parts in one direction. -/
lemma weak_dir {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {a b : ℝ} (hf : Tame f f' a b) {F : E → ℝ}
    {s N : Set E} {B : ℝ} {L : ℝ≥0} (hN : ∀ z, f z ≠ 0 → z ∈ N) (hNb : Bornology.IsBounded N)
    (hNs : ∀ z ∈ N, s ∈ 𝓝 z) (hF : LipschitzOnWith L F s) (hB : ∀ z ∈ N, |F z| ≤ B) (e : E) :
    (∀ᵐ z ∂μ, z ∈ N → DifferentiableAt ℝ F z) ∧
    Integrable (fun z => f z * lineDeriv ℝ F z e) μ ∧ Integrable (fun z => f' z e * F z) μ ∧
    ∫ z, f' z e * F z ∂μ = -∫ z, f z * lineDeriv ℝ F z e ∂μ := by
  obtain ⟨H, hH, hFH⟩ := hF.extend_real
  have hev : ∀ z ∈ N, F =ᶠ[𝓝 z] H := fun z hz => Filter.eventually_of_mem (hNs z hz) hFH
  have hd := hH.ae_differentiableAt_of_real (μ := μ)
  have hf0 : ∀ z ∉ N, f z = 0 := fun z hz => by_contra fun h => hz (hN z h)
  have hf'0 : ∀ z ∉ N, f' z = 0 := fun z hz => by
    have hmin : IsLocalMin f z := Filter.Eventually.of_forall fun w => by
      change f z ≤ f w; rw [hf0 z hz]; exact hf.nonneg w
    exact hmin.hasFDerivAt_eq_zero (hf.deriv z)
  have ha : 0 ≤ a := (norm_nonneg _).trans (hf.bound 0)
  have hflip : ∀ z w, |f z - f w| ≤ a * ‖z - w‖ := fun z w => by
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := f) (f' := f') (s := univ) (C := a)
      (fun x _ => (hf.deriv x).hasFDerivWithinAt) (fun x _ => hf.bound x) convex_univ (mem_univ w)
      (mem_univ z)
    exact this
  -- the product
  obtain ⟨h, hh⟩ : ∃ h : E → ℝ, h = fun z => f z * H z := ⟨_, rfl⟩
  have key : ∀ z w, z ∈ N → |h z - h w| ≤ (a * |B| + L) * ‖z - w‖ := fun z w hz => by
    have h1 : |H z| ≤ |B| := by
      rw [← hFH (mem_of_mem_nhds (hNs z hz))]; exact (hB z hz).trans (le_abs_self _)
    have h2 : |H z - H w| ≤ L * ‖z - w‖ := by
      have := hH.dist_le_mul z w; rwa [Real.dist_eq, dist_eq_norm] at this
    have e1 : h z - h w = (f z - f w) * H z + f w * (H z - H w) := by rw [hh]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hf.nonneg w)]
    have h3 := mul_le_mul (hflip z w) h1 (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul (hf.le_one w) h2 (abs_nonneg _) zero_le_one
    linarith
  have hlip : LipschitzWith (Real.toNNReal (a * |B| + L)) h := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    by_cases hz : z ∈ N
    · exact key z w hz
    by_cases hw : w ∈ N
    · rw [abs_sub_comm, norm_sub_rev]; exact key w z hw
    · rw [hh]; simp only [hf0 z hz, hf0 w hw, zero_mul, sub_self, abs_zero]; positivity
  have hcs : HasCompactSupport h := by
    refine HasCompactSupport.intro hNb.isCompact_closure fun z hz => ?_
    rw [hh]; simp only [hf0 z fun h => hz (subset_closure h), zero_mul]
  have hint : ∫ z, lineDeriv ℝ h z e ∂μ = 0 := by
    have h1 := (LipschitzWith.const (1 : ℝ) : LipschitzWith 0 fun _ : E => (1 : ℝ)).integral_lineDeriv_mul_eq
      (μ := μ) hlip hcs (-e)
    rw [neg_neg] at h1
    simp only [mul_one] at h1
    rw [← h1]
    have : ∀ z : E, lineDeriv ℝ (fun _ : E => (1 : ℝ)) z (-e) = 0 := fun z => by simp [lineDeriv]
    simp [this]
  have hld : ∀ z ∈ N, lineDeriv ℝ F z e = lineDeriv ℝ H z e := fun z hz =>
    (hev z hz).lineDeriv_eq
  have e1 : (fun z => f z * lineDeriv ℝ F z e) = fun z => f z * lineDeriv ℝ H z e := by
    funext z; by_cases hz : z ∈ N
    · rw [hld z hz]
    · rw [hf0 z hz, zero_mul, zero_mul]
  have e2 : (fun z => f' z e * F z) = fun z => f' z e * H z := by
    funext z; by_cases hz : z ∈ N
    · rw [hFH (mem_of_mem_nhds (hNs z hz))]
    · rw [hf'0 z hz]; simp
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => (hf.deriv z).continuousAt
  have hfs : HasCompactSupport f := HasCompactSupport.intro hNb.isCompact_closure fun z hz =>
    hf0 z fun h => hz (subset_closure h)
  have hf'c : Continuous f' := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal b) fun z w => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact (hf.lip z w).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal b) (norm_nonneg _))
  have i1 : Integrable (fun z => f z * lineDeriv ℝ H z e) μ := by
    have h1 : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
    exact h1.mul_bdd (c := L * ‖e‖) (aestronglyMeasurable_lineDeriv hH.continuous μ)
      (Filter.Eventually.of_forall fun z => norm_lineDeriv_le_of_lipschitz ℝ hH)
  have i2 : Integrable (fun z => f' z e * H z) μ := by
    refine Continuous.integrable_of_hasCompactSupport ((hf'c.clm_apply continuous_const).mul hH.continuous) ?_
    refine HasCompactSupport.intro hNb.isCompact_closure fun z hz => ?_
    simp only [hf'0 z fun h => hz (subset_closure h)]; simp
  refine ⟨?_, by rw [e1]; exact i1, by rw [e2]; exact i2, ?_⟩
  · filter_upwards [hd] with z hz hzN
    exact hz.congr_of_eventuallyEq (hev z hzN)
  · rw [e1, e2, eq_neg_iff_add_eq_zero, ← integral_add i2 i1, ← hint]
    refine integral_congr_ae ?_
    filter_upwards [hd] with z hz
    have h1 := (hf.deriv z).mul hz.hasFDerivAt
    have h2 : HasFDerivAt h (f z • fderiv ℝ H z + H z • f' z) z := by rw [hh]; exact h1
    rw [h2.hasLineDerivAt e |>.lineDeriv, hz.lineDeriv_eq_fderiv]
    simp; ring

end Dir

variable {d : ℕ}

/-- The unit vectors of space, as events. -/
noncomputable def ex (i : Fin d) : Mink d := ((0 : ℝ), EuclideanSpace.single i 1)

lemma mink_eq (z : Mink d) : z = z.t • Mink.time 1 + ∑ i, z.x i • ex i := by
  have ht : ∀ w : Fin d → ℝ, (∑ i, w i • ex i : Mink d) = ((0 : ℝ), (∑ i, w i • EuclideanSpace.single i 1 :
      EuclideanSpace ℝ (Fin d))) := fun w => by
    refine Prod.ext ?_ ?_
    · refine (Prod.fst_sum (s := Finset.univ) (f := fun i => ((w i • ex i : Mink d) : ℝ × EuclideanSpace ℝ (Fin d)))).trans ?_
      exact Finset.sum_eq_zero fun i _ => mul_zero _
    · exact (Prod.snd_sum (s := Finset.univ) (f := fun i => ((w i • ex i : Mink d) : ℝ × EuclideanSpace ℝ (Fin d))))
  rw [ht]
  refine Mink.ext ?_ ?_
  · change z.t = z.t * 1 + 0; ring
  · change z.x = z.t • (0 : EuclideanSpace ℝ (Fin d)) + ∑ i, z.x i • EuclideanSpace.single i 1
    rw [smul_zero, zero_add]
    ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- **The weak divergence.** -/
lemma weak_div {f : Mink d → ℝ} {f' : Mink d → Mink d →L[ℝ] ℝ} {a b : ℝ} (hf : Tame f f' a b)
    {Y : Mink d → Mink d} {s N : Set (Mink d)} {B : ℝ} {L : ℝ≥0} (hN : ∀ z, f z ≠ 0 → z ∈ N)
    (hNm : MeasurableSet N) (hNb : Bornology.IsBounded N) (hNs : ∀ z ∈ N, s ∈ 𝓝 z)
    (hY : LipschitzOnWith L Y s) (hB : ∀ z ∈ N, ‖Y z‖ ≤ B) {q : Mink d → ℝ}
    (hq : IntegrableOn (fun z => q z * f z) N)
    (hdiv : ∀ᵐ z, z ∈ N → ∃ (α : ℝ) (G₀ a₁ : EuclideanSpace ℝ (Fin d))
      (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (Y z).t) (dv α G₀) z ∧
      HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (Y z).x) (dV a₁ L₁) z ∧
      α + tr L₁ ≤ -(q z)) :
    ∫ z in N, q z * f z ≤ ∫ z in N, f' z (Y z) := by
  have hYt : LipschitzOnWith L (fun z => (Y z).t) s := by
    have := (LipschitzWith.prod_fst (α := ℝ) (β := EuclideanSpace ℝ (Fin d))).comp_lipschitzOnWith hY
    rwa [one_mul] at this
  have hYx : ∀ i, LipschitzOnWith L (fun z => (Y z).x i) s := fun i => by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    refine le_trans ?_ (hY.dist_le_mul z hz w hw)
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : |((Y z).x - (Y w).x) i| ≤ ‖(Y z).x - (Y w).x‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
    exact h1.trans (norm_snd_le (Y z - Y w : ℝ × EuclideanSpace ℝ (Fin d)))
  have hBt : ∀ z ∈ N, |(Y z).t| ≤ B := fun z hz =>
    (norm_fst_le (Y z : ℝ × EuclideanSpace ℝ (Fin d))).trans (hB z hz)
  have hBx : ∀ i, ∀ z ∈ N, |(Y z).x i| ≤ B := fun i z hz => by
    have h1 : |(Y z).x i| ≤ ‖(Y z).x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
    exact h1.trans ((norm_snd_le (Y z : ℝ × EuclideanSpace ℝ (Fin d))).trans (hB z hz))
  obtain ⟨-, t2, t3, t4⟩ := weak_dir (μ := volume) hf hN hNb hNs hYt hBt (Mink.time 1)
  have hx := fun i => weak_dir (μ := volume) hf hN hNb hNs (hYx i) (hBx i) (ex i)
  have hf0 : ∀ z ∉ N, f z = 0 := fun z hz => by_contra fun h => hz (hN z h)
  have hf'0 : ∀ z ∉ N, f' z = 0 := fun z hz => by
    have hmin : IsLocalMin f z := Filter.Eventually.of_forall fun w => by
      change f z ≤ f w; rw [hf0 z hz]; exact hf.nonneg w
    exact hmin.hasFDerivAt_eq_zero (hf.deriv z)
  have e1 : ∀ z, f' z (Y z) = f' z (Mink.time 1) * (Y z).t + ∑ i, f' z (ex i) * (Y z).x i := fun z => by
    conv_lhs => rw [mink_eq (Y z)]
    rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have e2 : ∫ z in N, f' z (Y z) = ∫ z, f' z (Y z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hf'0 z hz]; rfl
  obtain ⟨D, hD⟩ : ∃ D : Mink d → ℝ, D = fun z => f z * lineDeriv ℝ (fun z => (Y z).t) z (Mink.time 1) +
      ∑ i, f z * lineDeriv ℝ (fun z => (Y z).x i) z (ex i) := ⟨_, rfl⟩
  have hDi : Integrable D := by
    rw [hD]; exact t2.add (integrable_finsetSum _ fun i _ => (hx i).2.1)
  have e3 : ∫ z, f' z (Y z) = -∫ z, D z := by
    simp_rw [e1]
    rw [integral_add t3 (integrable_finsetSum _ fun i _ => (hx i).2.2.1), integral_finsetSum _ fun i _ => (hx i).2.2.1,
      hD, integral_add t2 (integrable_finsetSum _ fun i _ => (hx i).2.1), integral_finsetSum _ fun i _ => (hx i).2.1,
      t4, Finset.sum_congr rfl fun i _ => (hx i).2.2.2, Finset.sum_neg_distrib]
    ring
  have e4 : ∫ z, D z = ∫ z in N, D z := (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [hD]; simp [hf0 z hz]).symm
  rw [e2, e3, e4, ← integral_neg]
  refine setIntegral_mono_on_ae hq hDi.neg.integrableOn hNm ?_
  filter_upwards [hdiv] with z hz hzN
  obtain ⟨α, G₀, a₁, L₁, h1, h2, h3⟩ := hz hzN
  have k1 : lineDeriv ℝ (fun z => (Y z).t) z (Mink.time 1) = α := by
    have h4 : HasFDerivAt (fun z : Mink d => (Y z).t) (dv α G₀) z := h1
    rw [(h4.hasLineDerivAt (Mink.time 1)).lineDeriv]
    change dv α G₀ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) = α
    simp
  have k2 : ∀ i, lineDeriv ℝ (fun z => (Y z).x i) z (ex i) = L₁ (EuclideanSpace.single i 1) i := fun i => by
    have h4 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (Y z).x i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp (dV a₁ L₁)) z :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp _ h2
    have h5 : HasFDerivAt (fun z : Mink d => (Y z).x i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp (dV a₁ L₁)) z := h4
    rw [(h5.hasLineDerivAt (ex i)).lineDeriv]
    change (dV a₁ L₁ ((0 : ℝ), EuclideanSpace.single i 1)) i = _
    simp
  have k3 : D z = f z * (α + tr L₁) := by
    rw [hD]; simp only [k1, k2]; rw [← Finset.mul_sum, tr]; ring
  change q z * f z ≤ -D z
  rw [k3]
  have := mul_le_mul_of_nonneg_left h3 (hf.nonneg z)
  linarith

end UniverseBirth
