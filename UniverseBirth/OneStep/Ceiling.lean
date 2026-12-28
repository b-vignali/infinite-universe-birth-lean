/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.ConstantsPreliminaries

/-!
# Ceilings: hypotheses, and the divergence
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

/-- **A ceiling at one scale**: about `n` points, and all other quantities bounded by `Λ`. -/
structure Ceil (d : ℕ) (Λ n : ℝ) where
  /-- the ceiling -/
  U : Mink d → ℝ
  /-- its derivative -/
  U' : Mink d → Mink d →L[ℝ] ℝ
  /-- the volume -/
  μ : Measure (Mink d)
  /-- the region where the ceiling matters -/
  A : Set (Mink d)
  /-- its neighbourhood -/
  N : Set (Mink d)
  /-- the points above the ceiling -/
  𝒯 : Set (Mink d)
  /-- the region of the points that are labeled -/
  D : Set (Mink d)
  /-- density -/
  ϱ : Mink d → ℝ
  /-- slope of `U` -/
  σ : Mink d → ℝ
  /-- direction of the gradient of `U` -/
  p : Mink d → EuclideanSpace ℝ (Fin d)
  /-- radius of the region -/
  rA : ℝ
  monoU : Monotone U
  measU : Measurable U
  meas𝒯 : MeasurableSet 𝒯
  upper𝒯 : IsUpperSet 𝒯
  measA : MeasurableSet A
  volA : volume A ≤ ENNReal.ofReal Λ
  rA_nonneg : 0 ≤ rA
  rA_le : rA + 1 ≤ Λ
  A_bdd : ∀ z ∈ A, ‖z‖ ≤ rA
  sect : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rA)).toReal ≤ Λ
  measN : MeasurableSet N
  N_bdd : ∀ z ∈ N, ‖z‖ ≤ rA + 1
  thick : ∀ v ∈ A, ∀ c, ‖v - c‖ ≤ 1 / Λ → c ∈ N
  measD : MeasurableSet D
  A_sub : A \ 𝒯 ⊆ D
  D_disj : Disjoint D 𝒯
  U_le : ∀ v ∉ 𝒯, U v ≤ 1
  hA : ∀ v ∉ 𝒯, 1 / (8 * Λ) < U v → v ∈ A
  hμ : μ ≪ volume
  μD : μ D ≤ ENNReal.ofReal (Λ * n)
  ϱ_meas : Measurable ϱ
  σ_meas : Measurable σ
  p_meas : Measurable p
  dens : ∀ S : Set (Mink d), MeasurableSet S → (∀ z ∈ S, ∃ c ∈ N, ‖z - c‖ ≤ 1 / Λ) →
    μ S = ∫⁻ z in S, ENNReal.ofReal (ϱ z)
  ϱ_ge : ∀ c ∈ N, n / Λ ≤ ϱ c
  ϱ_le : ∀ c ∈ N, ϱ c ≤ Λ * n
  ϱ_lip : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ 1 / Λ → |ϱ (c + z) - ϱ c| ≤ Λ * n * ‖z‖
  σ_ge : ∀ c ∈ N, 1 / Λ ≤ σ c
  σ_le : ∀ c ∈ N, σ c ≤ Λ
  p_le : ∀ c ∈ N, lf (p c) ≤ Λ
  deriv : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ 1 / Λ → HasFDerivAt U (U' (c + z)) (c + z)
  deriv_lip : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ 1 / Λ → ‖U' (c + z) - U' c‖ ≤ Λ * ‖z‖
  grad : ∀ c ∈ N, ∀ z, U' c z = σ c * (boost (-(p c)) z).t
  /-- the volume decreases along the flow of the gradient -/
  div : ∀ (f : Mink d → ℝ) (f' : Mink d → Mink d →L[ℝ] ℝ) (a b : ℝ), Tame f f' a b →
    (∀ z, f z ≠ 0 → z ∈ N) →
    1 / Λ * ∫ c in N, ϱ c * f c ≤ ∫ c in N, ϱ c / σ c * f' c (boost (p c) (time 1))

lemma volume_closedBall_le {v : Mink d} {R : ℝ} (hR : 0 < R) :
    volume (Metric.closedBall v R) ≤ ENNReal.ofReal ((4 * R) ^ (d + 1)) := by
  rw [← volume_boxAt (by positivity : 0 < 4 * R) (v - time (2 * R))]
  refine measure_mono fun z hz => ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 : |(z - v).t| ≤ R := (norm_fst_le (z - v : ℝ × EuclideanSpace ℝ (Fin d))).trans hz
  have h2 : ∀ i, |(z - v).x i| ≤ R := fun i => (abs_apply_le (z - v).x i).trans
    ((norm_snd_le (z - v : ℝ × EuclideanSpace ℝ (Fin d))).trans hz)
  have e0 : z - (v - time (2 * R)) = (z - v) + time (2 * R) := by abel
  change z - (v - time (2 * R)) ∈ box (4 * R) (4 * R)
  rw [e0]
  refine ⟨?_, fun i => ?_⟩
  · have : ((z - v) + time (2 * R)).t = (z - v).t + 2 * R := rfl
    rw [this]; rw [abs_le] at h1; constructor <;> linarith [h1.1, h1.2]
  · have : ((z - v) + time (2 * R)).x i = (z - v).x i + 0 := rfl
    rw [this]; have := h2 i; rw [abs_le] at this; constructor <;> linarith [this.1, this.2]

namespace Ceil

variable {Λ n : ℝ} (S : Ceil d Λ n)

include S in
lemma Λ_pos : 0 < Λ := by linarith [S.rA_nonneg, S.rA_le]
include S in
lemma one_le_Λ : 1 ≤ Λ := by linarith [S.rA_nonneg, S.rA_le]

lemma volN : volume S.N < ∞ := by
  refine (measure_mono (t := Metric.closedBall 0 (S.rA + 1)) fun z hz => ?_).trans_lt
    measure_closedBall_lt_top
  rw [mem_closedBall_zero_iff]; exact S.N_bdd z hz

lemma lif_eq (T η : ℝ) (c : Mink d) : lif T η S.ϱ S.p c =
    (dil d ((1 - η) * S.ϱ c) * T) • boost (S.p c) (time 1) := by
  have : (time T : Mink d) = T • time 1 := by
    refine Mink.ext ?_ ?_
    · change T = T * 1; ring
    · change (0 : EuclideanSpace ℝ (Fin d)) = T • 0; simp
  rw [lif, lift, frame_eq, this, map_smul, smul_smul]

/-- **The divergence, for finite displacements.** -/
theorem hdiv (hn : 0 < n) {α δ B T η r w₀ : ℝ} {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
    (hχ : Template α δ B χ χ') (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) (hαΛ : (d + 2) * α ≤ 1 / Λ)
    (hrα : r ≤ α) (hr0 : 0 ≤ r) (hw₀ : 0 < w₀)
    (hr : ∀ c ∈ S.N, ‖lif T η S.ϱ S.p c‖ ≤ r) (hw : ∀ c ∈ S.N, w₀ ≤ wid d T η S.ϱ S.σ c)
    {v : Mink d} (hv : v ∈ S.A) :
    ∫ c in S.N, (1 - η) * S.ϱ c / wid d T η S.ϱ S.σ c *
      (χ (v - c) - χ (v - lif T η S.ϱ S.p c - c)) ≤
      -((n / (4 * Λ ^ 2) - Λ * n / w₀ * (B * r ^ 2) * (4 * (d + 2)) ^ (d + 1)) * α ^ (d + 1)) := by
  have hΛ := S.Λ_pos
  have hα := hχ.α_pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB := hχ.B_nonneg
  obtain ⟨a, hT⟩ := hχ.tame
  let Bl : Set (Mink d) := Metric.closedBall v ((d + 2) * α)
  have hBlN : Bl ⊆ S.N := fun c hc => S.thick v hv c (by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hc; exact hc.trans hαΛ)
  let f : Mink d → ℝ := fun c => χ (v - c)
  let f' : Mink d → Mink d →L[ℝ] ℝ := fun c => -χ' (v - c)
  have hf : Tame f f' a B := by
    refine ⟨fun z => ?_, fun z => hT.nonneg _, fun z => hT.le_one _, fun z => ?_, fun z w => ?_⟩
    · have h1 := (hT.deriv (v - z)).comp z ((hasFDerivAt_id z).const_sub v)
      exact h1.congr_fderiv (by ext y; simp [f'])
    · rw [norm_neg]; exact hT.bound _
    · have h1 := hT.lip (v - w) (v - z)
      change ‖-χ' (v - z) - -χ' (v - w)‖ ≤ _
      rw [neg_sub_neg]
      refine h1.trans (le_of_eq ?_)
      congr 2; abel
  have hsup : ∀ z, f z ≠ 0 → z ∈ Bl := fun z hz => by
    have h1 := norm_le_of_mem_box (hχ.supp' _ hz)
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact h1.trans (by nlinarith)
  have key := S.div f f' a B hf fun z hz => hBlN (hsup z hz)
  -- lower bound of the mass
  have hmass : n / Λ * (α ^ (d + 1) / 2) ≤ ∫ c in S.N, S.ϱ c * f c := by
    have hfi : Integrable f := hχ.integrable.comp_sub_left v
    have hft : ∫ c, f c = ∫ z, χ z := integral_sub_left_eq_self χ volume v
    have h1 : ∫ c in S.N, f c = ∫ c, f c :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc => by
        by_contra h; exact hc (hBlN (hsup c h))
    have h2 : ∫ c in S.N, n / Λ * f c ≤ ∫ c in S.N, S.ϱ c * f c := by
      refine setIntegral_mono_on (hfi.integrableOn.const_mul _) ?_ S.measN fun c hc =>
        mul_le_mul_of_nonneg_right (S.ϱ_ge c hc) (hT.nonneg _)
      refine Measure.integrableOn_of_bounded (M := Λ * n) S.volN.ne
        (S.ϱ_meas.mul (hχ.continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        ((ae_restrict_iff' S.measN).2 (Filter.Eventually.of_forall fun c hc => ?_))
      have h3 : 0 ≤ S.ϱ c := le_trans (by positivity) (S.ϱ_ge c hc)
      rw [Real.norm_of_nonneg (mul_nonneg h3 (hT.nonneg _))]
      exact (mul_le_of_le_one_right h3 (hT.le_one _)).trans (S.ϱ_le c hc)
    rw [integral_const_mul, h1, hft] at h2
    exact (mul_le_mul_of_nonneg_left hχ.half (by positivity)).trans h2
  -- comparison
  let g : Mink d → ℝ := fun c => S.ϱ c / S.σ c * f' c (boost (S.p c) (time 1))
  have hbm : Measurable fun c => boost (S.p c) (time 1 : Mink d) := by
    have h3 : Continuous fun q : EuclideanSpace ℝ (Fin d) => boost q (time 1 : Mink d) := by
      have e1 : ∀ q : EuclideanSpace ℝ (Fin d), boost q (time 1 : Mink d) =
          ((lf q * 1 + inner ℝ q 0, 0 + (1 + inner ℝ q 0 / (lf q + 1)) • q) :
            ℝ × EuclideanSpace ℝ (Fin d)) := fun q => rfl
      simp only [e1, inner_zero_right, zero_div, add_zero, zero_add, one_smul, mul_one]
      exact (Real.continuous_sqrt.comp (by fun_prop)).prodMk continuous_id
    exact h3.measurable.comp S.p_meas
  have hf'c : Continuous f' := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    refine Metric.continuousAt_iff.2 fun ε hε => ⟨ε / (B + 1), by positivity, fun {w} hw => ?_⟩
    rw [dist_eq_norm] at hw ⊢
    refine (hf.lip w z).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hw
    nlinarith [norm_nonneg (w - z)]
  have hbn : ∀ c ∈ S.N, ‖boost (S.p c) (time 1 : Mink d)‖ ≤ 3 * Λ := fun c hc => by
    refine (norm_boost_le _ _).trans ?_
    have : ‖(time 1 : Mink d)‖ ≤ 1 := max_le (by change ‖(1 : ℝ)‖ ≤ 1; simp)
      (by change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ 1; simp)
    have h1 := S.p_le c hc
    have h2 := one_le_lf (S.p c)
    calc 3 * lf (S.p c) * ‖(time 1 : Mink d)‖ ≤ 3 * lf (S.p c) * 1 :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ ≤ _ := by linarith
  have ha : 0 ≤ a := (norm_nonneg _).trans (hf.bound 0)
  have hf'b : Measurable fun c => f' c (boost (S.p c) (time 1)) := by
    have h1 : Continuous fun q : Mink d × Mink d => f' q.1 q.2 :=
      (hf'c.comp continuous_fst).clm_apply continuous_snd
    exact h1.measurable.comp (measurable_id.prodMk hbm)
  have hgi : IntegrableOn g S.N := by
    refine Measure.integrableOn_of_bounded (M := Λ * n * Λ * (a * (3 * Λ))) S.volN.ne
      ((S.ϱ_meas.div S.σ_meas).mul hf'b).aestronglyMeasurable
      ((ae_restrict_iff' S.measN).2 (Filter.Eventually.of_forall fun c hc => ?_))
    have h3 : 0 ≤ S.ϱ c := le_trans (by positivity) (S.ϱ_ge c hc)
    have h4 : 0 < S.σ c := lt_of_lt_of_le (by positivity) (S.σ_ge c hc)
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg h3 h4.le)]
    refine mul_le_mul ?_ ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hf.bound c) (hbn c hc) (norm_nonneg _) ha)) (norm_nonneg _) (by positivity)
    rw [div_le_iff₀ h4]
    have h5 := S.σ_ge c hc
    rw [div_le_iff₀ hΛ] at h5
    calc S.ϱ c ≤ Λ * n * 1 := by rw [mul_one]; exact S.ϱ_le c hc
      _ ≤ Λ * n * (S.σ c * Λ) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  set E := Λ * n / w₀ * (B * r ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hBlf : volume Bl ≠ ∞ := measure_closedBall_lt_top.ne
  have hmain : ∀ c ∈ S.N, (1 - η) * S.ϱ c / wid d T η S.ϱ S.σ c *
      (χ (v - c) - χ (v - lif T η S.ϱ S.p c - c)) ≤
      -((1 - η) * g c) + Bl.indicator (fun _ => E) c := by
    intro c hc
    have h3 : 0 ≤ S.ϱ c := le_trans (by positivity) (S.ϱ_ge c hc)
    have h4 : 0 < S.σ c := lt_of_lt_of_le (by positivity) (S.σ_ge c hc)
    have hwc := hw c hc
    have hwp : 0 < wid d T η S.ϱ S.σ c := hw₀.trans_le hwc
    set h := lif T η S.ϱ S.p c with hh
    have e1 : v - h - c = (v - c) + -h := by abel
    have h5 := (abs_le.1 (hT.taylor hB (v - c) (-h))).1
    rw [← e1, norm_neg, map_neg] at h5
    have h6 : (1 - η) * S.ϱ c / wid d T η S.ϱ S.σ c * χ' (v - c) h = -((1 - η) * g c) := by
      have h7 : wid d T η S.ϱ S.σ c = S.σ c * (dil d ((1 - η) * S.ϱ c) * T) := rfl
      rw [h7] at hwp ⊢
      have h8 : dil d ((1 - η) * S.ϱ c) * T ≠ 0 := (pos_of_mul_pos_right hwp h4.le).ne'
      rw [hh, S.lif_eq, map_smul, smul_eq_mul]
      change _ = -((1 - η) * (S.ϱ c / S.σ c * (-χ' (v - c)) _))
      rw [neg_apply]
      field_simp
      rw [div_eq_iff h8]
      ring
    have hq0 : 0 ≤ (1 - η) * S.ϱ c / wid d T η S.ϱ S.σ c :=
      div_nonneg (mul_nonneg (by linarith) h3) hwp.le
    by_cases hcB : c ∈ Bl
    · rw [indicator_of_mem hcB, ← h6]
      have h9 : χ (v - c) - χ (v - h - c) ≤ χ' (v - c) h + B * r ^ 2 := by
        have : B * ‖h‖ ^ 2 ≤ B * r ^ 2 := by gcongr; exact hr c hc
        linarith
      refine (mul_le_mul_of_nonneg_left h9 hq0).trans ?_
      rw [mul_add]
      have h10 : (1 - η) * S.ϱ c / wid d T η S.ϱ S.σ c ≤ Λ * n / w₀ := by
        have := S.ϱ_le c hc
        have h11 : (1 - η) * S.ϱ c ≤ Λ * n := (mul_le_of_le_one_left h3 (by linarith)).trans this
        exact div_le_div₀ (by positivity) h11 hw₀ hwc
      have := mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ B * r ^ 2)
      linarith
    · have z1 : χ (v - c) = 0 := by by_contra h; exact hcB (hsup c h)
      have z2 : χ (v - h - c) = 0 := by
        by_contra h'
        refine hcB ?_
        have h1 := norm_le_of_mem_box (hχ.supp' _ h')
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, show v - c = (v - h - c) + h by abel]
        exact (norm_add_le _ _).trans (by linarith [(hr c hc).trans hrα])
      have z3 : χ' (v - c) = 0 := by
        by_contra h'
        have hmin : IsLocalMin χ (v - c) := Filter.Eventually.of_forall fun z => by
          rw [z1]; exact hT.nonneg z
        exact h' (hmin.hasFDerivAt_eq_zero (hT.deriv _))
      rw [indicator_of_notMem hcB, ← h6, z1, z2, z3]; simp
  have hii : IntegrableOn (Bl.indicator fun _ => E) S.N :=
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const hBlf)).integrableOn
  have hgi' : IntegrableOn (fun c => -((1 - η) * g c)) S.N := (hgi.const_mul _).neg
  have h12 : ∫ c in S.N, (-((1 - η) * g c) + Bl.indicator (fun _ => E) c) =
      -((1 - η) * ∫ c in S.N, g c) + E * (volume Bl).toReal := by
    rw [integral_add hgi' hii, integral_neg, integral_const_mul,
      setIntegral_indicator Metric.isClosed_closedBall.measurableSet, inter_eq_right.2 hBlN,
      setIntegral_const, smul_eq_mul, Measure.real, mul_comm E]
  have h13 : (volume Bl).toReal ≤ (4 * (d + 2)) ^ (d + 1) * α ^ (d + 1) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (volume_closedBall_le (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow]; congr 2; ring
  have h14 : 1 / 2 * (1 / Λ * (n / Λ * (α ^ (d + 1) / 2))) ≤ (1 - η) * ∫ c in S.N, g c := by
    have h15 := (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 1 / Λ)).trans key
    have h16 : 0 ≤ 1 / Λ * (n / Λ * (α ^ (d + 1) / 2)) := by positivity
    exact mul_le_mul (by linarith) h15 h16 (by linarith)
  have h17 := mul_le_mul_of_nonneg_left h13 hE0
  have h18 : ∫ c in S.N, (1 - η) * S.ϱ c / wid d T η S.ϱ S.σ c *
      (χ (v - c) - χ (v - lif T η S.ϱ S.p c - c)) ≤
      ∫ c in S.N, (-((1 - η) * g c) + Bl.indicator (fun _ => E) c) := by
    refine setIntegral_mono_on ?_ (hgi'.add hii) S.measN hmain
    have m1 := measurable_lif (T := T) (η := η) S.ϱ_meas S.p_meas
    have m2 : Measurable (wid d T η S.ϱ S.σ) :=
      S.σ_meas.mul ((show Measurable fun c => dil d ((1 - η) * S.ϱ c) from
        (S.ϱ_meas.const_mul _).pow_const _).mul_const T)
    have m3 := hχ.continuous.measurable
    refine Measure.integrableOn_of_bounded (M := Λ * n / w₀ * 1) S.volN.ne
      (((S.ϱ_meas.const_mul _).div m2).mul ((m3.comp (measurable_const.sub measurable_id)).sub
        (m3.comp ((measurable_const.sub m1).sub measurable_id)))).aestronglyMeasurable
      ((ae_restrict_iff' S.measN).2 (Filter.Eventually.of_forall fun c hc => ?_))
    have h3 : 0 ≤ S.ϱ c := le_trans (by positivity) (S.ϱ_ge c hc)
    have hwc := hw c hc
    have h11 : (1 - η) * S.ϱ c ≤ Λ * n :=
      (mul_le_of_le_one_left h3 (by linarith)).trans (S.ϱ_le c hc)
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith) h3) (hw₀.trans_le hwc).le)]
    refine mul_le_mul (div_le_div₀ (by positivity) h11 hw₀ hwc) ?_ (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hT.nonneg (v - c), hT.le_one (v - c),
      hT.nonneg (v - lif T η S.ϱ S.p c - c), hT.le_one (v - lif T η S.ϱ S.p c - c)]
  rw [h12] at h18
  have e3 : 1 / 2 * (1 / Λ * (n / Λ * (α ^ (d + 1) / 2))) = n / (4 * Λ ^ 2) * α ^ (d + 1) := by
    field_simp; ring
  rw [e3] at h14
  linarith

end Ceil

end UniverseBirth
