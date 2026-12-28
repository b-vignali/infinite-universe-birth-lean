/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.PoissonEnumeration
public import UniverseBirth.Labeling.Basic
public import UniverseBirth.Volume.Minkowski

/-!
# One box

The expected logarithm of the volume of the increasing labelings of the points of a Poisson
process in the image of the standard box by a dilation and a boost, with labels in an interval of
length `w`, is `κ (α* + log w - log T₁)`.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace UniverseBirth

section OrderType

variable {M : Type*} [MeasurableSpace M] [PartialOrder M]

/-- A function of the order type of a finite set is a measurable function of a list of points. -/
lemma measurable_of_orderType (hM : MeasurableSet {q : M × M | q.1 ≤ q.2}) {F : Set M → ℝ}
    (hF : ∀ S T : Set M, Nonempty (S ≃o T) → F S = F T) (n : ℕ) :
    Measurable fun v : Fin n → M => F (range v) := by
  classical
  let pat : (Fin n → M) → Fin n × Fin n → Prop := fun v q => v q.1 ≤ v q.2
  have hpat : Measurable pat := Measurable.of_eval fun q => by
    have h1 : Measurable fun v : Fin n → M => (v q.1, v q.2) :=
      (measurable_pi_apply q.1).prodMk (measurable_pi_apply q.2)
    exact measurableSet_setOf.1 (h1 hM)
  have hiso : ∀ v v', pat v = pat v' → F (range v) = F (range v') := by
    intro v v' h
    have h1 : ∀ i j, v i ≤ v j ↔ v' i ≤ v' j := fun i j => iff_of_eq (congrFun h (i, j))
    have h2 : ∀ i j, v i = v j ↔ v' i = v' j := fun i j => by
      rw [le_antisymm_iff, le_antisymm_iff, h1, h1]
    refine hF _ _ ⟨⟨⟨fun y => ⟨v' y.2.choose, mem_range_self _⟩,
      fun y => ⟨v y.2.choose, mem_range_self _⟩, fun y => ?_, fun y => ?_⟩, ?_⟩⟩
    · refine Subtype.ext ?_
      have h3 := (mem_range_self y.2.choose : v' y.2.choose ∈ range v').choose_spec
      exact ((h2 _ _).2 h3).trans y.2.choose_spec
    · refine Subtype.ext ?_
      have h3 := (mem_range_self y.2.choose : v y.2.choose ∈ range v).choose_spec
      exact ((h2 _ _).1 h3).trans y.2.choose_spec
    · intro y z
      change v' _ ≤ v' _ ↔ _
      rw [← h1, y.2.choose_spec, z.2.choose_spec]; rfl
  let g : (Fin n × Fin n → Prop) → ℝ := fun q =>
    if h : ∃ v, pat v = q then F (range h.choose) else 0
  have hg : (fun v : Fin n → M => F (range v)) = g ∘ pat := by
    ext1 v
    have h : ∃ v', pat v' = pat v := ⟨v, rfl⟩
    change _ = dite _ _ _
    rw [dite_eq_left h]
    exact hiso _ _ h.choose_spec.symm
  rw [hg]
  exact (measurable_of_countable g).comp hpat

/-- The logarithm of the volume of the labelings with values in an interval of length `w`. -/
noncomputable def logZw (w : ℝ) (S : Set M) : ℝ := Real.log (w ^ S.ncard * Z S)

omit [MeasurableSpace M] in
lemma logZw_congr {N : Type*} [PartialOrder N] (w : ℝ) {S : Set M} {T : Set N} (e : S ≃o T) :
    logZw w S = logZw w T := by
  rw [logZw, logZw, Z_congr e, show S.ncard = T.ncard from Nat.card_congr e.toEquiv]

omit [MeasurableSpace M] in
lemma logZw_eq {w : ℝ} (hw : 0 < w) {S : Set M} (hS : S.Finite) :
    logZw w S = S.ncard * Real.log w + Real.log (Z S) := by
  rw [logZw, Real.log_mul (by positivity) (Z_pos hS).ne', Real.log_pow]

end OrderType

/-! ### Moments of the number of points -/

lemma summable_sq_poisson (r : ℝ≥0) :
    Summable fun n : ℕ => Real.exp (-r) * r ^ n / (n)! * ‖((n : ℝ) ^ 2)‖ := by
  have h1 := (Real.summable_pow_div_factorial (2 * r)).mul_left (4 * Real.exp (-r))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  have h2 : (n : ℝ) ^ 2 ≤ 4 * 2 ^ n := by
    have h3 : n ^ 2 ≤ 4 * 2 ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rcases Nat.lt_or_ge n 3 with h | h
        · interval_cases n <;> norm_num
        · rw [pow_succ 2 n]; nlinarith
    exact_mod_cast h3
  rw [Real.norm_of_nonneg (by positivity), mul_pow]
  have h4 : 0 ≤ Real.exp (-r) * (r : ℝ) ^ n / (n)! := by positivity
  calc _ ≤ Real.exp (-r) * (r : ℝ) ^ n / (n)! * (4 * 2 ^ n) := mul_le_mul_of_nonneg_left h2 h4
    _ = _ := by ring

lemma integral_id_poisson (r : ℝ≥0) : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure]
  have h1 : HasSum (fun n : ℕ => (r : ℝ) ^ n / (n)!) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
  have h2 : HasSum (fun n : ℕ => (Real.exp (-r) * r ^ (n + 1) / (n + 1)!) • ((n + 1 : ℕ) : ℝ))
      (Real.exp (-r) * r * Real.exp r) := by
    refine (h1.mul_left (Real.exp (-r) * r)).congr_fun fun n => ?_
    rw [Nat.factorial_succ, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h3 := (hasSum_nat_add_iff' (f := fun n : ℕ => (Real.exp (-r) * r ^ n / (n)!) • (n : ℝ)) 1
    (g := (r : ℝ))).1 (by
      convert h2 using 1
      rw [mul_right_comm, ← Real.exp_add]; simp)
  exact h3.tsum_eq

section Moments

variable {M : Type*} [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
  [IsProbabilityMeasure Pr] {m : Measure M} {X : Ω → Set M}

lemma map_ncard (hX : IsPoissonProcess m Pr X) {A : Set M} (hA : MeasurableSet A) (h : m A < ∞) :
    Pr.map (fun ω => (X ω ∩ A).ncard) = poissonMeasure (m A).toNNReal := by
  have hm : Measurable fun ω => (X ω ∩ A).ncard :=
    (measurable_of_countable ENat.toNat).comp (hX.measurable_count A hA)
  refine Measure.ext_of_singleton fun n => ?_
  rw [Measure.map_apply hm (measurableSet_singleton _), ← hX.law_count A hA h n]
  refine measure_congr ?_
  filter_upwards [hX.ae_finite hA h] with ω hω
  change (X ω ∩ A).ncard = n ↔ (X ω ∩ A).encard = n
  rw [← hω.cast_ncard_eq, Nat.cast_inj]

lemma measurable_ncard (hX : IsPoissonProcess m Pr X) {A : Set M} (hA : MeasurableSet A) :
    Measurable fun ω => (X ω ∩ A).ncard :=
  (measurable_of_countable ENat.toNat).comp (hX.measurable_count A hA)

/-- The mean number of points. -/
lemma integral_ncard (hX : IsPoissonProcess m Pr X) {A : Set M} (hA : MeasurableSet A)
    (h : m A < ∞) : ∫ ω, ((X ω ∩ A).ncard : ℝ) ∂Pr = (m A).toReal := by
  have h1 : ∫ n : ℕ, (n : ℝ) ∂(Pr.map fun ω => (X ω ∩ A).ncard) = ∫ ω, ((X ω ∩ A).ncard : ℝ) ∂Pr :=
    integral_map (measurable_ncard hX hA).aemeasurable .of_discrete
  rw [← h1, map_ncard hX hA h, integral_id_poisson]
  rfl

lemma integrable_ncard_sq (hX : IsPoissonProcess m Pr X) {A : Set M} (hA : MeasurableSet A)
    (h : m A < ∞) : Integrable (fun ω => ((X ω ∩ A).ncard : ℝ) ^ 2) Pr := by
  have h1 : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (Pr.map fun ω => (X ω ∩ A).ncard) := by
    rw [map_ncard hX hA h]
    exact integrable_poissonMeasure_iff.2 (summable_sq_poisson _)
  exact h1.comp_measurable (measurable_ncard hX hA)

lemma integrable_ncard (hX : IsPoissonProcess m Pr X) {A : Set M} (hA : MeasurableSet A)
    (h : m A < ∞) : Integrable (fun ω => ((X ω ∩ A).ncard : ℝ)) Pr := by
  refine (integrable_ncard_sq hX hA h).mono'
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_ncard hX hA)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have : (X ω ∩ A).ncard ≤ (X ω ∩ A).ncard ^ 2 := Nat.le_self_pow two_ne_zero _
  exact_mod_cast this

end Moments

open Mink

variable {d : ℕ}

/-- The dilation by `ϱ^(-1/D)` followed by the boost of momentum `p`. -/
noncomputable def frame (ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) : Mink d :=
  boost p (ϱ ^ (-(1 : ℝ) / (d + 1)) • z)

lemma frame_measurableEmbedding {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) :
    MeasurableEmbedding (frame ϱ p) := by
  have h1 : MeasurableEmbedding fun z : Mink d => ϱ ^ (-(1 : ℝ) / (d + 1)) • z :=
    measurableEmbedding_const_smul₀ (Real.rpow_pos_of_pos hϱ _).ne'
  exact ((boost p).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding).comp h1

lemma frame_le_iff {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) {z z' : Mink d} :
    frame ϱ p z ≤ frame ϱ p z' ↔ z ≤ z' := by
  have hc := Real.rpow_pos_of_pos hϱ (-(1 : ℝ) / (d + 1))
  rw [frame, frame, boost_le_iff, Mink.le_def, Mink.le_def, x_smul, x_smul, t_smul, t_smul,
    ← smul_sub, ← mul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_le_mul_iff_right₀ hc]

/-- The image of a Poisson process of intensity one has intensity `ϱ`. -/
lemma volume_preimage_frame {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) (A : Set (Mink d)) :
    volume (frame ϱ p ⁻¹' A) = ENNReal.ofReal ϱ * volume A := by
  have hc := Real.rpow_pos_of_pos hϱ (-(1 : ℝ) / (d + 1))
  have h1 : frame ϱ p ⁻¹' A = (fun z => ϱ ^ (-(1 : ℝ) / (d + 1)) • z) ⁻¹' (boostL p ⁻¹' A) := rfl
  have h2 : LinearMap.det (boostL p) ≠ 0 := by
    have := abs_det_boost p
    intro h; rw [h, abs_zero] at this; exact zero_ne_one this
  have h3 : (ϱ ^ (-(1 : ℝ) / (d + 1))) ^ (d + 1) = ϱ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hϱ.le, ← Real.rpow_neg_one]
    congr 1; push_cast; field_simp
  rw [h1, Measure.addHaar_preimage_smul _ hc.ne', Measure.addHaar_preimage_linearMap _ h2,
    finrank_eq, h3, inv_inv, abs_of_pos hϱ, abs_inv, abs_det_boost, inv_one, ENNReal.ofReal_one,
    one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {Ω' : Type*} [MeasurableSpace Ω'] {Pr' : Measure Ω'} [IsProbabilityMeasure Pr']

lemma frame_iso {ϱ : ℝ} (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) (S : Set (Mink d)) :
    Nonempty (↥(frame ϱ p '' S) ≃o S) :=
  ⟨(⟨Equiv.Set.image (frame ϱ p) S (frame_measurableEmbedding hϱ p).injective, by
    intro y z; exact frame_le_iff hϱ p⟩ : S ≃o ↥(frame ϱ p '' S)).symm⟩

/-- **One box**, equality in mean: only the number of points and the length `w` matter. -/
theorem integral_logZw {P : Ω → Set (Mink d)} (hP : IsPoissonProcess volume Pr P)
    {X : Ω' → Set (Mink d)} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hX : IsPoissonProcess (ENNReal.ofReal ϱ • volume) Pr' X) (p : EuclideanSpace ℝ (Fin d))
    {B : Set (Mink d)} (hB : MeasurableSet B) (hBf : volume B < ∞) {w : ℝ} (hw : 0 < w) :
    Integrable (fun ω => logZw w (X ω ∩ frame ϱ p '' B)) Pr' ∧
    ∫ ω, logZw w (X ω ∩ frame ϱ p '' B) ∂Pr'
      = (volume B).toReal * Real.log w + ∫ ω, Real.log (Z (P ω ∩ B)) ∂Pr := by
  have he := frame_measurableEmbedding hϱ p
  have hpre : frame ϱ p ⁻¹' (frame ϱ p '' B) = B := preimage_image_eq _ he.injective
  have hv : ∀ A, volume (frame ϱ p ⁻¹' A) = (ENNReal.ofReal ϱ • volume) A := fun A =>
    volume_preimage_frame hϱ p A
  obtain ⟨G, c, c', hG, hc, hc', hlaw, h1, h2⟩ := law_eq (Pr := Pr) (Pr' := Pr') hP hX he
    (he.measurableSet_image.2 hB) (by rw [← hv, hpre]; exact hBf) (fun A _ _ => hv A)
    (F := logZw w) (F' := logZw w)
    (measurable_of_orderType measurableSet_le' fun S T ⟨e⟩ => logZw_congr w e)
    (fun S _ => logZw_congr w (frame_iso hϱ p S).some)
  rw [hpre] at h1
  have hae : (fun ω => logZw w (P ω ∩ B)) =ᵐ[Pr] fun ω =>
      ((P ω ∩ B).ncard : ℝ) * Real.log w + Real.log (Z (P ω ∩ B)) := by
    filter_upwards [hP.ae_finite hB hBf] with ω hω using logZw_eq hw hω
  have hmF : AEStronglyMeasurable (fun ω => logZw w (P ω ∩ B)) Pr :=
    ((hG.comp hc).aestronglyMeasurable).congr (Filter.EventuallyEq.symm h1)
  have hn := (integrable_ncard hP hB hBf).mul_const (Real.log w)
  have hZ : Integrable (fun ω => Real.log (Z (P ω ∩ B))) Pr := by
    refine (integrable_ncard_sq hP hB hBf).mono' ?_ ?_
    · refine (hmF.sub hn.aestronglyMeasurable).congr ?_
      filter_upwards [hae] with ω hω
      simp only [Pi.sub_apply, hω, add_sub_cancel_left]
    · filter_upwards [hP.ae_finite hB hBf] with ω hω
      exact abs_log_Z_le hω
  have hint : Integrable (fun ω => logZw w (P ω ∩ B)) Pr := (hn.add hZ).congr hae.symm
  have hGi : Integrable G (Pr.map c) :=
    (integrable_map_measure hG.aestronglyMeasurable hc.aemeasurable).2 (hint.congr h1)
  have hGi' : Integrable (G ∘ c') Pr' :=
    (integrable_map_measure hG.aestronglyMeasurable hc'.aemeasurable).1 (hlaw ▸ hGi)
  refine ⟨hGi'.congr (Filter.EventuallyEq.symm h2), ?_⟩
  calc ∫ ω, logZw w (X ω ∩ frame ϱ p '' B) ∂Pr' = ∫ ω, G (c' ω) ∂Pr' := integral_congr_ae h2
    _ = ∫ y, G y ∂(Pr'.map c') := (integral_map hc'.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ y, G y ∂(Pr.map c) := by rw [hlaw]
    _ = ∫ ω, G (c ω) ∂Pr := integral_map hc.aemeasurable hG.aestronglyMeasurable
    _ = ∫ ω, logZw w (P ω ∩ B) ∂Pr := (integral_congr_ae h1).symm
    _ = ∫ ω, (((P ω ∩ B).ncard : ℝ) * Real.log w + Real.log (Z (P ω ∩ B))) ∂Pr :=
      integral_congr_ae hae
    _ = _ := by
      rw [integral_add hn hZ, integral_mul_const, integral_ncard hP hB hBf]

end UniverseBirth
