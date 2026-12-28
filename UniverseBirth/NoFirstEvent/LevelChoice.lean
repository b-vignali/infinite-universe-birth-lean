/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.DeletedPart

/-!
# The choice of the level
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m : ℕ}

/-- One dimension: the increments of a bounded increasing function. -/
lemma telescope_one {F : ℝ → ℝ} (hF : Monotone F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) {k r : ℝ}
    (hk : 0 ≤ k) (hr : 0 ≤ r) : ∫ t in Icc (-r) r, (F (t + k) - F t) ≤ k := by
  have hi : ∀ a b, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hi' : IntervalIntegrable (fun t => F (t + k)) volume (-r) r :=
    (hF.comp (fun _ _ h => add_le_add_left h k)).intervalIntegrable
  rw [intervalIntegral.integral_sub hi' (hi _ _), intervalIntegral.integral_comp_add_right]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi (-r) (-r + k)) (hi (-r + k) (r + k))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi (-r) r) (hi r (r + k))
  have e3 : 0 ≤ ∫ t in (-r)..(-r + k), F t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t
  have e4 : ∫ t in r..(r + k), F t ≤ k := by
    have := intervalIntegral.integral_mono_on (by linarith : r ≤ r + k) (hi r (r + k))
      (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => h1 t
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith
  linarith

/-- **The increments of a bounded increasing function, in a bounded region.** -/
lemma telescope {f : Mink d → ℝ} (hf : Monotone f) (hfm : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (h1 : ∀ z, f z ≤ 1) {A : Set (Mink d)} {r k : ℝ} (hr : 0 ≤ r)
    (hAr : ∀ z ∈ A, ‖z‖ ≤ r) (hk : 0 ≤ k) :
    ∫ v in A, (f (v + time k) - f v) ≤
      k * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := by
  let B : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc (-r) r ×ˢ Metric.closedBall 0 r
  have hBf : (volume : Measure (Mink d)) B < ∞ := by
    change (volume.prod volume) (Icc (-r) r ×ˢ Metric.closedBall 0 r) < ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      measure_closedBall_lt_top
  have hAB : A ⊆ B := fun z hz => by
    have h2 := hAr z hz
    refine ⟨abs_le.1 ((norm_fst_le (z : ℝ × EuclideanSpace ℝ (Fin d))).trans h2), ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_snd_le (z : ℝ × EuclideanSpace ℝ (Fin d))).trans h2
  let G₀ : Mink d → ℝ := fun z => f (z + time k) - f z
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := G₀
  have hG0 : ∀ z : Mink d, 0 ≤ G₀ z := fun z => by
    have h2 := (shiftBy z).monotone (time_nonneg (d := d) hk)
    rw [shiftBy_apply, shiftBy_apply, add_zero] at h2
    exact sub_nonneg.2 (hf h2)
  have hGm : Measurable G₀ := (hfm.comp (measurable_add_const (time k : Mink d))).sub hfm
  have hG1 : ∀ z : Mink d, G₀ z ≤ 1 := fun z => by
    have := h1 (z + time k); have := h0 z
    change f _ - f _ ≤ 1; linarith
  have hGi : IntegrableOn G B (volume.prod volume) :=
    Measure.integrableOn_of_bounded (M := 1) hBf.ne (f := G)
      (show Measurable G from hGm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (Real.norm_of_nonneg (hG0 z)).trans_le (hG1 z))
  have h3 : ∫ v in A, (f (v + time k) - f v) ≤ ∫ z in B, G z ∂(volume.prod volume) :=
    setIntegral_mono_set hGi (Filter.Eventually.of_forall hG0)
      (Filter.Eventually.of_forall hAB)
  refine h3.trans ?_
  have h7 : Integrable G ((volume.restrict (Icc (-r) r)).prod
      (volume.restrict (Metric.closedBall 0 r))) := by
    rw [Measure.prod_restrict]; exact hGi
  rw [← Measure.prod_restrict, integral_prod_symm _ h7]
  have h4 : ∀ x, ∫ t in Icc (-r) r, G (t, x) ≤ k := fun x => by
    have h5 := telescope_one (F := fun t => f ((t, x) : ℝ × EuclideanSpace ℝ (Fin d)))
      (fun s t hst => hf (by
        change ‖x - x‖ ≤ t - s; rw [sub_self, norm_zero]; linarith)) (fun _ => h0 _) (fun _ => h1 _) hk hr
    refine le_trans (le_of_eq ?_) h5
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change f _ - f _ = f _ - f _
    congr 2
    exact Mink.ext rfl (add_zero x)
  have h6 : IntegrableOn (fun x => ∫ t in Icc (-r) r, G (t, x))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := h7.integral_prod_right
  refine (setIntegral_mono h6 (integrableOn_const measure_closedBall_lt_top.ne) h4).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]

/-- The number of levels in an interval. -/
lemma card_levels {e₀ ω x y : ℝ} (hω : 0 < ω) (hxy : x ≤ y) (M : ℕ) :
    (((Finset.range M).filter fun k : ℕ => x ≤ e₀ + k * ω ∧ e₀ + k * ω < y).card : ℝ) ≤
      (y - x) / ω + 1 := by
  set S := (Finset.range M).filter fun k : ℕ => x ≤ e₀ + k * ω ∧ e₀ + k * ω < y
  by_cases hS : S.Nonempty
  · have h1 : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := fun k hk =>
      Finset.mem_Icc.2 ⟨S.min'_le k hk, S.le_max' k hk⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    have a1 := (Finset.mem_filter.1 (S.min'_mem hS)).2.1
    have a2 := (Finset.mem_filter.1 (S.max'_mem hS)).2.2
    have h3 : S.min' hS ≤ S.max' hS := S.min'_le _ (S.max'_mem hS)
    have h4 : (S.card : ℝ) ≤ (S.max' hS : ℝ) + 1 - S.min' hS := by
      have : (S.card : ℝ) ≤ ((S.max' hS + 1 - S.min' hS : ℕ) : ℝ) := by exact_mod_cast h2
      rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
    have h5 : (S.max' hS : ℝ) - S.min' hS ≤ (y - x) / ω := by
      rw [le_div_iff₀ hω]; linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS]
    have : 0 ≤ (y - x) / ω := div_nonneg (by linarith) hω.le
    simp; linarith

/-- **A level whose band has a small volume.** -/
theorem exists_level (b : Bounds (Mink d) m) (hl : Measurable b.lo) {U : Mink d → ℝ}
    (hUm : Measurable U) {A : Set (Mink d)} (hAm : MeasurableSet A) (hAf : volume A ≠ ∞)
    {e₀ ω a S : ℝ} (hω : 0 < ω) (ha : 0 ≤ a) {M : ℕ} (hM : 0 < M)
    (htel : ∫ v in A, ((b.lo (v + time a) : ℝ) / m - b.lo v / m) ≤ a * S) :
    ∃ k < M, (volume (band b U A (e₀ + k * ω) ω a)).toReal ≤
      (a * S / ω + 4 * (volume A).toReal) / M := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast b.m_pos 0
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_from_top
  have hlr := hcast.comp hl
  let B : ℕ → Set (Mink d) := fun k => band b U A (e₀ + k * ω) ω a
  have hBm : ∀ k, MeasurableSet (B k) := fun k => measurableSet_band b hUm hAm hl
  have hBA : ∀ k, B k ⊆ A := fun k v hv => hv.1
  have hBf : ∀ k, volume (B k) ≠ ∞ := fun k => ne_top_of_le_ne_top hAf (measure_mono (hBA k))
  let Δ : Mink d → ℝ := fun v => (b.lo (v + time a) : ℝ) / m - b.lo v / m
  have hΔ0 : ∀ v, 0 ≤ Δ v := fun v => by
    have h2 := (shiftBy v).monotone (time_nonneg (d := d) ha)
    rw [shiftBy_apply, shiftBy_apply, add_zero] at h2
    have : (b.lo v : ℝ) / m ≤ b.lo (v + time a) / m := by gcongr; exact b.lo_mono h2
    exact sub_nonneg.2 this
  have hlo1 : ∀ v, (b.lo v : ℝ) / m ≤ 1 := fun v => (div_le_one hm0).2 (by
    exact_mod_cast (by have := b.lt v; have := b.le v; omega))
  have hΔi : IntegrableOn Δ A := by
    refine Measure.integrableOn_of_bounded (M := 1) hAf
      (((hlr.comp (measurable_add_const _)).div_const _).sub (hlr.div_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (hΔ0 v)]
    have := hlo1 (v + time a)
    have : (0 : ℝ) ≤ b.lo v / m := by positivity
    change _ / _ - _ / _ ≤ (1 : ℝ); linarith
  have h1 : ∑ k ∈ Finset.range M, (volume (B k)).toReal ≤ a * S / ω + 4 * (volume A).toReal := by
    have h2 : ∀ k, (volume (B k)).toReal = ∫ v in A, (B k).indicator (fun _ => (1 : ℝ)) v := fun k => by
      rw [integral_indicator (hBm k), setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_apply (hBm k), inter_eq_left.2 (hBA k)]
    have hii : ∀ k, IntegrableOn ((B k).indicator fun _ => (1 : ℝ)) A := fun k =>
      (integrableOn_const hAf).indicator (hBm k)
    simp only [h2]
    rw [← integral_finsetSum _ fun k _ => hii k]
    have h3 : ∀ v, ∑ k ∈ Finset.range M, (B k).indicator (fun _ => (1 : ℝ)) v ≤ Δ v / ω + 4 := by
      intro v
      have h4 : ∑ k ∈ Finset.range M, (B k).indicator (fun _ => (1 : ℝ)) v =
          ((Finset.range M).filter fun k => v ∈ B k).card := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by simp [indicator]
      rw [h4]
      have h5 := card_levels (e₀ := e₀) (x := U v - b.lo (v + time a) / m - 2 * ω)
        (y := U v - b.lo v / m + ω) hω (by
          have : 0 ≤ (b.lo (v + time a) : ℝ) / m - b.lo v / m := hΔ0 v
          linarith) M
      have h6 : ((Finset.range M).filter fun k => v ∈ B k) ⊆ (Finset.range M).filter fun k : ℕ =>
          U v - b.lo (v + time a) / m - 2 * ω ≤ e₀ + k * ω ∧ e₀ + k * ω < U v - b.lo v / m + ω := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        obtain ⟨-, x1, x2⟩ := hk2
        exact Finset.mem_filter.2 ⟨hk1, by linarith, by linarith⟩
      refine (Nat.cast_le.2 (Finset.card_le_card h6)).trans (h5.trans (le_of_eq ?_))
      change _ = ((b.lo (v + time a) : ℝ) / m - b.lo v / m) / ω + 4
      field_simp
      ring
    refine (integral_mono (integrable_finsetSum _ fun k _ => hii k)
      ((hΔi.div_const ω).add (integrableOn_const hAf)) h3).trans ?_
    have h7 : ∫ v in A, (Δ v / ω + 4) = (∫ v in A, Δ v) / ω + 4 * (volume A).toReal := by
      have i1 : IntegrableOn (fun v => Δ v / ω) A := hΔi.div_const ω
      rw [integral_add i1 (integrableOn_const hAf), integral_div, setIntegral_const, smul_eq_mul,
        Measure.real]
      ring
    refine h7.trans_le ?_
    have : (∫ v in A, Δ v) / ω ≤ a * S / ω := by gcongr
    linarith
  by_contra hne
  push Not at hne
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h8 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hM.ne')
    fun k hk => hne k (Finset.mem_range.1 hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hM'.ne'] at h8
  exact absurd h1 (not_le.2 h8)

end UniverseBirth
