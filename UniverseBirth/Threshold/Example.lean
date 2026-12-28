/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Examples
public import UniverseBirth.Threshold.TheoremB1

/-!
# An example for Theorem B (1): `a(t) = t`, for `t > 0`

Here `ℓ = 1 / (d + 1)` is constant, so the expansion is nearly linear at late times and its birth blur is
infinite: there is no order-invariant measure. The past of an event is cut into the slabs where `s` lies
between `t / 2^(n+1)` and `t / 2^n`, in order to show that its volume is finite.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace UniverseBirth

/-- The expansion `a(t) = t`, `t > 0`. For `d = 1` this is the quadrant of the plane. -/
noncomputable def linE : Expansion where
  tmin := 0
  tmax := ⊤
  a := fun t => t
  nonempty := ⟨1, by exact_mod_cast one_pos, EReal.coe_lt_top 1⟩
  pos := fun _ h _ => EReal.coe_pos.1 h
  lipschitz := LipschitzWith.id.locallyLipschitz.locallyLipschitzOn

lemma linE_I : linE.I = Ioi 0 := by
  ext t
  exact ⟨fun h => EReal.coe_pos.1 h.1, fun h => ⟨EReal.coe_pos.2 h, EReal.coe_lt_top t⟩⟩

lemma linE_V (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : linE.V d t = ENNReal.ofReal (t ^ (d + 1) / (d + 1)) := by
  have h : ∀ s, linE.a s = s := fun _ => rfl
  simp only [Expansion.V, h]
  rw [linE_I, Ioi_inter_Iic, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le ht, integral_pow]
  · simp
  · exact (continuous_pow d).integrableOn_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using pow_nonneg hs.1.le _

lemma linE_ell (d : ℕ) {t : ℝ} (ht : 0 < t) : linE.ell d t = 1 / (d + 1) := by
  have h : linE.a t = t := rfl
  rw [Expansion.ell, linE_V d ht.le, ENNReal.toReal_ofReal (by positivity), h]
  field_simp

lemma linE_infinite (d : ℕ) : linE.InfiniteVolume d := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hx : (0 : ℝ) < (r + 1) * (d + 1) := by positivity
  have h1 : 1 ≤ ((r : ℝ) + 1) * (d + 1) := by nlinarith [r.2, (d.cast_nonneg : (0 : ℝ) ≤ d), mul_nonneg r.2 (d.cast_nonneg : (0 : ℝ) ≤ d)]
  refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ∈ linE.I) => linE.V d t) (((r : ℝ) + 1) * (d + 1)) (by rw [linE_I]; exact hx))
  rw [linE_V d hx.le, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity)]
  have h2 : (r + 1) * ((d : ℝ) + 1) ≤ ((r + 1) * (d + 1)) ^ (d + 1) := le_self_pow₀ h1 (Nat.succ_ne_zero d)
  linarith [(by positivity : (0 : ℝ) < d + 1), add_mul (r : ℝ) 1 ((d : ℝ) + 1)]

lemma linE_regular (d : ℕ) : linE.RegularLate d := by
  refine ⟨linE_infinite d, 0, 1, by rw [linE_I]; exact (one_pos : (0 : ℝ) < 1), Eventually.of_forall fun t ht _ => ?_⟩
  rw [linE_I] at ht
  have h : (fun s => Real.log (linE.ell d s)) =ᶠ[𝓝 t] fun _ => Real.log (1 / (d + 1)) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < t from ht)] with s hs
    rw [linE_ell d hs]
  rw [h.deriv_eq]; simp

lemma linE_eta {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : linE.eta s t = Real.log (t / s) := by
  have h : ∀ s, linE.a s = s := fun _ => rfl
  simp only [Expansion.eta, h]
  exact integral_inv_of_pos hs ht

lemma linE_finitePasts (d : ℕ) : linE.FinitePasts d := by
  intro q
  have hq : 0 < q.time := by have := q.time_mem; rwa [linE_I] at this
  obtain ⟨T, hT⟩ : ∃ T, T = q.time := ⟨_, rfl⟩
  rw [← hT] at hq
  have hsub : Iic q ⊆ ⋃ n : ℕ, {p : linE.Spacetime d | p.time ∈ Iic (T * (1 / 2) ^ n) ∧
      p.position ∈ Metric.closedBall q.position (n + 1)} := by
    intro p hp
    have hp0 : 0 < p.time := by have := p.time_mem; rwa [linE_I] at this
    have hle : p.time / T ≤ 1 := by rw [div_le_one hq, hT]; exact hp.1
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hp0 hq) hle
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · rw [div_le_iff₀ hq] at hn2; exact hn2.trans_eq (mul_comm _ _)
    · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      refine hp.2.trans ?_
      rw [← hT, linE_eta hp0 hq, ← inv_div, Real.log_inv]
      have h1 := Real.log_le_log (by positivity) hn1.le
      rw [Real.log_pow, one_div, Real.log_inv] at h1
      have h2 := Real.log_two_lt_d9
      push_cast at h1
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  refine (measure_mono hsub).trans_lt ((measure_iUnion_le _).trans_lt ?_)
  have hb : ∀ n : ℕ, linE.vol d {p : linE.Spacetime d | p.time ∈ Iic (T * (1 / 2) ^ n) ∧
      p.position ∈ Metric.closedBall q.position (n + 1)} ≤
      ENNReal.ofReal (T ^ (d + 1) * (((n : ℝ) + 1) ^ d * (1 / 2) ^ n)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro n
    have hn : (0 : ℝ) < T * (1 / 2) ^ n := by positivity
    rw [Expansion.vol_prod measurableSet_Iic measurableSet_closedBall]
    have e : (∫⁻ s in linE.I ∩ Iic (T * (1 / 2) ^ n), ENNReal.ofReal (linE.a s ^ d)) =
      ENNReal.ofReal ((T * (1 / 2) ^ n) ^ (d + 1) / (d + 1)) := linE_V d hn.le
    rw [e, Measure.addHaar_closedBall _ _ (by positivity : (0 : ℝ) ≤ n + 1), finrank_euclideanSpace_fin,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : ((1 / 2 : ℝ) ^ n) ^ (d + 1) ≤ (1 / 2) ^ n :=
      pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (Nat.succ_ne_zero d)
    have h2 : (T * (1 / 2) ^ n) ^ (d + 1) / (d + 1) ≤ T ^ (d + 1) * (1 / 2) ^ n := by
      refine (div_le_self (by positivity) (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])).trans ?_
      rw [mul_pow]; gcongr
    calc _ ≤ T ^ (d + 1) * (1 / 2) ^ n * ((n : ℝ) + 1) ^ d := by gcongr
      _ = _ := by ring
  refine (tsum_le_tsum hb).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ measure_closedBall_lt_top
  have hs : Summable fun n : ℕ => T ^ (d + 1) * (((n : ℝ) + 1) ^ d * (1 / 2) ^ n) := by
    refine Summable.mul_left _ ?_
    have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d
      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_lt_top

lemma linE_blur (d : ℕ) : linE.blur d = ∞ := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hsub : Ioi ((d : ℝ) + 1) ⊆ {t ∈ linE.I | 1 ≤ linE.V d t} := fun t ht => by
    have ht : (d : ℝ) + 1 < t := ht
    have ht0 : 0 < t := by linarith
    refine ⟨by rw [linE_I]; exact ht0, ?_⟩
    rw [linE_V d ht0.le, ENNReal.one_le_ofReal, le_div_iff₀ hd, one_mul]
    exact ht.le.trans (le_self_pow₀ (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]) (Nat.succ_ne_zero d))
  by_contra hcon
  have h1 : (∫⁻ t in Ioi ((d : ℝ) + 1), ENNReal.ofReal (1 / (d + 1) * t⁻¹)) < ∞ := by
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hcon)
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hd.trans ht
    have h : linE.a t = t := rfl
    rw [linE_ell d ht0, linE_V d ht0.le, ENNReal.toReal_ofReal (by positivity), h]
    congr 1; field_simp; ring
  have h2 : IntegrableOn (fun t : ℝ => 1 / ((d : ℝ) + 1) * t⁻¹) (Ioi ((d : ℝ) + 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact h1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : 0 < t := hd.trans ht
      positivity
  apply not_integrableOn_Ioi_inv (a := (d : ℝ) + 1)
  have h3 : IntegrableOn (fun t : ℝ => ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1) * t⁻¹)) (Ioi ((d : ℝ) + 1)) :=
    Integrable.const_mul h2 _
  refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioi
  field_simp

/-- For `a(t) = t`, `t > 0`, every hypothesis of Theorem B (1) holds, the birth blur is infinite, and almost
every sprinkling carries no order-invariant measure. -/
theorem example_threshold (d : ℕ) (hd : 1 ≤ d) : linE.FinitePasts d ∧ linE.RegularLate d ∧
    linE.blur d = ∞ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω)
    (Pr : Measure Ω) (_ : IsProbabilityMeasure Pr) (X : Ω → Set (linE.Spacetime d)),
    IsPoissonProcess (linE.vol d) Pr X ∧ ∀ᵐ ω ∂Pr, ¬ ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ := by
  refine ⟨linE_finitePasts d, linE_regular d, linE_blur d, ?_⟩
  obtain ⟨Ω, i1, Pr, i2, X, hX⟩ := Expansion.exists_sprinkling (linE_finitePasts d)
  refine ⟨Ω, i1, Pr, i2, X, hX, ?_⟩
  filter_upwards [theoremB1 d hd linE (linE_finitePasts d) (linE_regular d) Ω Pr X hX] with ω hω h
  exact (hω.1.1 h).ne (linE_blur d)

end UniverseBirth
