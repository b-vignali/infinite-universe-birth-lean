/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Labeling.BadProbability
public import UniverseBirth.Labeling.Codes

/-!
# One step, at one scale
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

namespace Setup

lemma bandVol_nonneg (s : Setup d) : 0 ≤ s.bandVol := by
  have := s.S_nonneg; have := s.k_nonneg; have := s.template.α_pos; have := s.ω_pos
  have := s.V_nonneg
  rw [bandVol]; positivity

lemma lostVol_nonneg (s : Setup d) : 0 ≤ s.lostVol := by
  have := s.ρ_pos; have := s.T_pos; have := s.ℓ_pos; have := s.V_nonneg; have := s.template.α_pos
  rw [lostVol]; positivity

/-- A label far under `U` makes a deficit. -/
lemma deficit_ge (s : Setup d) {b : Bounds (Mink d) s.m} (hb : Fine s b)
    {z : Mink d} (hz : z ∈ s.D) {g₀ e : ℝ} (hbz : (b.lo z : ℝ) / s.m + g₀ ≤ s.U z) (he0 : s.e₀ ≤ e)
    (he : e + s.ωβ + 1 / s.m ≤ g₀ / 2) :
    g₀ / 2 * s.β ^ (d + 1) ≤ ∫ v, deficit b s.U s.𝒯 e v := by
  have hα := s.β_pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hω := s.ω_pos
  have hε := s.he₀
  have hε0 := s.ε₁_nonneg
  have hωβ := s.ωβ_nonneg
  have hk0 := s.k_nonneg
  have hm0 : (0 : ℝ) < s.m := by exact_mod_cast b.m_pos 0
  have hm1 : 0 < 1 / (s.m : ℝ) := by positivity
  have hzT : z ∉ s.𝒯 := disjoint_left.1 s.D_disj hz
  have h0 : (0 : ℝ) ≤ b.lo z / s.m := by positivity
  have hzA : z ∈ s.A := s.hA z hzT (by linarith)
  let c : Mink d := z - time (s.k + (d + 1) * s.β)
  have key : ∀ v ∈ boxAt s.β c, g₀ / 2 ≤ deficit b s.U s.𝒯 e v := by
    intro v hv
    set u := v - c with hu
    have hu1 : u ∈ box s.β s.β := hv
    have hvz : v = z + (u - time (s.k + (d + 1) * s.β)) := by rw [hu]; change v = _; simp only [c]; abel
    have hx : ‖u.x‖ ≤ d * s.β := by
      have h3 : ‖u.x‖ ≤ ∑ i, ‖u.x i‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_left (by positivity) |>.2 ?_ |>.trans le_rfl
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
      refine h3.trans ((Finset.sum_le_card_nsmul _ _ s.β fun i _ => ?_).trans ?_)
      · rw [Real.norm_eq_abs, abs_le]; have := hu1.2 i; constructor <;> linarith [this.1, this.2]
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hut := hu1.1
    have e1 : (time (s.k + (d + 1) * s.β) : Mink d).x = 0 := rfl
    have e2 : (time (s.k + (d + 1) * s.β) : Mink d).t = s.k + (d + 1) * s.β := rfl
    have e3 : (time s.k : Mink d).x = 0 := rfl
    have e4 : (time s.k : Mink d).t = s.k := rfl
    have hle : v + time s.k ≤ z := by
      rw [le_def, hvz]
      simp only [x_add, x_sub, t_add, t_sub, e1, e2, e3, e4]
      have : z.x - (z.x + (u.x - 0) + 0) = -u.x := by abel
      rw [this, norm_neg]
      linarith [hut.2]
    have hle' : v ≤ z := by
      refine le_trans ?_ hle
      have := (shiftBy v).monotone (time_nonneg (d := d) hk0)
      rwa [shiftBy_apply, shiftBy_apply, add_zero] at this
    have hnorm : ‖u - time (s.k + (d + 1) * s.β)‖ ≤ (2 * d + 3) * s.β := by
      refine max_le ?_ ?_
      · change |u.t - (s.k + (d + 1) * s.β)| ≤ _
        rw [abs_le]; constructor <;> nlinarith [hut.1, hut.2, s.hkβ]
      · change ‖u.x - 0‖ ≤ _
        rw [sub_zero]; nlinarith
    have hvN : v ∈ s.N := by
      rw [hvz]; exact (s.hβ z hzA _ hnorm).1
    have hosc := (abs_le.1 (s.hβ z hzA _ hnorm).2).1
    rw [← hvz] at hosc
    have hvT : v ∉ s.𝒯 := fun h => hzT (s.upper𝒯 hle' h)
    have h1 : (b.hi v : ℝ) ≤ b.lo z + 1 := by
      exact_mod_cast (hb.fine v hvN).trans (Nat.succ_le_succ (b.lo_mono hle))
    have h2 : (b.hi v : ℝ) / s.m ≤ b.lo z / s.m + 1 / s.m := by
      rw [← add_div]; gcongr
    rw [deficit, indicator_of_mem (show v ∈ s.𝒯ᶜ from hvT)]
    refine le_max_of_le_left ?_
    linarith
  have hAf : volume s.A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top s.volA
  have hint : Integrable (deficit b s.U s.𝒯 e) := by
    have h1 : IntegrableOn (deficit b s.U s.𝒯 e) s.A :=
      Measure.integrableOn_of_bounded (M := 1) hAf
        (measurable_deficit b s.measU s.meas𝒯 hb.hi_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (deficit_nonneg b v)]
          exact deficit_le_one b s.U_le (by linarith) v)
    refine (integrableOn_iff_integrable_of_support_subset fun v hv => ?_).1 h1
    obtain ⟨h2, -, h3⟩ := deficit_pos b hv
    have : (0 : ℝ) ≤ b.hi v / s.m := by positivity
    exact s.hA v h2 (by linarith)
  have hBm := measurableSet_boxAt s.β c
  have hBf : volume (boxAt s.β c) ≠ ∞ := by rw [volume_boxAt hα]; exact ENNReal.ofReal_ne_top
  calc g₀ / 2 * s.β ^ (d + 1) = ∫ _ in boxAt s.β c, g₀ / 2 := by
        rw [setIntegral_const, Measure.real, volume_boxAt hα, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul, mul_comm]
    _ ≤ ∫ v in boxAt s.β c, deficit b s.U s.𝒯 e v :=
        setIntegral_mono_on (integrableOn_const hBf) hint.integrableOn hBm key
    _ ≤ _ := setIntegral_le_integral hint (Filter.Eventually.of_forall fun v => deficit_nonneg b v)

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {Ω' : Type*} [MeasurableSpace Ω'] {Pr' : Measure Ω'} [IsProbabilityMeasure Pr']

/-- **One step, at one scale.** -/
theorem one_step (s : Setup d) [NullSingletonClass s.μ] [NeZero s.m]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess s.μ Pr X)
    {P' : Ω' → Set (Mink d)} (hP' : IsPoissonProcess volume Pr' P')
    (hLb : ∀ c ∈ s.N, -s.L ≤ Real.log (s.σ c * (dil d ((1 + s.η) * s.ϱ c) * s.T)) +
      (∫ ω, Real.log (Z (P' ω ∩ box s.T s.ℓ)) ∂Pr') / (s.T * s.ℓ ^ d))
    {Rr h : ℝ} (hDf : s.μ s.D < ∞) (hR : (s.μ s.D).toReal ≤ Rr) (hR2 : 2 ≤ Rr) (hh : 1 ≤ h)
    (hhR : h ≤ Rr)
    (hp : 4 * Real.exp (-(h ^ 2 / (4 * Rr))) * (1300 * (s.m : ℝ) ^ 2 * Rr ^ 4) ≤ 1)
    (hp' : 4 * Real.exp (-(h ^ 2 / (4 * Rr))) * (1300 * (s.m' : ℝ) ^ 2 * Rr ^ 4) ≤ 1)
    (Gd : Finset (Mink d)) (hG : ∀ z ∈ s.N, ∃ p ∈ Gd, z ≤ p ∧ p ≤ z + time s.k)
    {g₀ : ℝ} (hg₀ : s.e₀ + s.n * s.ω + s.ωβ + 1 / s.m ≤ g₀ / 2) :
    Pr.real {ω | (s.m : ℝ) ^ Gd.card *
        Real.exp (-(s.γ * (g₀ / 2 * s.β ^ (d + 1))) + s.err Rr h) < badProb (X ω ∩ s.D) s.U g₀} ≤
      (s.m : ℝ) ^ Gd.card * (12 * Real.exp (-(h ^ 2 / (4 * Rr)))) := by
  classical
  have hfine : ∀ c : Code s.m Gd s.𝒯, Fine s c.bounds := fun c =>
    ⟨c.measurable_lo, c.measurable_hi, fun z hz => (c.fine (hG z hz) s.upper𝒯).1,
      fun z hz => (c.fine (hG z hz) s.upper𝒯).2⟩
  choose e b' G K W H using fun c : Code s.m Gd s.𝒯 =>
    s.exists_means c.bounds (hfine c) hX hP' hLb
  let E : Code s.m Gd s.𝒯 → Set Ω := fun c =>
    {ω | -(s.γ * ∫ v, deficit c.bounds s.U s.𝒯 (e c) v) + s.err Rr h <
      c.bounds.logVol (X ω ∩ s.D) - Real.log (Z (X ω ∩ s.D))}
  have hE : ∀ c, Pr.real (E c) ≤ 12 * Real.exp (-(h ^ 2 / (4 * Rr))) := fun c =>
    (H c).likely (hfine c) hX hDf hR hR2 hh hhR hp hp'
      (add_nonneg s.bandVol_nonneg s.lostVol_nonneg)
  have hsub : {ω | (s.m : ℝ) ^ Gd.card *
        Real.exp (-(s.γ * (g₀ / 2 * s.β ^ (d + 1))) + s.err Rr h) < badProb (X ω ∩ s.D) s.U g₀} ⊆
      ⋃ c, E c := by
    intro ω hω
    by_contra hne
    simp only [mem_iUnion, not_exists] at hne
    have hω : (s.m : ℝ) ^ Gd.card * Real.exp (-(s.γ * (g₀ / 2 * s.β ^ (d + 1))) + s.err Rr h) <
      badProb (X ω ∩ s.D) s.U g₀ := hω
    refine absurd hω (not_lt.2 ?_)
    set q := Real.exp (-(s.γ * (g₀ / 2 * s.β ^ (d + 1))) + s.err Rr h)
    set S := X ω ∩ s.D with hS
    by_cases hSf : S.Finite
    swap
    · rw [badProb, dite_eq_right hSf]; positivity
    have := hSf.fintype
    rw [badProb_eq, div_le_iff₀ (Z_pos hSf)]
    have hq : ∀ c : Code s.m Gd s.𝒯, (∃ x ∈ S, (c.bounds.lo x : ℝ) / s.m + g₀ ≤ s.U x) →
        volume (between S (fun x => (c.bounds.lo x : ℝ) / s.m) (fun x => (c.bounds.hi x : ℝ) / s.m)) ≤
          ENNReal.ofReal (q * Z S) := by
      rintro c ⟨x, hx, hbx⟩
      rw [← ofReal_Zb]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hne c
      simp only [E, mem_ofPred_eq, not_lt] at h1
      have h2 := s.deficit_ge (hfine c) hx.2 hbx (H c).e_ge (by linarith [(H c).e_le])
      have h3 := mul_le_mul_of_nonneg_left h2 s.γ_nonneg
      have h4 := c.bounds.vol_pos hSf
      have h5 : Real.log (c.bounds.vol S) ≤
          (-(s.γ * (g₀ / 2 * s.β ^ (d + 1))) + s.err Rr h) + Real.log (Z S) := by
        change Real.log _ - _ ≤ _ at h1
        linarith
      rw [← Real.log_exp (-(s.γ * (g₀ / 2 * s.β ^ (d + 1))) + s.err Rr h),
        ← Real.log_mul (Real.exp_pos _).ne' (Z_pos hSf).ne'] at h5
      exact (Real.log_le_log_iff h4 (mul_pos (Real.exp_pos _) (Z_pos hSf))).1 h5
    have hcov : {f ∈ labelings S 0 1 | ∃ x, f x + g₀ ≤ s.U x} ⊆
        ⋃ c ∈ Finset.univ.filter fun c : Code s.m Gd s.𝒯 =>
          ∃ x ∈ S, (c.bounds.lo x : ℝ) / s.m + g₀ ≤ s.U x,
        between S (fun x => (c.bounds.lo x : ℝ) / s.m) (fun x => (c.bounds.hi x : ℝ) / s.m) := by
      rintro f ⟨hf, x, hx⟩
      obtain ⟨c, hc⟩ := exists_code (m := s.m) Gd s.upper𝒯 hSf
        (fun x hx => disjoint_left.1 s.D_disj hx.2) hf
      refine mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, x.2, ?_⟩, hc⟩
      linarith [(hc.1 x).1]
    have hZ := (Z_pos hSf).le
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun c hc => hq c (Finset.mem_filter.1 hc).2).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_code_le Gd s.𝒯)
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun c _ => hE c).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_code_le Gd s.𝒯

end Setup

end UniverseBirth
