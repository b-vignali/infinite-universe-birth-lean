/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.PoissonExistence
public import UniverseBirth.NoFirstEvent.SlowGrowth

/-!
# Two examples: `a(t) = e^t` and `a = 1`, for `t > 0`

The first expansion satisfies every hypothesis of Theorem B (2), the second one those of Theorem A
in the slow case, so these theorems are not empty.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

universe u

namespace UniverseBirth

/-- The expansion `a(t) = e^t`, `t > 0`. -/
noncomputable def expE : Expansion where
  tmin := 0
  tmax := ⊤
  a := Real.exp
  nonempty := ⟨1, by exact_mod_cast one_pos, EReal.coe_lt_top 1⟩
  pos := fun t _ _ => Real.exp_pos t
  lipschitz := (Real.contDiff_exp.locallyLipschitz (𝕂 := ℝ)).locallyLipschitzOn

lemma expE_I : expE.I = Ioi 0 := by
  ext t
  exact ⟨fun h => EReal.coe_pos.1 h.1, fun h => ⟨EReal.coe_pos.2 h, EReal.coe_lt_top t⟩⟩

lemma expE_horizon : expE.Horizon := by
  refine ⟨1, by rw [expE_I]; exact mem_Ioi.2 (one_pos : (0 : ℝ) < 1), ?_⟩
  have h : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  rw [expE_I]
  refine (h.mono_set inter_subset_left).congr_fun (fun t _ => Real.exp_neg t)
    (measurableSet_Ioi.inter measurableSet_Ici)

lemma expE_infinite (d : ℕ) : expE.InfiniteVolume d := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hr : (r : ℝ) + 1 ∈ expE.I := by rw [expE_I]; exact mem_Ioi.2 (by positivity)
  refine le_trans ?_ (le_iSup₂ (f := fun t _ => expE.V d t) _ hr)
  have h1 : ∫⁻ _ in expE.I ∩ Iic ((r : ℝ) + 1), (1 : ℝ≥0∞) ≤ expE.V d (r + 1) := by
    refine setLIntegral_mono' (Expansion.measurableSet_I.inter measurableSet_Iic) fun s hs => ?_
    rw [expE_I] at hs
    rw [ENNReal.one_le_ofReal]
    exact one_le_pow₀ (Real.one_le_exp (mem_Ioi.1 hs.1).le)
  refine le_trans ?_ h1
  rw [setLIntegral_one, expE_I, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma expE_finitePasts (d : ℕ) : expE.FinitePasts d := by
  intro q
  have hq : 0 < q.time := by have := q.time_mem; rwa [expE_I] at this
  have hsub : Iic q ⊆ {p : expE.Spacetime d | p.time ∈ Iic q.time ∧
      p.position ∈ Metric.closedBall q.position q.time} := by
    intro p hp
    have hp0 : 0 < p.time := by have := p.time_mem; rwa [expE_I] at this
    refine ⟨hp.1, ?_⟩
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    refine hp.2.trans ?_
    have h1 : expE.eta p.time q.time ≤ ∫ _ in p.time..q.time, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hp.1 (Expansion.intervalIntegrable_inv p.time_mem q.time_mem)
        intervalIntegrable_const fun u hu =>
          inv_le_one_of_one_le₀ (Real.one_le_exp (hp0.le.trans hu.1))
    refine h1.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  refine (measure_mono hsub).trans_lt ?_
  rw [Expansion.vol_prod measurableSet_Iic measurableSet_closedBall]
  refine ENNReal.mul_lt_top ?_ measure_closedBall_lt_top
  have h2 : (∫⁻ s in expE.I ∩ Iic q.time, ENNReal.ofReal (expE.a s ^ d))
      ≤ ∫⁻ _ in expE.I ∩ Iic q.time, ENNReal.ofReal (Real.exp q.time ^ d) :=
    setLIntegral_mono' (Expansion.measurableSet_I.inter measurableSet_Iic) fun s hs =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.exp_pos s).le (Real.exp_le_exp.2 hs.2) d)
  refine h2.trans_lt ?_
  rw [setLIntegral_const, expE_I, Ioi_inter_Iic, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- For `a(t) = e^t`, `t > 0`, almost every sprinkling carries a faithful order-invariant measure:
everything can be born. This is Theorem B (2) with no hypothesis left on the expansion. -/
theorem expE_birth (d : ℕ) (hd : 1 ≤ d) {Ω : Type u} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (X : Ω → Set (expE.Spacetime d))
    (hX : IsPoissonProcess (expE.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, ∃ μ : Measure (ℕ → X ω), UniverseBirth.IsOrderInvariant μ ∧ IsFaithful μ :=
  theoremB2 d hd expE (expE_finitePasts d) expE_horizon (expE_infinite d) Ω Pr X hX

/-- There is such a sprinkling (in universe `0`), so the previous statement is not empty. -/
theorem example_birth (d : ℕ) (hd : 1 ≤ d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
    (_ : IsProbabilityMeasure Pr) (X : Ω → Set (expE.Spacetime d)),
    IsPoissonProcess (expE.vol d) Pr X ∧
    ∀ᵐ ω ∂Pr, ∃ μ : Measure (ℕ → X ω), UniverseBirth.IsOrderInvariant μ ∧ IsFaithful μ := by
  obtain ⟨Ω, i1, Pr, i2, X, hX⟩ := Expansion.exists_sprinkling (expE_finitePasts d)
  exact ⟨Ω, i1, Pr, i2, X, hX, expE_birth d hd Pr X hX⟩

/-- The static universe `a = 1`, `t > 0`. -/
noncomputable def oneE : Expansion where
  tmin := 0
  tmax := ⊤
  a := fun _ => 1
  nonempty := ⟨1, by exact_mod_cast one_pos, EReal.coe_lt_top 1⟩
  pos := fun _ _ _ => one_pos
  lipschitz := (LipschitzWith.const (1 : ℝ)).locallyLipschitz.locallyLipschitzOn

lemma oneE_I : oneE.I = Ioi 0 := by
  ext t
  exact ⟨fun h => EReal.coe_pos.1 h.1, fun h => ⟨EReal.coe_pos.2 h, EReal.coe_lt_top t⟩⟩

lemma oneE_V (d : ℕ) (t : ℝ) : oneE.V d t = ENNReal.ofReal t := by
  have h : ∀ s, oneE.a s = 1 := fun _ => rfl
  simp only [Expansion.V, h, one_pow, ENNReal.ofReal_one]
  rw [setLIntegral_one, oneE_I, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]

lemma oneE_finitePasts (d : ℕ) : oneE.FinitePasts d := by
  intro q
  have hsub : Iic q ⊆ {p : oneE.Spacetime d | p.time ∈ Iic q.time ∧
      p.position ∈ Metric.closedBall q.position q.time} := by
    intro p hp
    have hp0 : 0 < p.time := by have := p.time_mem; rwa [oneE_I] at this
    refine ⟨hp.1, ?_⟩
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    refine hp.2.trans ?_
    have h : ∀ s, oneE.a s = 1 := fun _ => rfl
    simp only [Expansion.eta, h, inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  refine (measure_mono hsub).trans_lt ?_
  rw [Expansion.vol_prod measurableSet_Iic measurableSet_closedBall]
  exact ENNReal.mul_lt_top ((oneE_V d _).trans_lt ENNReal.ofReal_lt_top) measure_closedBall_lt_top

/-- In the static universe with a beginning, almost every sprinkling carries no order-invariant
measure, and first births escape uniformly. This is the slow case of Theorem A with no hypothesis
left on the expansion. -/
theorem oneE_no_birth (d : ℕ) (hd : 1 ≤ d) {Ω : Type u} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (X : Ω → Set (oneE.Spacetime d))
    (hX : IsPoissonProcess (oneE.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, (¬ ∃ μ : Measure (ℕ → X ω), UniverseBirth.IsOrderInvariant μ) ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
        ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) → K ≤ D.card → firstIn D B ≤ ε := by
  refine theoremA_slow d hd oneE rfl rfl (oneE_finitePasts d)
    ⟨0, 0, Eventually.of_forall fun t _ => by
      have h : oneE.a = fun _ => 1 := rfl
      rw [h]; simp⟩ (fun L t₀ => ⟨max t₀ (max L 0 + 1), le_max_left _ _, ?_⟩) Ω Pr X hX
  have h : ∀ s, oneE.a s = 1 := fun _ => rfl
  have h1 := le_max_left L 0
  have h2 := le_max_right L 0
  have h3 := le_max_right t₀ (max L 0 + 1)
  rw [Expansion.ell, oneE_V, h, one_pow, div_one, ENNReal.toReal_ofReal] <;> linarith

/-- There is such a sprinkling (in universe `0`), so the previous statement is not empty. -/
theorem example_no_birth (d : ℕ) (hd : 1 ≤ d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω)
    (Pr : Measure Ω) (_ : IsProbabilityMeasure Pr) (X : Ω → Set (oneE.Spacetime d)),
    IsPoissonProcess (oneE.vol d) Pr X ∧
    ∀ᵐ ω ∂Pr, ¬ ∃ μ : Measure (ℕ → X ω), UniverseBirth.IsOrderInvariant μ := by
  obtain ⟨Ω, i1, Pr, i2, X, hX⟩ := Expansion.exists_sprinkling (oneE_finitePasts d)
  refine ⟨Ω, i1, Pr, i2, X, hX, ?_⟩
  filter_upwards [oneE_no_birth d hd Pr X hX] with ω hω using hω.1

end UniverseBirth
