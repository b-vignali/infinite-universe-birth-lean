/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.ConformalTransfer
public import UniverseBirth.NoFirstEvent.LowCeilingGeometry
public import UniverseBirth.Supersolution.CeilingHypotheses

/-!
# Change of scale

* `uni`: the universe with a given growth rate, at all times;
* `scl`: the change of scale `(t, x) ↦ ((t - τ) / l, x / l)`, an isomorphism of the causal order;
* `badProb` and the hypotheses of `ceil_step` are transported.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Stat

variable {d : ℕ}

/-! ### A universe with a given growth rate -/

section Uni

/-- The level of a universe with growth rate `g`, equal to `b` at the time `0`. -/
noncomputable def lev (g : ℝ → ℝ) (b t : ℝ) : ℝ := b + ∫ s in (0 : ℝ)..t, g s

/-- The volume of a universe with growth rate `g`. -/
noncomputable def meas (d : ℕ) (g : ℝ → ℝ) (b : ℝ) : Measure (Mink d) :=
  (volume.withDensity fun t => ENNReal.ofReal (g t * Real.exp (lev g b t))).prod
    (volume : Measure (EuclideanSpace ℝ (Fin d)))

variable {g : ℝ → ℝ} {g₀ g₁ Lg : ℝ} (b : ℝ)

lemma lip_cont (h : ∀ η η', |g η - g η'| ≤ Lg * |η - η'|) : Continuous g := by
  have hL : 0 ≤ Lg := by have := (abs_nonneg _).trans (h 1 0); simpa using this
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lg) fun a b => by
    rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact h a b).continuous

lemma lev_deriv (hc : Continuous g) (t : ℝ) : HasDerivAt (lev g b) (g t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add b

lemma lev_sub_ge (hc : Continuous g) (hg : ∀ η, g₀ ≤ g η) {s t : ℝ} (h : s ≤ t) :
    g₀ * (t - s) ≤ lev g b t - lev g b s :=
  mul_sub_le_image_sub_of_le_deriv (fun x => (lev_deriv b hc x).differentiableAt)
    (fun x => by rw [(lev_deriv b hc x).deriv]; exact hg x) h

lemma lev_cont (hc : Continuous g) : Continuous (lev g b) :=
  continuous_iff_continuousAt.2 fun x => (lev_deriv b hc x).continuousAt

lemma meas_dens (hc : Continuous g) (S : Set (Mink d)) (hS : MeasurableSet S) :
    meas d g b S = ∫⁻ z in S, ENNReal.ofReal (g z.t * Real.exp (lev g b z.t)) := by
  have hm : Measurable fun t => ENNReal.ofReal (g t * Real.exp (lev g b t)) :=
    (hc.mul (Real.continuous_exp.comp (lev_cont b hc))).measurable.ennreal_ofReal
  have h := prod_withDensity_left₀ (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hm.aemeasurable
  have h2 := congrArg (fun m : Measure (ℝ × EuclideanSpace ℝ (Fin d)) => m S) h
  have hS' : MeasurableSet (α := ℝ × EuclideanSpace ℝ (Fin d)) S := hS
  refine h2.trans ?_
  rw [withDensity_apply _ hS']; rfl

lemma lint_Iic (hc : Continuous g) (h0 : 0 < g₀) (hg : ∀ η, g₀ ≤ g η) (t : ℝ) :
    ∫⁻ s in Iic t, ENNReal.ofReal (g s * Real.exp (lev g b s)) = ENNReal.ofReal (Real.exp (lev g b t)) := by
  have hm : StrictMono (lev g b) := fun x y h => by
    have h1 := lev_sub_ge b hc hg h.le
    have h2 := mul_pos h0 (sub_pos.2 h); linarith
  have hd : ∀ s, HasDerivAt (fun s => Real.exp (lev g b s)) (g s * Real.exp (lev g b s)) s := fun s =>
    (lev_deriv b hc s).exp.congr_deriv (mul_comm _ _)
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Iic t) (f := fun s => Real.exp (lev g b s))
    measurableSet_Iic (fun s _ => (hd s).hasDerivWithinAt)
    ((Real.exp_strictMono.comp hm).injective.injOn) (fun _ => 1)
  have h2 : (fun s => Real.exp (lev g b s)) '' Iic t = Ioc 0 (Real.exp (lev g b t)) := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_le_exp.2 (hm.monotone hs)⟩
    · rintro ⟨h3, h4⟩
      have hb : Tendsto (lev g b) atBot atBot := by
        refine tendsto_atBot_mono' _ ?_
          (tendsto_atBot_add_const_left _ (lev g b 0) (tendsto_id.const_mul_atBot h0))
        filter_upwards [eventually_le_atBot 0] with x hx
        have := lev_sub_ge b hc hg hx; simp only [id]; linarith
      obtain ⟨s, h5, h6⟩ := ((hb.eventually_le_atBot (Real.log y)).and (eventually_le_atBot t)).exists
      have h7 : Real.log y ≤ lev g b t := by
        rw [← Real.log_exp (lev g b t)]; exact Real.log_le_log h3 h4
      obtain ⟨r, hr, h8⟩ := intermediate_value_Icc h6 (lev_cont b hc).continuousOn ⟨h5, h7⟩
      exact ⟨r, hr.2, by change Real.exp (lev g b r) = y; rw [h8, Real.exp_log h3]⟩
  rw [h2, setLIntegral_one, Real.volume_Ioc, sub_zero] at h1
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Iic fun s _ => ?_
  rw [mul_one, abs_of_pos (mul_pos (h0.trans_le (hg s)) (Real.exp_pos _))]

lemma meas_vol (hc : Continuous g) (h0 : 0 < g₀) (hg : ∀ η, g₀ ≤ g η) (t : ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) :
    meas d g b {z | z.t ≤ t ∧ z.x ∈ Q} = ENNReal.ofReal (Real.exp (lev g b t)) * volume Q := by
  rw [← lint_Iic b hc h0 hg t, ← withDensity_apply _ measurableSet_Iic]
  exact Measure.prod_prod (Iic t) Q

lemma meas_past (hc : Continuous g) (h0 : 0 < g₀) (hg : ∀ η, g₀ ≤ g η) (z : Mink d) :
    meas d g b (Iic z) < ∞ := by
  have hsub : Iic z ⊆ ⋃ n : ℕ, {w : Mink d | w.t ≤ z.t - n ∧ w.x ∈ Metric.closedBall z.x (n + 1)} := by
    intro w hw
    have h1 : ‖z.x - w.x‖ ≤ z.t - w.t := hw
    have h2 : 0 ≤ z.t - w.t := (norm_nonneg _).trans h1
    refine mem_iUnion.2 ⟨⌊z.t - w.t⌋₊, ?_, ?_⟩
    · have := Nat.floor_le h2; linarith
    · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      exact h1.trans (Nat.lt_floor_add_one _).le
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  have hterm : ∀ n : ℕ, meas d g b {w : Mink d | w.t ≤ z.t - n ∧ w.x ∈ Metric.closedBall z.x (n + 1)} ≤
      ENNReal.ofReal (Real.exp (lev g b z.t) * a * Real.exp g₀ * (((n + 1 : ℕ) : ℝ) ^ d * Real.exp (-g₀) ^ (n + 1))) := fun n => by
    rw [meas_vol b hc h0 hg, Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace,
      Fintype.card_fin, ha, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := lev_sub_ge b hc hg (show z.t - n ≤ z.t by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : Real.exp (lev g b (z.t - n)) ≤ Real.exp (lev g b z.t) * (Real.exp g₀ * Real.exp (-g₀) ^ (n + 1)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast; linarith
    calc _ ≤ (Real.exp (lev g b z.t) * (Real.exp g₀ * Real.exp (-g₀) ^ (n + 1))) * (((n : ℝ) + 1) ^ d * a) := by gcongr
      _ = _ := by push_cast; ring
  have hs : Summable fun n : ℕ => Real.exp (lev g b z.t) * a * Real.exp g₀ *
      (((n + 1 : ℕ) : ℝ) ^ d * Real.exp (-g₀) ^ (n + 1)) := by
    refine Summable.mul_left _ ?_
    refine (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ d * Real.exp (-g₀) ^ n) 1).2 ?_
    refine summable_pow_mul_geometric_of_norm_lt_one d ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  exact ((measure_mono hsub).trans (measure_iUnion_le _)).trans_lt
    ((tsum_le_tsum hterm).trans_lt hs.tsum_ofReal_lt_top)

/-- **The universe with the growth rate `g`.** -/
noncomputable def uni (d : ℕ) (g : ℝ → ℝ) (g₀ g₁ Lg b a : ℝ) (h0 : 0 < g₀) (hg : ∀ η, g₀ ≤ g η)
    (hg' : ∀ η, g η ≤ g₁) (hL : ∀ η η', |g η - g η'| ≤ Lg * |η - η'|) : Uni d where
  μ := meas d g b
  v := lev g b
  g := g
  g₀ := g₀
  g₁ := g₁
  Lg := Lg
  η₁ := a
  g₀_pos := h0
  g_ge := hg
  g_le := hg'
  g_lip := hL
  deriv_v := lev_deriv b (lip_cont hL)
  dens := fun S hS _ => meas_dens b (lip_cont hL) S hS
  vol := fun t _ Q _ => meas_vol b (lip_cont hL) h0 hg t Q
  trans := fun y S hS => by
    let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := Prod.map id (· + y)
    let m := (volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (g t * Real.exp (lev g b t))
    have h1 : MeasurePreserving G (m.prod volume) (m.prod volume) :=
      (MeasurePreserving.id _).prod (measurePreserving_add_right volume y)
    have hS' : MeasurableSet (α := ℝ × EuclideanSpace ℝ (Fin d)) S := hS
    exact h1.measure_preimage hS'.nullMeasurableSet
  past := meas_past b (lip_cont hL) h0 hg
  ac := (withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl

end Uni

/-! ### The change of scale -/

/-- The change of scale. -/
noncomputable def scl (d : ℕ) (τ : ℝ) {l : ℝ} (hl : 0 < l) : Mink d ≃o Mink d where
  toFun z := ((z.t - τ) / l, l⁻¹ • z.x)
  invFun z := (τ + l * z.t, l • z.x)
  left_inv z := by
    refine Mink.ext ?_ ?_
    · change τ + l * ((z.t - τ) / l) = z.t; field_simp; ring
    · change l • (l⁻¹ • z.x) = z.x; rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  right_inv z := by
    refine Mink.ext ?_ ?_
    · change (τ + l * z.t - τ) / l = z.t; field_simp; ring
    · change l⁻¹ • (l • z.x) = z.x; rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  map_rel_iff' := by
    intro z w
    change ‖l⁻¹ • w.x - l⁻¹ • z.x‖ ≤ (w.t - τ) / l - (z.t - τ) / l ↔ ‖w.x - z.x‖ ≤ w.t - z.t
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le, ← sub_div,
      inv_mul_le_iff₀ hl, mul_div_cancel₀ _ hl.ne']
    constructor <;> intro h <;> linarith

section Scl

variable (τ : ℝ) {l : ℝ} (hl : 0 < l)

@[simp] lemma scl_t (z : Mink d) : (scl d τ hl z).t = (z.t - τ) / l := rfl
@[simp] lemma scl_x (z : Mink d) : (scl d τ hl z).x = l⁻¹ • z.x := rfl

/-- The point sent to the origin. -/
def orig (d : ℕ) (τ : ℝ) : Mink d := (τ, 0)

lemma scl_eq (z : Mink d) : scl d τ hl z = l⁻¹ • (z - orig d τ) := by
  refine Mink.ext ?_ ?_
  · change (z.t - τ) / l = l⁻¹ * (z.t - τ); ring
  · change l⁻¹ • z.x = l⁻¹ • (z.x - 0); rw [sub_zero]

lemma scl_meas : Measurable (scl d τ hl) := by
  have e : (scl d τ hl : Mink d → Mink d) = fun z => l⁻¹ • (z - orig d τ) :=
    funext fun z => scl_eq τ hl z
  rw [e]
  exact ((continuous_id.sub continuous_const).const_smul l⁻¹).measurable

lemma scl_vol (A : Set (Mink d)) : volume (scl d τ hl ⁻¹' A) = ENNReal.ofReal (l ^ (d + 1)) * volume A := by
  have e : scl d τ hl ⁻¹' A = (fun z => z - orig d τ) ⁻¹' ((l⁻¹ • ·) ⁻¹' A) := by
    ext z; simp only [mem_preimage]; rw [scl_eq]
  simp only [sub_eq_add_neg] at e
  rw [e, measure_preimage_add_right, Measure.addHaar_preimage_smul _ (inv_pos.2 hl).ne', Mink.finrank_eq,
    inv_pow, inv_inv, abs_of_pos (by positivity)]

lemma scl_lint {A : Set (Mink d)} (hA : MeasurableSet A) {ρ : Mink d → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z in scl d τ hl ⁻¹' A, ρ (scl d τ hl z) = ENNReal.ofReal (l ^ (d + 1)) * ∫⁻ z in A, ρ z := by
  have h1 : (volume : Measure (Mink d)).map (scl d τ hl) = ENNReal.ofReal (l ^ (d + 1)) • volume :=
    Measure.ext fun B hB => by rw [Measure.map_apply (scl_meas τ hl) hB, scl_vol]; rfl
  rw [← setLIntegral_map hA hρ (scl_meas τ hl), h1, Measure.restrict_smul, lintegral_smul_measure]; rfl

end Scl

/-! ### Transport -/

/-- `badProb` depends only on the order. -/
lemma badProb_image {M N : Type*} [PartialOrder M] [PartialOrder N] (e : M ≃o N) (S : Set M)
    (V : N → ℝ) (g : ℝ) : badProb (e '' S) V g = badProb S (V ∘ e) g := by
  classical
  by_cases hS : S.Finite
  · have := hS.fintype
    have := (hS.image e).fintype
    rw [badProb_eq, badProb_eq]
    let i : S ≃o e '' S := ⟨Equiv.Set.image e S e.injective, fun {a b} => e.le_iff_le⟩
    have h2 := volume_measurePreserving_piCongrLeft (fun _ : e '' S => ℝ) i.toEquiv
    have hv : ∀ (f : S → ℝ) (x : S), MeasurableEquiv.piCongrLeft (fun _ : e '' S => ℝ) i.toEquiv f (i x) = f x :=
      fun f x => Equiv.piCongrLeft_apply_apply (fun _ : e '' S => ℝ) i.toEquiv f x
    rw [← h2.measure_preimage_equiv, Z_congr i]
    congr 3
    ext f
    simp only [mem_preimage, mem_ofPred_eq, labelings]
    refine and_congr (and_congr ?_ ?_) ?_
    · constructor
      · intro h a; have := h (i a); rwa [hv] at this
      · intro h a; obtain ⟨a, rfl⟩ := i.surjective a; rw [hv]; exact h a
    · constructor
      · intro h a b hab; have := h (i a) (i b) (i.le_iff_le.2 hab); rwa [hv, hv] at this
      · intro h a b hab
        obtain ⟨a, rfl⟩ := i.surjective a
        obtain ⟨b, rfl⟩ := i.surjective b
        rw [hv, hv]; exact h a b (i.le_iff_le.1 hab)
    · constructor
      · rintro ⟨a, h⟩; obtain ⟨a, rfl⟩ := i.surjective a; rw [hv] at h; exact ⟨a, h⟩
      · rintro ⟨a, h⟩; exact ⟨i a, by rw [hv]; exact h⟩
  · have h2 : ¬ (e '' S).Finite := fun h => hS (h.of_finite_image e.injective.injOn)
    rw [badProb, badProb, dite_eq_right hS, dite_eq_right h2]

/-- In `ceil_step` the volume matters only in a window. -/
noncomputable def withMeasure {Λ n : ℝ} (S : Ceil d Λ n) (ν : Measure (Mink d)) (W : Set (Mink d))
    (hW : ∀ A ⊆ W, MeasurableSet A → ν A = S.μ A) (hD : S.D ⊆ W)
    (hN : ∀ c ∈ S.N, ∀ z, ‖z - c‖ ≤ 1 / Λ → z ∈ W) (hν : ν ≪ volume) : Ceil d Λ n :=
  { S with
    μ := ν
    hμ := hν
    μD := by rw [hW _ hD S.measD]; exact S.μD
    dens := fun A hA h => by
      rw [hW A (fun z hz => by obtain ⟨c, hc, h1⟩ := h z hz; exact hN c hc z h1) hA]
      exact S.dens A hA h }

/-- The same for the ceiling of a configuration: the window is its convex region. -/
lemma exists_withMeasure {C : Cfg d} (T : C.Reg) (hρ : 4 / T.Λ ≤ T.ρ) (ν : Measure (Mink d))
    (hW : ∀ A ⊆ C.s, MeasurableSet A → ν A = C.U.μ A) (hν : ν ≪ volume) :
    ∃ S : Ceil d T.Λ (Real.exp C.y), S.μ = ν ∧ S.D = T.D ∧ S.U = T.V :=
  ⟨withMeasure (T.ceil hρ) ν C.s hW T.D_sub_s (fun c hc z hz => by
    have h := (T.near hρ hc (z := z - c) (hz.trans (div_le_div_of_nonneg_right one_le_two T.Λ_pos.le))).2
    rwa [add_sub_cancel] at h) hν, rfl, rfl, rfl⟩

end Stat

end UniverseBirth
