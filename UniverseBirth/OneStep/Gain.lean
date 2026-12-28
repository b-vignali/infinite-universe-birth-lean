/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.UpperBoundGridCube

/-!
# The gain of a supersolution

`U` is a function with a good rest frame at every point of `N`, and `ϱ Y` has negative divergence.
A labeling between the bounds `b` that lies below `U` on a large set has a volume much smaller than
expected: this is the sum over the cubes of a grid of the bounds of `cube_upper`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m : ℕ}

/-- The point `c` moved up by one box at rest. -/
noncomputable def lift (T : ℝ) (ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d)) : Mink d := frame ϱ p (time T)

/-- Local data near the region `A`, on the neighborhood `N`: density `ϱ`, momentum `p` of the rest
frame of `U`, length `σ` of its gradient; `R` is the radius, `κ` and `η` are the errors. -/
structure Nice (U : Mink d → ℝ) (μ : Measure (Mink d)) (A N : Set (Mink d)) (ϱ σ : Mink d → ℝ)
    (p : Mink d → EuclideanSpace ℝ (Fin d)) (R κ η ϱ₀ ϱ₁ σ₀ σ₁ : ℝ) : Prop where
  N_meas : MeasurableSet N
  N_bdd : Bornology.IsBounded N
  thick : ∀ v ∈ A, ∀ c, ‖v - c‖ ≤ R → c ∈ N
  ϱ_meas : Measurable ϱ
  σ_meas : Measurable σ
  p_meas : Measurable p
  η_nonneg : 0 ≤ η
  η_le : η ≤ 1 / 2
  ϱ₀_pos : 0 < ϱ₀
  ϱ₁_pos : 0 < ϱ₁
  σ₀_pos : 0 < σ₀
  ϱ_ge : ∀ c ∈ N, ϱ₀ ≤ ϱ c
  ϱ_le : ∀ c ∈ N, ϱ c ≤ ϱ₁
  σ_ge : ∀ c ∈ N, σ₀ ≤ σ c
  σ_le : ∀ c ∈ N, σ c ≤ σ₁
  taylor : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ R →
    |U (c + z) - U c - σ c * (boost (-(p c)) z).t| ≤ κ
  dens_ge : ∀ c ∈ N, ∀ S ⊆ Metric.closedBall c R, MeasurableSet S →
    ENNReal.ofReal ((1 - η) * ϱ c) * volume S ≤ μ S
  dens_le : ∀ c ∈ N, ∀ S ⊆ Metric.closedBall c R, MeasurableSet S →
    μ S ≤ ENNReal.ofReal ((1 + η) * ϱ c) * volume S

lemma norm_le_of_mem_box {α : ℝ} {z : Mink d} (hz : z ∈ box α α) : ‖z‖ ≤ (d + 1) * α := by
  have hα : 0 < α := hz.1.1.trans hz.1.2
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : ‖z.t‖ ≤ (d + 1) * α := by
    rw [Real.norm_of_nonneg hz.1.1.le]; have := hz.1.2; nlinarith
  have h2 : ‖z.x‖ ≤ (d + 1) * α := by
    have h3 : ‖z.x‖ ≤ ∑ i, ‖z.x i‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_left (by positivity) |>.2 ?_ |>.trans le_rfl
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
    refine h3.trans ((Finset.sum_le_card_nsmul _ _ α fun i _ => ?_).trans ?_)
    · rw [Real.norm_eq_abs, abs_le]; have := hz.2 i; constructor <;> linarith [this.1, this.2]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith
  exact max_le h1 h2

lemma boost_neg_boost (p : EuclideanSpace ℝ (Fin d)) (z : Mink d) : boost (-p) (boost p z) = z := by
  rw [boost_apply, boost_apply, boostL_neg]

/-- The increment of the linear part of `U` in one box. -/
lemma boost_lift (T ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    (boost (-p) (lift T ϱ p)).t = dil d ϱ * T := by
  rw [lift, frame_eq, map_smul, boost_neg_boost]; rfl

/-- The deficit of the labels under `U - e`. -/
noncomputable def deficit (b : Bounds (Mink d) m) (U : Mink d → ℝ) (𝒯 : Set (Mink d)) (e : ℝ)
    (v : Mink d) : ℝ := 𝒯ᶜ.indicator (fun v => max (U v - e - b.hi v / m) 0) v

/-- The band where the labels cross `U - e`. -/
def band (b : Bounds (Mink d) m) (U : Mink d → ℝ) (A : Set (Mink d)) (e ω a : ℝ) : Set (Mink d) :=
  {v ∈ A | U v - e - 2 * ω ≤ b.lo (v + time a) / m ∧ (b.lo v : ℝ) / m < U v - e + ω}

lemma measurableSet_band (b : Bounds (Mink d) m) {U : Mink d → ℝ} {A : Set (Mink d)} {e ω a : ℝ}
    (hUm : Measurable U) (hAm : MeasurableSet A) (hl : Measurable b.lo) :
    MeasurableSet (band b U A e ω a) := by
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_from_top
  have e1 : band b U A e ω a = A ∩ ({v | U v - e - 2 * ω ≤ b.lo (v + time a) / m} ∩
    {v | (b.lo v : ℝ) / m < U v - e + ω}) := rfl
  rw [e1]
  refine hAm.inter (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le ((hUm.sub_const e).sub_const _)
      ((hcast.comp (hl.comp (measurable_add_const _))).div_const _)
  · exact measurableSet_lt ((hcast.comp hl).div_const _) ((hUm.sub_const e).add_const _)

/-- A cube where all labels are under `U - e - ω`. -/
def Good (b : Bounds (Mink d) m) (U : Mink d → ℝ) (𝒯 : Set (Mink d)) (e ω α : ℝ) (c : Mink d) :
    Prop := ∀ y ∈ boxAt α c, y ∉ 𝒯 ∧ (b.hi y : ℝ) / m < U y - e - ω

lemma shrunk_add {α δ : ℝ} {z e : Mink d} (hz : z ∈ shrunk α δ) (he : ‖e‖ ≤ δ) :
    z + e ∈ box α α := by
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

lemma Template.integrable_mul {α δ B : ℝ} {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
    (hχ : Template α δ B χ χ') (c : Mink d) {f : Mink d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ v, |f v| ≤ C) : Integrable fun v => χ (v - c) * f v :=
  (hχ.integrable.comp_sub_right c).mul_bdd (c := C) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

section Deficit

variable (b : Bounds (Mink d) m) {U : Mink d → ℝ} {𝒯 : Set (Mink d)} {e : ℝ}

lemma deficit_nonneg (v : Mink d) : 0 ≤ deficit b U 𝒯 e v :=
  indicator_nonneg (fun _ _ => le_max_right _ _) _

lemma deficit_le_one (hU : ∀ v ∉ 𝒯, U v ≤ 1) (he : 0 ≤ e) (v : Mink d) : deficit b U 𝒯 e v ≤ 1 := by
  by_cases hv : v ∈ 𝒯
  · rw [deficit, indicator_of_notMem (by simpa using hv)]; exact zero_le_one
  · rw [deficit, indicator_of_mem (by simpa using hv)]
    refine max_le ?_ zero_le_one
    have : (0 : ℝ) ≤ b.hi v / m := by positivity
    linarith [hU v hv]

lemma measurable_deficit (hU : Measurable U) (h𝒯 : MeasurableSet 𝒯) (hh : Measurable b.hi) :
    Measurable (deficit b U 𝒯 e) :=
  (((hU.sub_const e).sub (((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp hh).div_const _)).max
    measurable_const).indicator h𝒯.compl

lemma deficit_pos {v : Mink d} (h : deficit b U 𝒯 e v ≠ 0) :
    v ∉ 𝒯 ∧ deficit b U 𝒯 e v = U v - e - b.hi v / m ∧ (b.hi v : ℝ) / m < U v - e := by
  by_cases hv : v ∈ 𝒯
  · rw [deficit, indicator_of_notMem (by simpa using hv)] at h; exact absurd rfl h
  · have h1 : deficit b U 𝒯 e v = max (U v - e - b.hi v / m) 0 :=
      indicator_of_mem (s := 𝒯ᶜ) (by simpa using hv) _
    rw [h1] at h ⊢
    have h2 : 0 < U v - e - b.hi v / m := by
      by_contra h3; exact h (max_eq_right (not_lt.1 h3))
    exact ⟨hv, max_eq_left h2.le, by linarith⟩

lemma deficit_eq {ω α : ℝ} (hω : 0 ≤ ω) {c v : Mink d} (h : Good b U 𝒯 e ω α c) (hv : v ∈ boxAt α c) :
    deficit b U 𝒯 e v = U v - e - b.hi v / m := by
  obtain ⟨h1, h2⟩ := h v hv
  rw [deficit, indicator_of_mem (by simpa using h1)]
  exact max_eq_left (by linarith)

/-- The deficit does not increase faster than `U`. -/
lemma deficit_add_le (h𝒯 : IsUpperSet 𝒯) {v h : Mink d} (hh : 0 ≤ h) :
    deficit b U 𝒯 e (v + h) ≤ deficit b U 𝒯 e v + max (U (v + h) - U v) 0 := by
  have hle : v ≤ v + h := by
    have := (shiftBy v).monotone hh
    rwa [shiftBy_apply, shiftBy_apply, add_zero] at this
  by_cases h0 : deficit b U 𝒯 e (v + h) = 0
  · rw [h0]; exact add_nonneg (deficit_nonneg b v) (le_max_right _ _)
  · obtain ⟨h1, h2, h3⟩ := deficit_pos b h0
    have hv : v ∉ 𝒯 := fun hv => h1 (h𝒯 hle hv)
    have h4 : U v - e - b.hi v / m ≤ deficit b U 𝒯 e v := by
      rw [deficit, indicator_of_mem (by simpa using hv)]; exact le_max_left _ _
    have h5 : (b.hi v : ℝ) / m ≤ b.hi (v + h) / m := by
      gcongr; exact b.hi_mono hle
    rw [h2]
    linarith [le_max_left (U (v + h) - U v) 0]

end Deficit

section Local

variable {U : Mink d → ℝ} {μ : Measure (Mink d)} {A N : Set (Mink d)} {ϱ σ : Mink d → ℝ}
    {p : Mink d → EuclideanSpace ℝ (Fin d)} {R κ η ϱ₀ ϱ₁ σ₀ σ₁ : ℝ}
    (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) (b : Bounds (Mink d) m) {𝒯 : Set (Mink d)}
    {e ω α δ B T ε₁ k : ℝ} {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}

include hN

/-- The increment of `U` in one box. -/
lemma Nice.incr {c v h : Mink d} (hc : c ∈ N) (hv : v ∈ boxAt α c) (hR : (d + 2) * α ≤ R)
    (hh : ‖h‖ ≤ α) : |U (v + h) - U v - σ c * (boost (-(p c)) h).t| ≤ 2 * κ := by
  have h1 := norm_le_of_mem_box hv
  have hα : 0 ≤ α := (norm_nonneg _).trans hh
  have h2 := hN.taylor c hc (v - c) (h1.trans (by linarith))
  have h3 := hN.taylor c hc (v - c + h) ((norm_add_le _ _).trans (by linarith))
  rw [show c + (v - c + h) = v + h by abel, map_add, t_add] at h3
  rw [show c + (v - c) = v by abel] at h2
  rw [abs_le] at h2 h3 ⊢
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

/-- **A good cube.** -/
lemma Nice.good_le (hχ : Template α δ B χ χ') (hUm : Measurable U) (h𝒯m : MeasurableSet 𝒯)
    (hl : Measurable b.lo) (hh : Measurable b.hi) (hU1 : ∀ v ∉ 𝒯, U v ≤ 1) (he : 0 ≤ e) (hω : 0 ≤ ω)
    {c h : Mink d} {τ : ℝ}
    (hinc : ∀ v ∈ boxAt α c, |U (v + h) - U v - σ c * (boost (-(p c)) h).t| ≤ 2 * τ)
    (hc : c ∈ N) (hR : (d + 2) * α ≤ R) (hhδ : ‖h‖ ≤ δ) (hhα : ‖h‖ ≤ α)
    (hg : Good b U 𝒯 e ω α c) :
    (∫ v, χ (v - c) * (((b.hi (v + h) : ℝ) - b.lo v) / m)) -
        σ c * (boost (-(p c)) h).t * ∫ v, χ v ≤
      (∫ v, χ (v - c) * (deficit b U 𝒯 e v - deficit b U 𝒯 e (v + h))) + 2 * τ * (∫ v, χ v) +
        ∫ v in boxAt α c, ((b.hi v : ℝ) - b.lo v) / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast b.m_pos 0
  set w := σ c * (boost (-(p c)) h).t
  set u := deficit b U 𝒯 e
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_from_top
  have hum : Measurable u := measurable_deficit b hUm h𝒯m hh
  have hu : ∀ v, |u v| ≤ 1 := fun v => by
    rw [abs_of_nonneg (deficit_nonneg b v)]; exact deficit_le_one b hU1 he v
  have hhi : ∀ v, (b.hi v : ℝ) / m ≤ 1 := fun v => (div_le_one hm).2 (by exact_mod_cast b.le v)
  have hlo : ∀ v, (b.lo v : ℝ) / m ≤ 1 := fun v => (div_le_one hm).2 (by
    exact_mod_cast (by have := b.lt v; have := b.le v; omega))
  have i1 : Integrable fun v => χ (v - c) * (((b.hi (v + h) : ℝ) - b.lo v) / m) :=
    hχ.integrable_mul c (((hcast.comp (hh.comp (measurable_add_const h))).sub
      (hcast.comp hl)).div_const _) (C := 1) fun v => by
      rw [sub_div, abs_le]
      have : (0 : ℝ) ≤ b.hi (v + h) / m := by positivity
      have : (0 : ℝ) ≤ b.lo v / m := by positivity
      constructor <;> linarith [hhi (v + h), hlo v]
  have i2 : Integrable fun v => χ (v - c) * (u v - u (v + h)) :=
    hχ.integrable_mul c (hum.sub (hum.comp (measurable_add_const h))) (C := 2) fun v => by
      refine (abs_sub _ _).trans ?_; linarith [hu v, hu (v + h)]
  have i3 : Integrable fun v => χ (v - c) := hχ.integrable.comp_sub_right c
  have i4 : Integrable ((boxAt α c).indicator fun v => ((b.hi v : ℝ) - b.lo v) / m) := by
    refine (integrable_indicator_iff (measurableSet_boxAt α c)).2 ?_
    refine Measure.integrableOn_of_bounded (M := 1) (by
      rw [volume_boxAt hχ.α_pos]; exact ENNReal.ofReal_ne_top)
      (((hcast.comp hh).sub (hcast.comp hl)).div_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [sub_div, Real.norm_eq_abs, abs_le]
    have : (0 : ℝ) ≤ b.hi v / m := by positivity
    have : (0 : ℝ) ≤ b.lo v / m := by positivity
    constructor <;> linarith [hhi v, hlo v]
  have hI : ∫ v, χ (v - c) = ∫ v, χ v := integral_sub_right_eq_self χ c
  have i5 : Integrable fun v => χ (v - c) * (u v - u (v + h)) + 2 * τ * χ (v - c) :=
    i2.add (i3.const_mul _)
  rw [← hI, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i3.const_mul w),
    ← integral_indicator (measurableSet_boxAt α c),
    ← integral_add i2 (i3.const_mul _), ← integral_add i5 i4]
  refine integral_mono (i1.sub (i3.const_mul w)) (i5.add i4) fun v => ?_
  change χ (v - c) * (((b.hi (v + h) : ℝ) - b.lo v) / m) - w * χ (v - c) ≤
    χ (v - c) * (u v - u (v + h)) + 2 * τ * χ (v - c) +
      (boxAt α c).indicator (fun v => ((b.hi v : ℝ) - b.lo v) / m) v
  have hlh : ∀ v, 0 ≤ ((b.hi v : ℝ) - b.lo v) / m := fun v => by
    have : (b.lo v : ℝ) + 1 ≤ b.hi v := by exact_mod_cast b.lt v
    exact div_nonneg (by linarith) hm.le
  by_cases hv0 : χ (v - c) = 0
  · rw [hv0]
    have := indicator_nonneg (s := boxAt α c) (fun v _ => hlh v) v
    linarith
  · have hs := hχ.supp _ hv0
    have hv : v ∈ boxAt α c := hχ.supp' _ hv0
    have hvh : v + h ∈ boxAt α c := by
      change v + h - c ∈ box α α
      rw [show v + h - c = (v - c) + h by abel]; exact shrunk_add hs hhδ
    have h1 : u v = _ := deficit_eq b hω hg hv
    have h2 : u (v + h) = _ := deficit_eq b hω hg hvh
    have h3 := (abs_le.1 (hinc v hv)).2
    rw [indicator_of_mem hv, h1, h2]
    have h4 := hχ.nonneg (v - c)
    have h5 := hχ.le_one (v - c)
    have h6 := mul_le_mul_of_nonneg_left h3 h4
    have h7 := mul_le_of_le_one_left (hlh v) h5
    have e1 : ((b.hi (v + h) : ℝ) - b.lo v) / m =
        b.hi (v + h) / m - b.hi v / m + ((b.hi v : ℝ) - b.lo v) / m := by ring
    rw [e1]
    nlinarith

/-- In a cube that is not good, the points under `U - e` are in the band. -/
lemma Nice.mem_band (hα : 0 < α) (he0 : 0 ≤ e) (hU1 : ∀ v ∉ 𝒯, U v ≤ 1)
    (hk : ∀ z ∈ N, b.hi z ≤ b.lo (z + time k) + 1) (hk' : ∀ z ∈ N, z ∈ 𝒯 → m ≤ b.lo (z + time k) + 1)
    (hm : 1 / (m : ℝ) ≤ ω / 2)
    (hosc : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ R → |U (c + z) - U c| ≤ ω / 4)
    {c v : Mink d} (hc : c ∈ N) (hR : (2 * d + 3) * α ≤ R) (hg : ¬ Good b U 𝒯 e ω α c)
    (hv : v ∈ boxAt α c) (hvT : v ∉ 𝒯) (hvA : v ∈ A) (hLv : (b.lo v : ℝ) / m < U v - e + ω) :
    v ∈ band b U A e ω (k + (2 * d + 3) * α) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast b.m_pos 0
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm1 : 0 < 1 / (m : ℝ) := by positivity
  set a := k + (2 * d + 3) * α
  refine ⟨hvA, ?_, hLv⟩
  rw [Good] at hg
  push Not at hg
  obtain ⟨y, hy, hy2⟩ := hg
  have n1 := norm_le_of_mem_box hv
  have n2 := norm_le_of_mem_box hy
  have n3 : ‖v - y‖ ≤ R := by
    have := norm_sub_le (v - c) (y - c)
    rw [sub_sub_sub_cancel_right] at this
    nlinarith
  have hyN : y ∈ N := hN.thick v hvA y n3
  have o1 := (abs_le.1 (hosc c hc (v - c) (by nlinarith))).2
  have o2 := (abs_le.1 (hosc c hc (y - c) (by nlinarith))).1
  rw [add_sub_cancel] at o1 o2
  have hya : y + time k ≤ v + time a := by
    have x1 := (norm_snd_le ((v - c) : ℝ × EuclideanSpace ℝ (Fin d))).trans n1
    have x2 := (norm_snd_le ((y - c) : ℝ × EuclideanSpace ℝ (Fin d))).trans n2
    have x3 := norm_sub_le (v - c).x (y - c).x
    change ‖v.x + 0 - (y.x + 0)‖ ≤ v.t + a - (y.t + k)
    have x4 : v.x + 0 - (y.x + 0) = (v - c).x - (y - c).x := by simp
    rw [x4]
    have t1 : 0 < v.t - c.t := hv.1.1
    have t2 : y.t - c.t < α := hy.1.2
    change ‖(v - c).x‖ ≤ _ at x1
    change ‖(y - c).x‖ ≤ _ at x2
    nlinarith
  have hlo : (b.lo (y + time k) : ℝ) / m ≤ b.lo (v + time a) / m := by
    gcongr; exact b.lo_mono hya
  by_cases hyT : y ∈ 𝒯
  · have h6 : (m : ℝ) ≤ b.lo (y + time k) + 1 := by exact_mod_cast hk' y hyN hyT
    have h7 : (1 : ℝ) - 1 / m ≤ b.lo (y + time k) / m := by
      rw [sub_le_iff_le_add, ← add_div, one_le_div hm0]; exact h6
    have := hU1 v hvT
    linarith
  · have h6 : (b.hi y : ℝ) ≤ b.lo (y + time k) + 1 := by exact_mod_cast hk y hyN
    have h7 : (b.hi y : ℝ) / m - 1 / m ≤ b.lo (y + time k) / m := by
      rw [sub_le_iff_le_add, ← add_div]; gcongr
    have := hy2 hyT
    linarith

/-- **Any cube**: a lower bound for the change of the deficit. -/
lemma Nice.bad_ge (hχ : Template α δ B χ χ') (hUm : Measurable U) (h𝒯m : MeasurableSet 𝒯)
    (h𝒯 : IsUpperSet 𝒯) (hl : Measurable b.lo)
    (hh : Measurable b.hi) (hU1 : ∀ v ∉ 𝒯, U v ≤ 1)
    (hA : ∀ v ∉ 𝒯, ε₁ < U v → v ∈ A) (hAm : MeasurableSet A) (hk0 : 0 ≤ k)
    (hk : ∀ z ∈ N, b.hi z ≤ b.lo (z + time k) + 1) (hk' : ∀ z ∈ N, z ∈ 𝒯 → m ≤ b.lo (z + time k) + 1)
    (he0 : 0 ≤ ε₁) (hω : 0 < ω) (he : ε₁ + ω ≤ e) (hm : 1 / (m : ℝ) ≤ ω / 2)
    (hosc : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ R → |U (c + z) - U c| ≤ ω / 4)
    {c h : Mink d} {τ : ℝ}
    (hinc : ∀ v ∈ boxAt α c, |U (v + h) - U v - σ c * (boost (-(p c)) h).t| ≤ 2 * τ)
    (hc : c ∈ N) (hR : (2 * d + 3) * α ≤ R) (hhα : ‖h‖ ≤ α) (hh0 : 0 ≤ h)
    (hw : σ c * (boost (-(p c)) h).t + 2 * τ ≤ ω) (hw0 : 0 ≤ σ c * (boost (-(p c)) h).t + 2 * τ)
    (hg : ¬ Good b U 𝒯 e ω α c) :
    -((σ c * (boost (-(p c)) h).t + 2 * τ) *
        (volume (boxAt α c ∩ band b U A e ω (k + (2 * d + 3) * α))).toReal) ≤
      ∫ v, χ (v - c) * (deficit b U 𝒯 e v - deficit b U 𝒯 e (v + h)) := by
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_from_top
  have hm0 : (0 : ℝ) < m := by exact_mod_cast b.m_pos 0
  have hα := hχ.α_pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set W := σ c * (boost (-(p c)) h).t + 2 * τ
  set u := deficit b U 𝒯 e
  set a := k + (2 * d + 3) * α
  have he0' : 0 ≤ e := by linarith
  have hum : Measurable u := measurable_deficit b hUm h𝒯m hh
  have hu : ∀ v, |u v| ≤ 1 := fun v => by
    rw [abs_of_nonneg (deficit_nonneg b v)]; exact deficit_le_one b hU1 he0' v
  have hBm := measurableSet_band b hUm hAm hl (e := e) (ω := ω) (a := a)
  have hSm := (measurableSet_boxAt α c).inter hBm
  have hSf : volume (boxAt α c ∩ band b U A e ω a) ≠ ∞ := ne_top_of_le_ne_top (by
    rw [volume_boxAt hα]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
  have i2 : Integrable fun v => χ (v - c) * (u v - u (v + h)) :=
    hχ.integrable_mul c (hum.sub (hum.comp (measurable_add_const h))) (C := 2) fun v => by
      refine (abs_sub _ _).trans ?_; linarith [hu v, hu (v + h)]
  have e1 : -(W * (volume (boxAt α c ∩ band b U A e ω a)).toReal) =
      ∫ v, (boxAt α c ∩ band b U A e ω a).indicator (fun _ => -W) v := by
    rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, Measure.real]; ring
  rw [e1]
  refine integral_mono ((integrable_indicator_iff hSm).2 (integrableOn_const hSf)) i2 fun v => ?_
  change _ ≤ χ (v - c) * (u v - u (v + h))
  have hneg : (boxAt α c ∩ band b U A e ω a).indicator (fun _ => -W) v ≤ 0 :=
    indicator_nonpos (fun _ _ => by linarith) v
  by_cases hv0 : χ (v - c) = 0
  · rw [hv0, zero_mul]; exact hneg
  by_cases hu0 : u (v + h) = 0
  · rw [hu0, sub_zero]; exact hneg.trans (mul_nonneg (hχ.nonneg _) (deficit_nonneg b v))
  have hv : v ∈ boxAt α c := hχ.supp' _ hv0
  have h3 := (abs_le.1 (hinc v hv)).2
  have h4 := deficit_add_le b (U := U) (e := e) h𝒯 (v := v) hh0
  have hinc : U (v + h) - U v ≤ W := by linarith
  have h5 := max_le hinc hw0
  obtain ⟨hv1, -, hv2⟩ := deficit_pos b hu0
  have hle : v ≤ v + h := by
    have := (shiftBy v).monotone hh0
    rwa [shiftBy_apply, shiftBy_apply, add_zero] at this
  have hvT : v ∉ 𝒯 := fun hv => hv1 (h𝒯 hle hv)
  have hhi0 : (0 : ℝ) ≤ b.hi (v + h) / m := by positivity
  have hvA : v ∈ A := hA v hvT (by linarith)
  have hLv : (b.lo v : ℝ) / m < U v - e + ω := by
    have h6 : (b.lo v : ℝ) ≤ b.hi (v + h) := by
      exact_mod_cast (by have := b.lt v; have := b.hi_mono hle; omega)
    have h7 : (b.lo v : ℝ) / m ≤ b.hi (v + h) / m := by gcongr
    linarith
  have hband : v ∈ band b U A e ω a :=
    hN.mem_band b hα he0' hU1 hk hk' hm hosc hc hR hg hv hvT hvA hLv
  rw [indicator_of_mem (show v ∈ boxAt α c ∩ band b U A e ω a from ⟨hv, hband⟩)]
  have c0 := hχ.nonneg (v - c)
  have c1 := hχ.le_one (v - c)
  have : -W ≤ u v - u (v + h) := by linarith
  nlinarith

end Local

end UniverseBirth
