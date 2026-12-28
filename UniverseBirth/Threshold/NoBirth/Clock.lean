/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.RegularScale
public import UniverseBirth.Threshold.NoBirth.LevelInequalities

/-!
# The clock of a regular universe

`qt` is `ℓ²` at the levels after `v(η₁)`, `lm v = ∫_v^{v+1} qt` is a smooth version, and `Lm` a primitive.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Sink

variable {d : ℕ} (U : Reg d)

/-- `ℓ²`, constant before the level of `η₁`. -/
noncomputable def qt (w : ℝ) : ℝ := U.len (max w (U.v U.η₁)) ^ 2
/-- The bound of the variation of `ℓ²` between `s` and `m s`. -/
noncomputable def gm (m : ℝ) : ℝ := Real.exp (2 * |U.C₀| * Real.log m)
noncomputable def lm (v : ℝ) : ℝ := ∫ r in v..(v + 1), qt U r
noncomputable def lm' (v : ℝ) : ℝ := qt U (v + 1) - qt U v
noncomputable def Lm (v : ℝ) : ℝ := ∫ r in (0 : ℝ)..v, lm U r

lemma qt_pos (w : ℝ) : 0 < qt U w := pow_pos (U.len_pos _) 2
lemma qt_eq {w : ℝ} (h : U.v U.η₁ ≤ w) : qt U w = U.len w ^ 2 := by rw [qt, max_eq_left h]
lemma one_le_gm {m : ℝ} (h : 1 ≤ m) : 1 ≤ gm U m :=
  Real.one_le_exp (mul_nonneg (by positivity) (Real.log_nonneg h))

lemma log_qt_le {r s : ℝ} (hr : U.v U.η₁ ≤ r) (hs : U.v U.η₁ ≤ s) :
    |Real.log (qt U r) - Real.log (qt U s)| ≤ 2 * |U.C₀| * |Real.log r - Real.log s| := by
  wlog h : s ≤ r generalizing r s
  · rw [abs_sub_comm, abs_sub_comm (Real.log r)]; exact this hs hr (le_of_not_ge h)
  have h0 : 0 < s := by linarith [U.one_le_v]
  have h1 := U.len_regular hs h
  have h2 : 0 ≤ Real.log r - Real.log s := sub_nonneg.2 (Real.log_le_log h0 h)
  rw [qt_eq U hr, qt_eq U hs, Real.log_pow, Real.log_pow, ← mul_sub, abs_mul, abs_of_nonneg h2, mul_assoc]
  have h3 : |((2 : ℕ) : ℝ)| = 2 := by norm_num
  rw [h3]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h2)) zero_le_two

lemma qt_le {r s m : ℝ} (hr : U.v U.η₁ ≤ r) (hs : U.v U.η₁ ≤ s) (h1 : r ≤ m * s) (h2 : s ≤ m * r) :
    qt U r ≤ gm U m * qt U s := by
  have hr0 : 0 < r := by linarith [U.one_le_v]
  have hs0 : 0 < s := by linarith [U.one_le_v]
  have hm : 0 < m := pos_of_mul_pos_left (hr0.trans_le h1) hs0.le
  have h3 : |Real.log r - Real.log s| ≤ Real.log m := by
    have h4 := Real.log_le_log hr0 h1
    have h5 := Real.log_le_log hs0 h2
    rw [Real.log_mul hm.ne' hs0.ne'] at h4
    rw [Real.log_mul hm.ne' hr0.ne'] at h5
    rw [abs_le]; constructor <;> linarith
  have h6 := (log_qt_le U hr hs).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [gm, ← Real.log_le_log_iff (qt_pos U r) (mul_pos (Real.exp_pos _) (qt_pos U s)),
    Real.log_mul (Real.exp_pos _).ne' (qt_pos U s).ne', Real.log_exp]
  linarith [le_abs_self (Real.log (qt U r) - Real.log (qt U s))]

lemma log_lip {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |Real.log a - Real.log b| ≤ |a - b| := by
  have := Stat.log_sub_le_abs one_pos ha hb; rwa [inv_one, one_mul] at this

lemma qt_cont : Continuous (qt U) := by
  have h1 : Continuous fun w => Real.log (qt U w) := by
    refine Stat.lip_cont (Lg := 2 * |U.C₀|) fun r s => ?_
    have e : ∀ w, qt U w = qt U (max w (U.v U.η₁)) := fun w => by simp [qt]
    rw [e r, e s]
    refine (log_qt_le U (le_max_right _ _) (le_max_right _ _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (log_lip (U.one_le_v.trans (le_max_right _ _)) (U.one_le_v.trans (le_max_right _ _))).trans ?_
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    simp
  have h2 : qt U = fun w => Real.exp (Real.log (qt U w)) := by ext w; rw [Real.exp_log (qt_pos U w)]
  rw [h2]; exact Real.continuous_exp.comp h1

lemma qt_int (a b : ℝ) : IntervalIntegrable (qt U) volume a b := (qt_cont U).intervalIntegrable _ _

lemma lm_deriv (v : ℝ) : HasDerivAt (lm U) (lm' U v) v := by
  have h1 : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, qt U r) (qt U s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (qt_int U _ _)
      (qt_cont U).stronglyMeasurable.stronglyMeasurableAtFilter (qt_cont U).continuousAt
  have h2 := (h1 (v + 1)).comp v ((hasDerivAt_id v).add_const 1)
  rw [mul_one] at h2
  refine (h2.sub (h1 v)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  exact (intervalIntegral.integral_interval_sub_left (qt_int U _ _) (qt_int U _ _)).symm

lemma lm_cont : Continuous (lm U) := continuous_iff_continuousAt.2 fun s => (lm_deriv U s).continuousAt

lemma Lm_deriv (v : ℝ) : HasDerivAt (Lm U) (lm U v) v :=
  intervalIntegral.integral_hasDerivAt_right ((lm_cont U).intervalIntegrable _ _)
    (lm_cont U).stronglyMeasurable.stronglyMeasurableAtFilter (lm_cont U).continuousAt

lemma lm_pos (v : ℝ) : 0 < lm U v :=
  intervalIntegral.intervalIntegral_pos_of_pos (qt_int U _ _) (qt_pos U) (by linarith)

/-- `lm` is `qt` up to the factor `gm 2`. -/
lemma lm_mem {v : ℝ} (hv : U.v U.η₁ ≤ v) : lm U v ≤ gm U 2 * qt U v ∧ qt U v ≤ gm U 2 * lm U v := by
  have h1 := U.one_le_v
  have hi := qt_int U v (v + 1)
  have hc : ∀ c : ℝ, ∫ _ in v..(v + 1), c = c := fun c => by simp
  constructor
  · have := intervalIntegral.integral_mono_on (show v ≤ v + 1 by linarith) hi (intervalIntegrable_const (c := gm U 2 * qt U v))
      (fun r hr => qt_le U (hv.trans hr.1) hv (by linarith [hr.2]) (by linarith [hr.1]))
    rwa [hc] at this
  · have := intervalIntegral.integral_mono_on (show v ≤ v + 1 by linarith) (intervalIntegrable_const (c := qt U v))
      (hi.const_mul (gm U 2)) (fun r hr => qt_le U hv (hv.trans hr.1) (by linarith [hr.1]) (by linarith [hr.2]))
    rwa [hc, intervalIntegral.integral_const_mul] at this

/-- The constant of the relative variation of `lm`. -/
noncomputable def C1 : ℝ := 2 * |U.C₀| * gm U 2 ^ 2
lemma C1_nonneg : 0 ≤ C1 U := by unfold C1; positivity

lemma qt_sub {v r : ℝ} (hv : U.v U.η₁ ≤ v) (hr : r ∈ Icc v (v + 1)) : |qt U r - qt U v| ≤ C1 U / v * lm U v := by
  have h1 := U.one_le_v
  have hv0 : 0 < v := by linarith
  have hg := one_le_gm U (one_le_two)
  have hq := qt_pos U v
  have h2 := qt_le U (hv.trans hr.1) hv (m := 2) (by linarith [hr.2]) (by linarith [hr.1])
  have h3 := Stat.abs_sub_le_log (qt_pos U r) hq h2 (le_mul_of_one_le_left hq.le hg)
  have h4 : |Real.log r - Real.log v| ≤ v⁻¹ := by
    have h5 := Stat.log_sub_le_abs hv0 hr.1 le_rfl
    refine h5.trans ?_
    rw [abs_of_nonneg (by linarith [hr.1])]
    exact mul_le_of_le_one_right (inv_pos.2 hv0).le (by linarith [hr.2])
  have h6 := (log_qt_le U (hv.trans hr.1) hv).trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h7 := (lm_mem U hv).2
  have h8 := lm_pos U v
  have h9 : 0 < gm U 2 := by linarith
  refine h3.trans ?_
  calc _ ≤ gm U 2 * (gm U 2 * lm U v) * (2 * |U.C₀| * v⁻¹) := by gcongr
    _ = _ := by rw [C1]; ring

lemma lm'_le {v : ℝ} (hv : U.v U.η₁ ≤ v) : |lm' U v| ≤ C1 U / v * lm U v :=
  qt_sub U hv ⟨by linarith, le_rfl⟩

lemma qt_lm {v : ℝ} (hv : U.v U.η₁ ≤ v) : |qt U v - lm U v| ≤ C1 U / v * lm U v := by
  have hc : ∀ c : ℝ, ∫ _ in v..(v + 1), c = c := fun c => by simp
  have e : lm U v - qt U v = ∫ r in v..(v + 1), (qt U r - qt U v) := by
    rw [intervalIntegral.integral_sub (qt_int U _ _) intervalIntegrable_const, hc]; rfl
  rw [abs_sub_comm, e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := v + 1) (f := fun r => qt U r - qt U v)
    (C := C1 U / v * lm U v) (fun r hr => by
      rw [uIoc_of_le (by linarith)] at hr
      exact qt_sub U hv ⟨hr.1.le, hr.2⟩)
  simpa using this

lemma Lm_sub_ge {a b m : ℝ} (hab : a ≤ b) (h : ∀ r ∈ Icc a b, m ≤ lm U r) : m * (b - a) ≤ Lm U b - Lm U a := by
  have h1 := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := Lm U)
    (fun x _ => (Lm_deriv U x).continuousAt.continuousWithinAt)
    (fun x _ => (Lm_deriv U x).differentiableAt.differentiableWithinAt)
    (C := m) (fun x hx => by rw [(Lm_deriv U x).deriv]; exact h x (interior_subset hx))
  exact h1 a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab

lemma Lm_sub_le {a b m : ℝ} (hab : a ≤ b) (h : ∀ r ∈ Icc a b, lm U r ≤ m) : Lm U b - Lm U a ≤ m * (b - a) := by
  have h1 := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (f := Lm U)
    (fun x _ => (Lm_deriv U x).continuousAt.continuousWithinAt)
    (fun x _ => (Lm_deriv U x).differentiableAt.differentiableWithinAt)
    (C := m) (fun x hx => by rw [(Lm_deriv U x).deriv]; exact h x (interior_subset hx))
  exact h1 a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab

lemma Lm_mono : Monotone (Lm U) := monotone_of_deriv_nonneg (fun x => (Lm_deriv U x).differentiableAt)
  fun x => by rw [(Lm_deriv U x).deriv]; exact (lm_pos U x).le

/-- The clock of a term with center at the level `V`, for the start `J`. -/
noncomputable def ck (A E : ℝ) (p : ℕ) (J V : ℝ) : Ck := ⟨lm U, lm' U, Lm U, V, A * U.len J ^ 2, 1, E, p⟩

section Near

variable {U} {A E J V v : ℝ} {p : ℕ}

/-- The bound of `lm` near the level `J`. -/
noncomputable def C2 (U : Reg d) : ℝ := gm U 2 * gm U 4
lemma one_le_C2 (U : Reg d) : 1 ≤ C2 U := one_le_mul_of_one_le_of_one_le (one_le_gm U one_le_two) (one_le_gm U (by norm_num))

lemma lm_near (hJ : U.v U.η₁ ≤ J / 4) (h1 : J / 4 ≤ v) (h2 : v ≤ 4 * J) :
    lm U v ≤ C2 U * U.len J ^ 2 ∧ U.len J ^ 2 ≤ C2 U * lm U v := by
  have h0 := U.one_le_v
  have hv : U.v U.η₁ ≤ v := hJ.trans h1
  have hJ' : U.v U.η₁ ≤ J := by linarith
  obtain ⟨a1, a2⟩ := lm_mem U hv
  have b1 := qt_le U hv hJ' (m := 4) h2 (by linarith)
  have b2 := qt_le U hJ' hv (m := 4) (by linarith) h2
  have g0 : 0 ≤ gm U 2 := (Real.exp_pos _).le
  have g4 : 0 ≤ gm U 4 := (Real.exp_pos _).le
  rw [← qt_eq U hJ', C2]
  exact ⟨a1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b1 g0),
    b2.trans (by rw [mul_comm (gm U 2), mul_assoc]; exact mul_le_mul_of_nonneg_left a2 g4)⟩

lemma t0_pos (hA : 1 ≤ A) : 0 < (ck U A E p J V).t₀ := mul_pos (by linarith) (pow_pos (U.len_pos _) 2)

lemma w_near (hA : 1 ≤ A) (hJ : U.v U.η₁ ≤ J / 4) (h1 : J / 4 ≤ v) (h2 : v ≤ 4 * J) :
    (ck U A E p J V).lam v / (ck U A E p J V).t₀ ≤ C2 U / A := by
  have hA0 : 0 < A := by linarith
  have hl := pow_pos (U.len_pos J) 2
  change lm U v / (A * U.len J ^ 2) ≤ _
  rw [div_le_div_iff₀ (mul_pos hA0 hl) hA0]
  have := mul_le_mul_of_nonneg_right (lm_near hJ h1 h2).1 hA0.le
  linarith

/-- The clock of a term near its center. -/
lemma τ_near (hA : 1 ≤ A) (hJ : U.v U.η₁ ≤ J / 4) (h1 : J / 4 ≤ v) (h2 : v ≤ V) (h3 : V ≤ 4 * J) :
    0 ≤ (ck U A E p J V).τ v ∧ (ck U A E p J V).τ v ≤ C2 U * (V - v) := by
  have ht := t0_pos (U := U) (E := E) (p := p) (J := J) (V := V) hA
  have hl := pow_pos (U.len_pos J) 2
  refine ⟨div_nonneg (sub_nonneg.2 (Lm_mono U h2)) ht.le, ?_⟩
  have ht' : 0 < A * U.len J ^ 2 := ht
  change (Lm U V - Lm U v) / (A * U.len J ^ 2) ≤ _
  rw [div_le_iff₀ ht']
  refine (Lm_sub_le U h2 fun r hr => (lm_near hJ (h1.trans hr.1) (hr.2.trans h3)).1).trans ?_
  have h5 : 0 ≤ C2 U * U.len J ^ 2 * (V - v) :=
    mul_nonneg (mul_nonneg (by linarith [one_le_C2 U]) hl.le) (by linarith)
  have := mul_le_mul_of_nonneg_right hA h5
  linarith

/-- The clock of a term far under its center. -/
lemma θ_far (hA : 1 ≤ A) (hJ : U.v U.η₁ ≤ J / 4) (hv : U.v U.η₁ ≤ v) (h1 : v ≤ J / 4) (h2 : J / 2 ≤ V) :
    v * lm U v ≤ gm U 2 ^ 3 * (ck U A E p J V).θ v ∧ J / (4 * A * C2 U) ≤ (ck U A E p J V).τ v := by
  have h0 := U.one_le_v
  have ht := t0_pos (U := U) (E := E) (p := p) (J := J) (V := V) hA
  have hl := pow_pos (U.len_pos J) 2
  have g0 : 0 < gm U 2 := Real.exp_pos _
  have c0 : 0 < C2 U := by linarith [one_le_C2 U]
  have hA0 : 0 < A := by linarith
  have e : (ck U A E p J V).t₀ * (ck U A E p J V).τ v = Lm U V - Lm U v := mul_div_cancel₀ _ ht.ne'
  constructor
  · have h3 : Lm U V - Lm U v ≤ (ck U A E p J V).θ v := by
      rw [← e]; exact mul_le_mul_of_nonneg_left (Ck.τ_le _ _) ht.le
    have h4 := Lm_mono U (show 2 * v ≤ V by linarith)
    have h5 := Lm_sub_ge U (show v ≤ 2 * v by linarith) (m := (gm U 2 ^ 3)⁻¹ * lm U v) fun r hr => by
      rw [inv_mul_le_iff₀ (by positivity)]
      have a1 := (lm_mem U hv).1
      have a2 := (lm_mem U (hv.trans hr.1)).2
      have a3 := qt_le U hv (hv.trans hr.1) (m := 2) (by linarith [hr.1]) hr.2
      calc _ ≤ gm U 2 * (gm U 2 * (gm U 2 * lm U r)) := a1.trans (by gcongr; exact a3.trans (by gcongr))
        _ = _ := by ring
    have h6 : (gm U 2 ^ 3)⁻¹ * lm U v * (2 * v - v) ≤ (ck U A E p J V).θ v := by linarith
    calc v * lm U v = gm U 2 ^ 3 * ((gm U 2 ^ 3)⁻¹ * lm U v * (2 * v - v)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  · have h4 := Lm_mono U h2
    have h4' := Lm_mono U h1
    have h5 := Lm_sub_ge U (show J / 4 ≤ J / 2 by linarith) (m := (C2 U)⁻¹ * U.len J ^ 2) fun r hr => by
      rw [inv_mul_le_iff₀ c0]
      exact (lm_near hJ hr.1 (by linarith [hr.2])).2
    rw [div_le_iff₀ (by positivity)]
    change _ ≤ (Lm U V - Lm U v) / (A * U.len J ^ 2) * _
    have h6 : (C2 U)⁻¹ * U.len J ^ 2 * (J / 2 - J / 4) ≤ Lm U V - Lm U v := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 4 * C2 U / U.len J ^ 2 by positivity)
    have hl' := U.len_pos J
    calc J = (C2 U)⁻¹ * U.len J ^ 2 * (J / 2 - J / 4) * (4 * C2 U / U.len J ^ 2) := by field_simp; ring
      _ ≤ _ := h7
      _ = _ := by field_simp

end Near

end Sink

end UniverseBirth
