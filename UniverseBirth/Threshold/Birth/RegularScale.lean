/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.ScaleChange
public import UniverseBirth.Threshold.RegularBasics

/-!
# A regular expansion near the level `y`, at the scale `ℓ(y)`

Between the levels `y / 2` and `2 y` the function `ℓ` changes by a bounded factor, so in the coordinates
`((t - τ) / ℓ, x / ℓ)` the expansion is a universe with constants independent of `y`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Stat

variable {d : ℕ}

lemma abs_sub_le_log {G x x' : ℝ} (h : 0 < x) (h' : 0 < x') (hG : x ≤ G) (hG' : x' ≤ G) :
    |x - x'| ≤ G * |Real.log x - Real.log x'| := by
  wlog hx : x' ≤ x generalizing x x'
  · rw [abs_sub_comm, abs_sub_comm (Real.log x)]; exact this h' h hG' hG (le_of_not_ge hx)
  have h1 := Real.log_le_sub_one_of_pos (div_pos h' h)
  rw [Real.log_div h'.ne' h.ne'] at h1
  have h2 : 0 ≤ Real.log x - Real.log x' := sub_nonneg.2 (Real.log_le_log h' hx)
  rw [abs_of_nonneg (sub_nonneg.2 hx), abs_of_nonneg h2]
  have h3 := mul_le_mul_of_nonneg_left h1 h.le
  have e : x * (x' / x - 1) = x' - x := by field_simp
  rw [e] at h3
  have h4 := mul_le_mul_of_nonneg_right hG h2
  linarith

lemma log_sub_le_abs {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ m⁻¹ * |a - b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge h)
  have hb0 := hm.trans_le hb
  have ha0 := hm.trans_le ha
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div ha0.ne' hb0.ne'] at h1
  rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hb0 h))]
  refine h1.trans ?_
  have e : a / b - 1 = b⁻¹ * (a - b) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hb) (sub_nonneg.2 h)

/-- The projection on `[a, b]` is a contraction. -/
lemma clamp_lip (a b x x' : ℝ) : |max a (min b x) - max a (min b x')| ≤ |x - x'| :=
  (abs_max_sub_max_le_max a (min b x) a (min b x')).trans (by
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max b x b x').trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])

variable (U : Reg d)

/-- The bound of the variation of `ℓ` between the levels `y / 2` and `2 y`. -/
noncomputable def G₁ : ℝ := Real.exp (|U.C₀| * Real.log 2)

lemma one_le_G₁ : 1 ≤ G₁ U := Real.one_le_exp (mul_nonneg (abs_nonneg _) (Real.log_nonneg one_le_two))
lemma G₁_pos : 0 < G₁ U := Real.exp_pos _

/-- `y` is large enough for the window of levels `[y / 2, 2 y]` to be after `η₁`. -/
def Win (y : ℝ) : Prop := 2 ≤ y ∧ U.v U.η₁ ≤ y / 2

/-- The times of the levels in the window. -/
noncomputable def tcl (y η : ℝ) : ℝ := max (U.time (y / 2)) (min (U.time (2 * y)) η)

/-- The levels in the window. -/
noncomputable def lcl (y s : ℝ) : ℝ := max (y / 2) (min (2 * y) s)

/-- The growth rate at the scale `ℓ(y)`. -/
noncomputable def gr (y s : ℝ) : ℝ := U.len y * U.g (tcl U y (U.time y + U.len y * s))

/-- The Lipschitz constant of the growth rate. -/
noncomputable def Lgr : ℝ := G₁ U ^ 2 * |U.C₀|

variable {U} {y : ℝ} (hw : Win U y)
include hw

lemma Win.y0 : 0 < y := by linarith [hw.1]

lemma Win.time_mono : U.time (y / 2) ≤ U.time (2 * y) :=
  U.time_strictMono.monotone (by linarith [hw.y0])

lemma lcl_mem (s : ℝ) : lcl y s ∈ Icc (y / 2) (2 * y) :=
  ⟨le_max_left _ _, max_le (by linarith [hw.y0]) (min_le_left _ _)⟩

omit hw in
lemma lcl_of_mem {s : ℝ} (h : s ∈ Icc (y / 2) (2 * y)) : lcl y s = s := by
  rw [lcl, min_eq_right h.2, max_eq_right h.1]

lemma tcl_mem (η : ℝ) : tcl U y η ∈ Icc (U.time (y / 2)) (U.time (2 * y)) :=
  ⟨le_max_left _ _, max_le hw.time_mono (min_le_left _ _)⟩

omit hw in
lemma tcl_of_mem {η : ℝ} (h : η ∈ Icc (U.time (y / 2)) (U.time (2 * y))) : tcl U y η = η := by
  rw [tcl, min_eq_right h.2, max_eq_right h.1]

omit hw in
lemma v_mem_iff {η : ℝ} : U.v η ∈ Icc (y / 2) (2 * y) ↔ η ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := by
  rw [mem_Icc, mem_Icc, U.time_le_iff, U.le_time_iff]

/-- Regularity in the window. -/
lemma reg_abs {s s' : ℝ} (hs : y / 2 ≤ s) (hs' : y / 2 ≤ s') :
    |Real.log (U.len s) - Real.log (U.len s')| ≤ |U.C₀| * |Real.log s - Real.log s'| := by
  wlog h : s' ≤ s generalizing s s'
  · rw [abs_sub_comm, abs_sub_comm (Real.log s)]; exact this hs' hs (le_of_not_ge h)
  have h0 : 0 < s' := by linarith [hw.y0]
  have h1 := U.len_regular (hw.2.trans hs') h
  have h2 : 0 ≤ Real.log s - Real.log s' := sub_nonneg.2 (Real.log_le_log h0 h)
  rw [abs_of_nonneg h2]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h2)

lemma ratio {s : ℝ} (h : s ∈ Icc (y / 2) (2 * y)) :
    U.len s ≤ G₁ U * U.len y ∧ U.len y ≤ G₁ U * U.len s := by
  have hy := hw.y0
  have h0 : 0 < s := by linarith [h.1]
  have h1 := reg_abs hw h.1 (show y / 2 ≤ y by linarith)
  have h2 : |Real.log s - Real.log y| ≤ Real.log 2 := by
    have h3 := Real.log_le_log (by linarith) h.1
    have h4 := Real.log_le_log h0 h.2
    rw [Real.log_div hy.ne' two_ne_zero] at h3
    rw [Real.log_mul two_ne_zero hy.ne'] at h4
    rw [abs_le]; constructor <;> linarith
  have h3 := abs_le.1 (h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
  have p1 := U.len_pos s
  have p2 := U.len_pos y
  constructor
  · rw [← Real.exp_log p1, ← Real.exp_log p2, G₁, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.exp_log p1, ← Real.exp_log p2, G₁, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

omit hw in
lemma g_eq (η : ℝ) : U.g η = (U.len (U.v η))⁻¹ := by rw [Reg.len, U.time_v, one_div, inv_inv]

lemma gr_eq (s : ℝ) : gr U y s = U.len y / U.len (U.v (tcl U y (U.time y + U.len y * s))) := by
  rw [gr, g_eq, div_eq_mul_inv]

lemma gr_le (s : ℝ) : gr U y s ≤ G₁ U := by
  rw [gr_eq hw, div_le_iff₀ (U.len_pos _)]
  exact (ratio hw (v_mem_iff.2 (tcl_mem hw _))).2

lemma gr_ge (s : ℝ) : (G₁ U)⁻¹ ≤ gr U y s := by
  rw [gr_eq hw, le_div_iff₀ (U.len_pos _), inv_mul_le_iff₀ (G₁_pos U)]
  exact (ratio hw (v_mem_iff.2 (tcl_mem hw _))).1

lemma gr_pos (s : ℝ) : 0 < gr U y s := (inv_pos.2 (G₁_pos U)).trans_le (gr_ge hw s)

lemma v_lip {η η' : ℝ} (h : η ∈ Icc (U.time (y / 2)) (U.time (2 * y)))
    (h' : η' ∈ Icc (U.time (y / 2)) (U.time (2 * y))) : |U.v η - U.v η'| ≤ G₁ U / U.len y * |η - η'| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := U.v) (f' := U.g)
    (C := G₁ U / U.len y) (fun x _ => (U.deriv_v x).hasDerivWithinAt) (fun x hx => ?_)
    (convex_Icc (U.time (y / 2)) (U.time (2 * y))) h' h
  · exact h1
  · rw [Real.norm_eq_abs, abs_of_pos (U.g_pos x), le_div_iff₀ (U.len_pos y), g_eq, inv_mul_le_iff₀ (U.len_pos _),
      mul_comm]
    exact (ratio hw (v_mem_iff.2 hx)).2

lemma gr_lip (s s' : ℝ) : |gr U y s - gr U y s'| ≤ Lgr U * |s - s'| := by
  have hy := hw.y0
  have hl := U.len_pos y
  have hG := G₁_pos U
  obtain ⟨η, hη⟩ : ∃ η, η = tcl U y (U.time y + U.len y * s) := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η, η = tcl U y (U.time y + U.len y * s') := ⟨_, rfl⟩
  have m1 : η ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := hη ▸ tcl_mem hw _
  have m2 : η' ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := hη' ▸ tcl_mem hw _
  have h1 : |η - η'| ≤ U.len y * |s - s'| := by
    rw [hη, hη']; refine (clamp_lip _ _ _ _).trans (le_of_eq ?_)
    rw [show U.time y + U.len y * s - (U.time y + U.len y * s') = U.len y * (s - s') by ring, abs_mul,
      abs_of_pos hl]
  have h2 := abs_sub_le_log (gr_pos hw s) (gr_pos hw s') (gr_le hw s) (gr_le hw s')
  have h3 : |Real.log (gr U y s) - Real.log (gr U y s')| = |Real.log (U.len (U.v η)) - Real.log (U.len (U.v η'))| := by
    rw [gr_eq hw, gr_eq hw, ← hη, ← hη', Real.log_div hl.ne' (U.len_pos _).ne',
      Real.log_div hl.ne' (U.len_pos _).ne', sub_sub_sub_cancel_left, abs_sub_comm]
  have w1 := v_mem_iff.2 m1
  have w2 := v_mem_iff.2 m2
  have h4 := reg_abs hw w1.1 w2.1
  have h5 := log_sub_le_abs (by linarith : 0 < y / 2) w1.1 w2.1
  have h6 := v_lip hw m1 m2
  have h7 : (y / 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hw.1])
  calc |gr U y s - gr U y s'| ≤ G₁ U * (|U.C₀| * (1 * (G₁ U / U.len y * (U.len y * |s - s'|)))) := by
        refine h2.trans ?_
        rw [h3]
        gcongr
        refine h4.trans ?_
        gcongr
        refine h5.trans ?_
        gcongr
        exact h6.trans (by gcongr)
    _ = Lgr U * |s - s'| := by rw [Lgr]; field_simp

/-- **The expansion at the scale `ℓ(y)`.** -/
noncomputable def loc (b a : ℝ) : Uni d :=
  uni d (gr U y) (G₁ U)⁻¹ (G₁ U) (Lgr U) b a (inv_pos.2 (G₁_pos U)) (gr_ge hw) (gr_le hw) (gr_lip hw)

lemma gr_cont : Continuous (gr U y) := lip_cont (gr_lip hw)

omit hw in
lemma gr_at {η : ℝ} (h : η ∈ Icc (U.time (y / 2)) (U.time (2 * y))) :
    gr U y ((η - U.time y) / U.len y) = U.len y * U.g η := by
  have hl := U.len_pos y
  rw [gr, show U.time y + U.len y * ((η - U.time y) / U.len y) = η by field_simp; ring, tcl_of_mem h]

lemma g_contOn : ContinuousOn U.g (Icc (U.time (y / 2)) (U.time (2 * y))) := by
  have hl := U.len_pos y
  have h1 : Continuous fun η => gr U y ((η - U.time y) / U.len y) / U.len y :=
    ((gr_cont hw).comp ((continuous_id.sub continuous_const).div_const _)).div_const _
  exact h1.continuousOn.congr fun η h => by
    change _ = gr U y ((η - U.time y) / U.len y) / U.len y
    rw [gr_at h]; field_simp

lemma y_mem : y ∈ Icc (y / 2) (2 * y) := ⟨by linarith [hw.y0], by linarith [hw.y0]⟩

lemma timey_mem : U.time y ∈ Icc (U.time (y / 2)) (U.time (2 * y)) :=
  v_mem_iff.1 (by rw [U.v_time]; exact y_mem hw)

/-- The levels of the two universes, in the window. -/
lemma lev_eq (b : ℝ) {η : ℝ} (h : η ∈ Icc (U.time (y / 2)) (U.time (2 * y))) :
    lev (gr U y) b ((η - U.time y) / U.len y) = b + (U.v η - y) := by
  have hl := U.len_pos y
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun η => lev (gr U y) b ((η - U.time y) / U.len y) - U.v η)
    (f' := fun η => gr U y ((η - U.time y) / U.len y) * (1 / U.len y) - U.g η)
    (C := 0) (fun x _ => ?_) (fun x hx => ?_) (convex_Icc (U.time (y / 2)) (U.time (2 * y))) (timey_mem hw) h
  · rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
    simp only [sub_self, zero_div, U.v_time] at h1
    have h2 : lev (gr U y) b 0 = b := by simp [lev]
    rw [h2] at h1; linarith
  · exact (((lev_deriv b (gr_cont hw) _).comp x (((hasDerivAt_id x).sub_const _).div_const _)).sub
      (U.deriv_v x)).hasDerivWithinAt
  · rw [gr_at hx, norm_le_zero_iff]; field_simp; ring

/-- A level of the window comes from a time of the window. -/
lemma of_lev {b s : ℝ} (h : lev (gr U y) b s ∈ Icc (b - y / 2) (b + y)) :
    U.time y + U.len y * s ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := by
  have hl := U.len_pos y
  have hm : StrictMono (lev (gr U y) b) := fun x x' hx => by
    have h1 := lev_sub_ge b (gr_cont hw) (gr_ge hw) hx.le
    have h2 := mul_pos (inv_pos.2 (G₁_pos U)) (sub_pos.2 hx); linarith
  have h1 := lev_eq hw b (left_mem_Icc.2 hw.time_mono)
  have h2 := lev_eq hw b (right_mem_Icc.2 hw.time_mono)
  rw [U.v_time] at h1 h2
  have h3 := hm.le_iff_le.1 (show lev (gr U y) b ((U.time (y / 2) - U.time y) / U.len y) ≤ lev (gr U y) b s by
    rw [h1]; linarith [h.1])
  have h4 := hm.le_iff_le.1 (show lev (gr U y) b s ≤ lev (gr U y) b ((U.time (2 * y) - U.time y) / U.len y) by
    rw [h2]; linarith [h.2])
  rw [div_le_iff₀ hl] at h3
  rw [le_div_iff₀ hl] at h4
  constructor <;> linarith

/-- The volume in the new coordinates. -/
lemma loc_meas (a : ℝ) {A : Set (Mink d)} (hA : MeasurableSet A)
    (h : ∀ z ∈ A, U.time y + U.len y * z.t ∈ Icc (U.time (y / 2)) (U.time (2 * y))) :
    U.μ (scl d (U.time y) (U.len_pos y) ⁻¹' A) = (loc hw (y + d * Real.log (U.len y)) a).μ A := by
  have hl := U.len_pos y
  have hη : U.η₁ ≤ U.time (y / 2) := U.le_time_iff.2 hw.2
  have hwin : ∀ z ∈ scl d (U.time y) hl ⁻¹' A, z.t ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := fun z hz => by
    have h1 := h _ hz
    rwa [scl_t, show U.time y + U.len y * ((z.t - U.time y) / U.len y) = z.t by field_simp; ring] at h1
  have hc := gr_cont hw
  have hmr : Measurable fun z : Mink d => ENNReal.ofReal (gr U y z.t * Real.exp (lev (gr U y) (y + d * Real.log (U.len y)) z.t)) :=
    (Measurable.comp (hc.mul (Real.continuous_exp.comp (lev_cont _ hc))).measurable measurable_fst).ennreal_ofReal
  have hS : MeasurableSet (scl d (U.time y) hl ⁻¹' A) := scl_meas _ hl hA
  change _ = meas d (gr U y) _ A
  rw [meas_dens _ hc A hA, U.dens _ hS fun z hz => hη.trans (hwin z hz).1]
  have hp : 0 < U.len y ^ (d + 1) := by positivity
  have h1 := scl_lint (U.time y) hl hA hmr
  have h2 : ∫⁻ z in scl d (U.time y) hl ⁻¹' A, ENNReal.ofReal (gr U y (scl d (U.time y) hl z).t *
      Real.exp (lev (gr U y) (y + d * Real.log (U.len y)) (scl d (U.time y) hl z).t)) =
      ENNReal.ofReal (U.len y ^ (d + 1)) *
        ∫⁻ z in scl d (U.time y) hl ⁻¹' A, ENNReal.ofReal (U.g z.t * Real.exp (U.v z.t)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hS fun z hz => ?_
    change ENNReal.ofReal _ = _ * ENNReal.ofReal _
    rw [scl_t, gr_at (hwin z hz), lev_eq hw _ (hwin z hz), ← ENNReal.ofReal_mul hp.le]
    congr 1
    rw [show y + d * Real.log (U.len y) + (U.v z.t - y) = d * Real.log (U.len y) + U.v z.t by ring, Real.exp_add,
      mul_comm (d : ℝ), Real.exp_mul, Real.exp_log hl, Real.rpow_natCast]
    ring
  rw [h2] at h1
  exact (ENNReal.mul_right_inj (by simpa using hp) ENNReal.ofReal_ne_top).1 h1

omit hw in
lemma map_ac : U.μ.map (scl d (U.time y) (U.len_pos y)) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply (scl_meas _ _) hA]
  refine U.ac ?_
  rw [scl_vol, h0, mul_zero]

/-! ### The birth blur after a level -/

/-- `ℓ²` in the window. -/
noncomputable def qq (U : Reg d) (y s : ℝ) : ℝ := U.len (lcl y s) ^ 2

/-- The birth blur after a level. -/
noncomputable def sg (U : Reg d) (y s : ℝ) : ℝ := (U.tail (U.time y)).toReal - ∫ r in y..s, qq U y r

lemma qq_mem (s : ℝ) : qq U y s ∈ Icc (((G₁ U)⁻¹) ^ 2 * U.len y ^ 2) (((G₁ U)⁻¹)⁻¹ ^ 2 * U.len y ^ 2) := by
  have h := ratio hw (lcl_mem hw s)
  have hG := G₁_pos U
  have hl := U.len_pos y
  rw [qq, ← mul_pow, ← mul_pow, inv_inv]
  exact ⟨pow_le_pow_left₀ (by positivity) ((inv_mul_le_iff₀ hG).2 h.2) 2,
    pow_le_pow_left₀ (U.len_pos _).le h.1 2⟩

lemma qq_lip (s s' : ℝ) : |qq U y s - qq U y s'| ≤ 4 * Lgr U * U.len y ^ 2 / y * |s - s'| := by
  have hy := hw.y0
  have p := U.len_pos (lcl y s)
  have p' := U.len_pos (lcl y s')
  have h1 := abs_sub_le_log (show 0 < qq U y s by unfold qq; positivity) (show 0 < qq U y s' by unfold qq; positivity)
    (qq_mem hw s).2 (qq_mem hw s').2
  have h2 : |Real.log (qq U y s) - Real.log (qq U y s')| =
      2 * |Real.log (U.len (lcl y s)) - Real.log (U.len (lcl y s'))| := by
    rw [qq, qq, Real.log_pow, Real.log_pow, ← mul_sub, abs_mul]; norm_num
  have h3 := reg_abs hw (lcl_mem hw s).1 (lcl_mem hw s').1
  have h4 := log_sub_le_abs (by linarith : 0 < y / 2) (lcl_mem hw s).1 (lcl_mem hw s').1
  have h5 : |lcl y s - lcl y s'| ≤ |s - s'| := clamp_lip _ _ _ _
  rw [inv_inv, h2] at h1
  calc _ ≤ G₁ U ^ 2 * U.len y ^ 2 * (2 * (|U.C₀| * ((y / 2)⁻¹ * |s - s'|))) := by
        refine h1.trans ?_
        gcongr
        refine h3.trans ?_
        gcongr
        exact h4.trans (by gcongr)
    _ = _ := by rw [Lgr]; field_simp; ring

lemma qq_cont : Continuous (qq U y) := lip_cont (Lg := 4 * Lgr U * U.len y ^ 2 / y) (qq_lip hw)

lemma sg_deriv (s : ℝ) : HasDerivAt (sg U y) (-qq U y s) s :=
  (intervalIntegral.integral_hasDerivAt_right ((qq_cont hw).intervalIntegrable _ _)
    (qq_cont hw).stronglyMeasurable.stronglyMeasurableAtFilter (qq_cont hw).continuousAt).const_sub _

lemma sg_cont : Continuous (sg U y) := continuous_iff_continuousAt.2 fun s => (sg_deriv hw s).continuousAt

lemma sg_sub {s s' : ℝ} (h : s ≤ s') :
    ((G₁ U)⁻¹) ^ 2 * U.len y ^ 2 * (s' - s) ≤ sg U y s - sg U y s' ∧
    sg U y s - sg U y s' ≤ ((G₁ U)⁻¹)⁻¹ ^ 2 * U.len y ^ 2 * (s' - s) := by
  have hd : ∀ x, HasDerivAt (fun s => -sg U y s) (qq U y x) x := fun x => by
    simpa using (sg_deriv hw x).fun_neg
  have h1 := mul_sub_le_image_sub_of_le_deriv (f := fun s => -sg U y s) (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; exact (qq_mem hw x).1) h
  have h2 := image_sub_le_mul_sub_of_deriv_le (f := fun s => -sg U y s) (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; exact (qq_mem hw x).2) h
  constructor <;> linarith

omit hw in
/-- The blur after two times. -/
lemma tail_split {a b : ℝ} (h : a ≤ b) : U.tail (U.time a) = ENNReal.ofReal (U.clock a b) + U.tail (U.time b) := by
  have ht := U.time_strictMono.monotone h
  have hi := (U.intervalIntegrable_len (U.time a) (U.time b)).1
  rw [Reg.tail, Reg.tail, ← Ico_union_Ici_eq_Ici ht,
    lintegral_union measurableSet_Ici (Set.disjoint_left.2 fun x (hx : x ∈ Ico _ _) hx' => not_lt.2 (mem_Ici.1 hx') hx.2), Reg.clock,
    intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun η => (one_div_pos.2 (U.g_pos η)).le)]
  congr 1
  exact setLIntegral_congr Ico_ae_eq_Ioc

/-- The blur between two levels of the window. -/
lemma clock_eq {a b : ℝ} (ha : a ∈ Icc (y / 2) (2 * y)) (hb : b ∈ Icc (y / 2) (2 * y)) :
    U.clock a b = ∫ r in a..b, qq U y r := by
  have hm : ∀ s, s ∈ Icc (y / 2) (2 * y) → U.time s ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := fun s hs =>
    ⟨U.time_strictMono.monotone hs.1, U.time_strictMono.monotone hs.2⟩
  have hsub : uIcc (U.time a) (U.time b) ⊆ Icc (U.time (y / 2)) (U.time (2 * y)) :=
    ordConnected_Icc.uIcc_subset (hm a ha) (hm b hb)
  have h1 := intervalIntegral.integral_comp_mul_deriv'' (f := U.v) (f' := U.g) (g := qq U y)
    (a := U.time a) (b := U.time b) U.v_continuous.continuousOn
    (fun x _ => (U.deriv_v x).hasDerivWithinAt) ((g_contOn hw).mono hsub) (qq_cont hw).continuousOn
  rw [U.v_time, U.v_time] at h1
  rw [← h1, Reg.clock]
  refine intervalIntegral.integral_congr fun η hη => ?_
  have h2 := v_mem_iff.2 (hsub hη)
  change _ = qq U y (U.v η) * U.g η
  rw [qq, lcl_of_mem h2, g_eq]
  have := U.len_pos (U.v η)
  field_simp

omit hw in
lemma tail_fin (hT : U.tail U.η₁ < ∞) {t : ℝ} (h : U.η₁ ≤ t) : U.tail t < ∞ :=
  (lintegral_mono_set (Ici_subset_Ici.2 h)).trans_lt hT

omit hw in
lemma tail_toReal_le (hT : U.tail U.η₁ < ∞) {t : ℝ} (h : U.η₁ ≤ t) : (U.tail t).toReal ≤ (U.tail U.η₁).toReal :=
  ENNReal.toReal_mono hT.ne (lintegral_mono_set (Ici_subset_Ici.2 h))

/-- `sg` is the birth blur, in the window. -/
lemma sg_eq (hT : U.tail U.η₁ < ∞) {s : ℝ} (hs : s ∈ Icc (y / 2) (2 * y)) :
    sg U y s = (U.tail (U.time s)).toReal := by
  have hη : ∀ r, y / 2 ≤ r → U.tail (U.time r) ≠ ∞ := fun r hr =>
    (tail_fin hT (U.le_time_iff.2 (hw.2.trans hr))).ne
  have key : ∀ a b, y / 2 ≤ b → a ≤ b → (U.tail (U.time a)).toReal = U.clock a b + (U.tail (U.time b)).toReal :=
    fun a b hb h => by
      rw [tail_split h, ENNReal.toReal_add ENNReal.ofReal_ne_top (hη b hb), ENNReal.toReal_ofReal (U.clock_nonneg h)]
  rw [sg, ← clock_eq hw (y_mem hw) hs]
  rcases le_total y s with h | h
  · rw [key y s hs.1 h]; ring
  · rw [key s y (y_mem hw).1 h, Reg.clock, Reg.clock, intervalIntegral.integral_symm]; ring

/-- `ℓ(y)² = O(1 / y)`. -/
lemma len_sq_le (hT : U.tail U.η₁ < ∞) : U.len y ^ 2 ≤ G₁ U ^ 2 * (U.tail U.η₁).toReal / y := by
  have hy := hw.y0
  have hG := G₁_pos U
  have h1 := (sg_sub hw (show y ≤ 2 * y by linarith)).1
  rw [sg_eq hw hT (y_mem hw), sg_eq hw hT (right_mem_Icc.2 (by linarith))] at h1
  have h2 := tail_toReal_le hT (U.le_time_iff.2 (hw.2.trans (y_mem hw).1))
  have h3 : 0 ≤ (U.tail (U.time (2 * y))).toReal := ENNReal.toReal_nonneg
  rw [le_div_iff₀ hy]
  have h4 := mul_le_mul_of_nonneg_left (show ((G₁ U)⁻¹) ^ 2 * U.len y ^ 2 * (2 * y - y) ≤ (U.tail U.η₁).toReal by
    linarith) (sq_nonneg (G₁ U))
  have e : G₁ U ^ 2 * (((G₁ U)⁻¹) ^ 2 * U.len y ^ 2 * (2 * y - y)) = U.len y ^ 2 * y := by field_simp; ring
  linarith

omit hw in
/-- `ℓ(y)` is at least a power of `1 / y`. -/
lemma len_ge (U : Reg d) : ∃ p : ℕ, 1 ≤ p ∧ ∀ᶠ y : ℝ in atTop, (y ^ p)⁻¹ ≤ U.len y := by
  obtain ⟨v₁, hv₁⟩ : ∃ v, v = U.v U.η₁ := ⟨_, rfl⟩
  have h1 : 1 ≤ v₁ := hv₁ ▸ U.one_le_v
  refine ⟨⌈|U.C₀|⌉₊ + 1, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop v₁, eventually_ge_atTop (U.len v₁)⁻¹] with y h2 h3
  have hy : 0 < y := by linarith
  have p1 := U.len_pos v₁
  have h4 := U.len_regular (s := v₁) hv₁.symm.le h2
  have h5 := (abs_le.1 h4).1
  have h6 : 0 ≤ Real.log v₁ := Real.log_nonneg h1
  have h7 : 0 ≤ Real.log y - Real.log v₁ := sub_nonneg.2 (Real.log_le_log (by linarith) h2)
  have h8 : 0 ≤ Real.log y := by linarith
  have h9 : U.C₀ * (Real.log y - Real.log v₁) ≤ ⌈|U.C₀|⌉₊ * Real.log y :=
    mul_le_mul ((le_abs_self _).trans (Nat.le_ceil _)) (by linarith) h7 (Nat.cast_nonneg _)
  have h10 := Real.log_le_log (inv_pos.2 p1) h3
  rw [Real.log_inv] at h10
  rw [← Real.exp_log (U.len_pos y), ← Real.exp_log (pow_pos hy _), ← Real.exp_neg, Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  push_cast; linarith

/-! ### A smooth version of the birth blur -/

/-- The mean of the birth blur on an interval of levels. -/
noncomputable def st (U : Reg d) (y e s : ℝ) : ℝ := e⁻¹ * ((∫ r in (0 : ℝ)..s, sg U y r) - ∫ r in (0 : ℝ)..(s - e), sg U y r)

lemma st_deriv (e s : ℝ) : HasDerivAt (st U y e) (e⁻¹ * (sg U y s - sg U y (s - e))) s := by
  have h1 : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, sg U y r) (sg U y s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right ((sg_cont hw).intervalIntegrable _ _)
      (sg_cont hw).stronglyMeasurable.stronglyMeasurableAtFilter (sg_cont hw).continuousAt
  have h2 := (h1 (s - e)).comp s ((hasDerivAt_id s).sub_const e)
  rw [mul_one] at h2
  exact ((h1 s).sub h2).const_mul _

lemma st_deriv2 (e s : ℝ) : HasDerivAt (fun s => e⁻¹ * (sg U y s - sg U y (s - e)))
    (e⁻¹ * (qq U y (s - e) - qq U y s)) s := by
  have h2 := (sg_deriv hw (s - e)).comp s ((hasDerivAt_id s).sub_const e)
  rw [mul_one] at h2
  exact (((sg_deriv hw s).sub h2).const_mul _).congr_deriv (by ring)

lemma st_mem {e : ℝ} (he : 0 < e) (s : ℝ) : e⁻¹ * (sg U y s - sg U y (s - e)) ∈
    Icc (-(((G₁ U)⁻¹)⁻¹ ^ 2 * U.len y ^ 2)) (-(((G₁ U)⁻¹) ^ 2 * U.len y ^ 2)) := by
  have h := sg_sub hw (show s - e ≤ s by linarith)
  rw [show s - (s - e) = e by ring] at h
  constructor
  · rw [← div_eq_inv_mul, le_div_iff₀ he]; linarith
  · rw [← div_eq_inv_mul, div_le_iff₀ he]; linarith

lemma st_abs2 {e : ℝ} (he : 0 < e) (s : ℝ) : |e⁻¹ * (qq U y (s - e) - qq U y s)| ≤ 4 * Lgr U * U.len y ^ 2 / y := by
  have h := qq_lip hw (s - e) s
  rw [show s - e - s = -e by ring, abs_neg, abs_of_pos he] at h
  rw [abs_mul, abs_of_pos (inv_pos.2 he), inv_mul_le_iff₀ he]; linarith

lemma st_bd {e : ℝ} (he : 0 < e) (s : ℝ) :
    sg U y s ≤ st U y e s ∧ st U y e s ≤ sg U y s + ((G₁ U)⁻¹)⁻¹ ^ 2 * U.len y ^ 2 * e := by
  have hi : ∀ a b, IntervalIntegrable (sg U y) volume a b := fun a b => (sg_cont hw).intervalIntegrable _ _
  have h0 : st U y e s = e⁻¹ * ∫ r in (s - e)..s, sg U y r := by
    rw [st, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  have hc : ∀ c : ℝ, ∫ _ in (s - e)..s, c = e * c := fun c => by simp
  have hp : 0 ≤ ((G₁ U)⁻¹) ^ 2 * U.len y ^ 2 := by positivity
  have hp' : 0 ≤ ((G₁ U)⁻¹)⁻¹ ^ 2 * U.len y ^ 2 := by positivity
  have h1 := intervalIntegral.integral_mono_on (show s - e ≤ s by linarith) (intervalIntegrable_const (c := sg U y s))
    (hi _ _) (fun r hr => by
      have := (sg_sub hw hr.2).1; have := mul_nonneg hp (sub_nonneg.2 hr.2); linarith)
  have h2 := intervalIntegral.integral_mono_on (show s - e ≤ s by linarith) (hi _ _)
    (intervalIntegrable_const (c := sg U y s + ((G₁ U)⁻¹)⁻¹ ^ 2 * U.len y ^ 2 * e)) (fun r hr => by
      have h3 := (sg_sub hw hr.2).2
      have := mul_le_mul_of_nonneg_left (show s - r ≤ e by linarith [hr.1]) hp'; linarith)
  rw [hc] at h1 h2
  rw [h0]
  exact ⟨(le_inv_mul_iff₀ he).2 h1, (inv_mul_le_iff₀ he).2 h2⟩

end Stat

end UniverseBirth
