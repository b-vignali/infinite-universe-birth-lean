/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.ExplicitCeilingStep
public import UniverseBirth.Threshold.NoBirth.FiniteNet
public import UniverseBirth.Threshold.NoBirth.SecondOrderLevel

/-!
# The ceilings of a regular universe at the scale `y`, for all the supersolutions at once

`Fam U n y` is the set of the functions `e^{v - T} / (kp + wall)` in the coordinates of the scale `y`, for all the
kernel parts `kp`. Each of them is a ceiling (`slab_fam`) and the family has bounds of polynomial size (`pb_fam`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Sink

open Stat (G₁ G₁_pos one_le_G₁ Win Lgr gr gr_ge gr_le gr_pos gr_cont lev uni lev_eq of_lev shf scl hreg rho qq)

variable {d : ℕ} {U : Reg d} {y : ℝ}

lemma gr_lip' (hw : Win U y) (s s' : ℝ) : |gr U y s - gr U y s'| ≤ 2 * Lgr U / y * |s - s'| := by
  have hy := hw.y0
  have hl := U.len_pos y
  have hG := G₁_pos U
  obtain ⟨η, hη⟩ : ∃ η, η = Stat.tcl U y (U.time y + U.len y * s) := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η, η = Stat.tcl U y (U.time y + U.len y * s') := ⟨_, rfl⟩
  have m1 : η ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := hη ▸ Stat.tcl_mem hw _
  have m2 : η' ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := hη' ▸ Stat.tcl_mem hw _
  have h1 : |η - η'| ≤ U.len y * |s - s'| := by
    rw [hη, hη']; refine (Stat.clamp_lip _ _ _ _).trans (le_of_eq ?_)
    rw [show U.time y + U.len y * s - (U.time y + U.len y * s') = U.len y * (s - s') by ring, abs_mul,
      abs_of_pos hl]
  have h2 := Stat.abs_sub_le_log (gr_pos hw s) (gr_pos hw s') (gr_le hw s) (gr_le hw s')
  have h3 : |Real.log (gr U y s) - Real.log (gr U y s')| = |Real.log (U.len (U.v η)) - Real.log (U.len (U.v η'))| := by
    rw [Stat.gr_eq hw, Stat.gr_eq hw, ← hη, ← hη', Real.log_div hl.ne' (U.len_pos _).ne',
      Real.log_div hl.ne' (U.len_pos _).ne', sub_sub_sub_cancel_left, abs_sub_comm]
  have w1 := Stat.v_mem_iff.2 m1
  have w2 := Stat.v_mem_iff.2 m2
  have h4 := Stat.reg_abs hw w1.1 w2.1
  have h5 := Stat.log_sub_le_abs (by linarith : 0 < y / 2) w1.1 w2.1
  have h6 := Stat.v_lip hw m1 m2
  calc |gr U y s - gr U y s'| ≤ G₁ U * (|U.C₀| * ((y / 2)⁻¹ * (G₁ U / U.len y * (U.len y * |s - s'|)))) := by
        refine h2.trans ?_
        rw [h3]
        gcongr
        refine h4.trans ?_
        gcongr
        refine h5.trans ?_
        gcongr
        exact h6.trans (by gcongr)
    _ = _ := by rw [Lgr]; field_simp

/-- The expansion at the scale `ℓ(y)`, with a small Lipschitz constant. -/
noncomputable def loc' (hw : Win U y) (b a : ℝ) : Uni d :=
  uni d (gr U y) (G₁ U)⁻¹ (G₁ U) (2 * Lgr U / y) b a (inv_pos.2 (G₁_pos U)) (gr_ge hw) (gr_le hw) (gr_lip' hw)

variable (U) in
/-- The bound of the diffusion. -/
noncomputable def qU : ℝ := G₁ U ^ 2
variable (U) in
/-- The bound of the variation of the diffusion. -/
noncomputable def oU (y : ℝ) : ℝ := 2 * Lgr U * G₁ U ^ 2 / y
variable (U) in
/-- The diffusion at the scale `y`. -/
noncomputable def lU (y v : ℝ) : ℝ := qq U y (v - shf U y) / U.len y ^ 2

/-- The top level. -/
noncomputable def tp (y : ℝ) : ℝ := y + 1 / y + (y ^ 5)⁻¹

variable (U) in
/-- The set where the kernel part is a supersolution. -/
noncomputable def PU (n : ℕ) (y : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  PP d (tp y + shf U y - wd n y - 1) (tp y + shf U y + wd n y + 1) (rho U y + y + 1)

variable (U) in
/-- A supersolution at the scale `y`. -/
structure Su (n : ℕ) (y : ℝ) (kp : Jet d) (Mk : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  gk : kp.Fine Mk (PU U n y) (qU U) (lU U y) (oU U y) (δq (qU U))
  k_ge : ∀ p ∈ PU U n y, (y ^ n)⁻¹ ≤ kp.f p.1 p.2
  k_le : ∀ p ∈ PU U n y, kp.f p.1 p.2 ≤ y ^ n
  k_S : ∀ p ∈ PU U n y, (y ^ n)⁻¹ ≤ kp.S p.1 p.2

variable (U) in
/-- `y` is large. -/
structure Bg (n r : ℕ) (y : ℝ) : Prop where
  win : Win U y
  big : JBig d (G₁ U)⁻¹ (G₁ U) (2 * Lgr U / y) n y
  wd4 : wd n y + 3 ≤ y / 4
  ρr : rho U y ≤ y ^ r
  r1 : 1 ≤ r
  ω : oU U y ≤ rw' d (qU U)
  N1 : y / 2 ≤ tp y + shf U y
  N2 : tp y + shf U y ≤ y ^ 2

lemma one_le_qU (U : Reg d) : 1 ≤ qU U := one_le_pow₀ (one_le_G₁ U)

namespace Bg

variable {n r : ℕ} (h : Bg U n r y)
include h

lemma y0 : 0 < y := h.win.y0
lemma y2 : 2 ≤ y := h.win.1
lemma wd0 : 0 ≤ wd n y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [h.y2]))
lemma tp_bd : y ≤ tp y ∧ tp y ≤ y + 2 := by
  have hy := h.y0
  have h1 : 1 / y ≤ 1 := (div_le_one hy).2 (by linarith [h.y2])
  have h2 : (y ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [h.y2]))
  have h3 : 0 < 1 / y := by positivity
  have h4 : 0 < (y ^ 5)⁻¹ := by positivity
  rw [tp]; constructor <;> linarith

variable (U y n) in
omit h in
/-- The first time, in the coordinates of the scale. -/
noncomputable def t0 : ℝ := (Stat.bot U n y (tp y) - U.time y) / U.len y

lemma bot_mem : Stat.bot U n y (tp y) ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := by
  have h1 := h.tp_bd; have h2 := h.wd4; have h3 := h.wd0; have h4 := h.y0
  rw [wd] at h2 h3
  exact ⟨U.time_strictMono.monotone (by linarith), U.time_strictMono.monotone (by linarith)⟩

lemma lev_t0 : lev (gr U y) (y + shf U y) (t0 U y n) = tp y + shf U y - wd n y := by
  rw [t0, lev_eq h.win _ h.bot_mem, Stat.bot, U.v_time, wd]; ring

lemma t0_le : |t0 U y n| ≤ y := by
  have hw := h.win
  have hG := G₁_pos U
  have hb0 : lev (gr U y) (y + shf U y) 0 = y + shf U y := by simp [lev]
  have h1 : (G₁ U)⁻¹ * |t0 U y n| ≤ |lev (gr U y) (y + shf U y) (t0 U y n) - (y + shf U y)| := by
    rcases le_total 0 (t0 U y n) with h | h
    · have h2 := Stat.lev_sub_ge (y + shf U y) (gr_cont hw) (gr_ge hw) h
      rw [hb0] at h2
      rw [abs_of_nonneg h]; rw [sub_zero] at h2; exact h2.trans (le_abs_self _)
    · have h2 := Stat.lev_sub_ge (y + shf U y) (gr_cont hw) (gr_ge hw) h
      rw [hb0] at h2
      rw [abs_of_nonpos h, abs_sub_comm]; rw [zero_sub] at h2; exact h2.trans (le_abs_self _)
  have hd := h.big.timJ
  rw [div_le_iff₀ (inv_pos.2 hG)] at hd
  have h3 := h.tp_bd; have h4 := h.wd0
  have h5 : 2 ≤ wd n y + 1 := by
    have h6 : 6 * Real.log y ≤ wd n y := by
      rw [wd]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
        (Real.log_nonneg (by linarith [h.y2]))
    have h7 := Real.log_le_log two_pos h.y2
    linarith [Real.log_two_gt_d9]
  have h2 : |lev (gr U y) (y + shf U y) (t0 U y n) - (y + shf U y)| ≤ 2 * wd n y + 1 := by
    rw [h.lev_t0, abs_le]; constructor <;> linarith
  exact le_of_mul_le_mul_left ((h1.trans h2).trans (by linarith)) (inv_pos.2 hG)

/-- The data of a ceiling at the scale `y`. -/
lemma jl {kp : Jet d} {Mk : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hk : Su U n y kp Mk) :
    JL (loc' h.win (y + shf U y) (t0 U y n)) y (tp y + shf U y) (t0 U y n) (rho U y) (qU U) (oU U y) (lU U y) kp Mk n r := by
  have hw := h.win
  have hl := U.len_pos y
  have hG := G₁_pos U
  have hG1 := one_le_G₁ U
  have hq := one_le_qU U
  have hy := h.y0
  have hl2 : 0 < U.len y ^ 2 := by positivity
  exact
  { big := h.big
    hη := le_rfl
    ht := h.lev_t0
    t₀J := h.t0_le
    ρ0 := by
      have : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ (by linarith [h.y2]) (by norm_num)
      exact div_nonneg (by linarith) hl.le
    ρr := h.ρr
    r1 := h.r1
    hq := hq
    l0 := fun v => div_nonneg (sq_nonneg _) hl2.le
    lq := fun v => by
      rw [lU, div_le_iff₀ hl2]
      have := (Stat.qq_mem hw (v - shf U y)).2
      rwa [inv_inv] at this
    hω := h.ω
    hlip := by
      change 2 * Lgr U / y * (((G₁ U)⁻¹)⁻¹) ^ 2 ≤ oU U y
      rw [inv_inv, oU]; exact le_of_eq (by ring)
    rg := by
      change rx d (qU U) ≤ (G₁ U)⁻¹
      have h1 := rx_pos d hq
      have h2 := rx_eq d hq
      have h3 := rw'_le' d hq
      have h4 : G₁ U ≤ qU U := le_self_pow₀ hG1 two_ne_zero
      rw [← one_div, le_div_iff₀ hG]
      have h5 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have h6 : rx d (qU U) * G₁ U ≤ rx d (qU U) * qU U := mul_le_mul_of_nonneg_left h4 h1.le
      have h7 : 0 ≤ qU U * rx d (qU U) := mul_nonneg (by linarith) h1.le
      have h8 : 0 ≤ d * (qU U * rx d (qU U)) := mul_nonneg h5 h7
      linarith
    hl := fun t h1 h2 => by
      have h1' : tp y + shf U y - wd n y - 1 < lev (gr U y) (y + shf U y) t := h1
      have h2' : lev (gr U y) (y + shf U y) t < tp y + shf U y + wd n y + 1 := h2
      have k1 := h.tp_bd; have k2 := h.wd4
      have hm := of_lev hw (b := y + shf U y) (s := t) ⟨by linarith, by linarith⟩
      have hv := lev_eq hw (y + shf U y) hm
      have hv' := Stat.v_mem_iff.2 hm
      rw [show (U.time y + U.len y * t - U.time y) / U.len y = t by field_simp; ring] at hv
      change ((gr U y t)⁻¹) ^ 2 = lU U y (lev (gr U y) (y + shf U y) t)
      rw [Stat.gr_eq hw, Stat.tcl_of_mem hm, lU, hv,
        show y + shf U y + (U.v (U.time y + U.len y * t) - y) - shf U y = U.v (U.time y + U.len y * t) by ring, qq,
        Stat.lcl_of_mem hv', inv_div, div_pow]
    gk := hk.gk
    k_ge := hk.k_ge
    k_le := hk.k_le
    k_S := hk.k_S }

end Bg

variable (U) in
/-- The levels in the coordinates of the scale `y`. -/
noncomputable def lv (y : ℝ) (w : Mink d) : ℝ := lev (gr U y) (y + shf U y) w.t

variable (U) in
/-- The ceiling given by the kernel part `kp`, in the coordinates of the scale. -/
noncomputable def WL (n : ℕ) (y : ℝ) (kp : Jet d) (w : Mink d) : ℝ :=
  Real.exp (lv U y w - (tp y + shf U y)) / (kp + wal d (qU U) y (tp y + shf U y) (rho U y) n).f (lv U y w) w.x

variable (U) in
/-- The family of all the ceilings at the scale `y`. -/
noncomputable def Fam (n : ℕ) (y : ℝ) : Set (Mink d → ℝ) := {h | ∃ kp Mk, Su U n y kp Mk ∧ h = WL U n y kp}

variable (U) in
/-- The box, in the coordinates of the scale. -/
noncomputable def BX (n : ℕ) (y : ℝ) : Set (Mink d) :=
  {w | Bg.t0 U y n ≤ w.t ∧ lv U y w ≤ tp y + shf U y + wd n y + 1 / 2 ∧
    ‖w.x‖ ≤ rho U y + (2 * wd n y + 1) / (G₁ U)⁻¹}

variable (U) in
/-- The change of coordinates. -/
noncomputable abbrev sc (y : ℝ) : Mink d ≃o Mink d := scl d (U.time y) (U.len_pos y)

variable (U) in
/-- The points under the ceiling `h`. -/
noncomputable def RG (n : ℕ) (y : ℝ) (h : Mink d → ℝ) : Set (Mink d) :=
  {z | z ∈ hreg U n y (tp y) (rho U y) ∧ U.v z.t ≤ tp y + wd n y ∧ h (sc U y z) ≤ 1}

variable {n r : ℕ}

lemma lv_eq (hw : Win U y) {z : Mink d} (hz : z.t ∈ Icc (U.time (y / 2)) (U.time (2 * y))) :
    lv U y (sc U y z) = U.v z.t + shf U y := by
  change lev (gr U y) _ _ = _
  rw [Stat.scl_t, lev_eq hw _ hz]; ring

lemma pb_fam (h : Bg U n r y) {f : Mink d → ℝ} (hf : f ∈ Fam U n y) : Pb (BX U n y) y (4 * kk d n r + 5) f := by
  obtain ⟨kp, Mk, hk, rfl⟩ := hf
  exact (h.jl hk).pb

lemma bx_norm (h : Bg U n r y) (hne : (Fam U n y).Nonempty) {w : Mink d} (hw : w ∈ BX U n y) :
    ‖w‖ ≤ y ^ (4 * kk d n r + 5) := by
  obtain ⟨f, kp, Mk, hk, -⟩ := hne
  refine ((h.jl hk).bdd_bx hw).trans (pow_le_pow_right₀ (by linarith [h.y2]) ?_)
  unfold kk
  have : r + 2 ≤ (r + 2) * (d + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma hreg_time (h : Bg U n r y) {z : Mink d} (h1 : Stat.bot U n y (tp y) ≤ z.t) (h2 : U.v z.t ≤ tp y + wd n y + 1) :
    z.t ∈ Icc (U.time (y / 2)) (U.time (2 * y)) := by
  have := h.tp_bd; have := h.wd4; have := h.y0
  exact ⟨h.bot_mem.1.trans h1, U.le_time_iff.2 (by linarith)⟩

lemma hreg_box (h : Bg U n r y) (hne : (Fam U n y).Nonempty) {z : Mink d} (h1 : z ∈ hreg U n y (tp y) (rho U y))
    (h2 : U.v z.t ≤ tp y + wd n y) : sc U y z ∈ BX U n y := by
  obtain ⟨f, kp, Mk, hk, -⟩ := hne
  have hl := U.len_pos y
  have ht := hreg_time h h1.1.le (by linarith)
  have hlv := lv_eq h.win ht
  have e : (sc U y z).t = (z.t - U.time y) / U.len y := rfl
  have k1 : Bg.t0 U y n < (sc U y z).t := by
    rw [e, Bg.t0]; exact div_lt_div_of_pos_right (by linarith [h1.1]) hl
  have k2 : sc U y z ∈ Stat.reg d (Bg.t0 U y n) (rho U y) := by
    refine ⟨k1, ?_⟩
    change ‖(U.len y)⁻¹ • z.x‖ < _
    have e2 : (sc U y z).t - Bg.t0 U y n = (z.t - Stat.bot U n y (tp y)) / U.len y := by rw [e, Bg.t0]; ring
    rw [e2, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le, inv_mul_lt_iff₀ hl, mul_add, mul_div_cancel₀ _ hl.ne']
    exact h1.2
  exact (h.jl hk).reg_sub k2 (by
    change lv U y (sc U y z) ≤ _
    rw [hlv]; linarith)

/-- **All the functions of the family are ceilings.** -/
theorem slab_fam (h : Bg U n r y) {f : Mink d → ℝ} (hf : f ∈ Fam U n y) :
    Stat.Slab U.μ (12 * kk d n r + 40) y (RG U n y f) (fun z => f (sc U y z)) := by
  obtain ⟨kp, Mk, hk, rfl⟩ := hf
  have hw := h.win
  have hl := U.len_pos y
  have hy := h.y0
  have J := h.jl hk
  obtain ⟨S, h1, h2, h3⟩ := J.exists_ceil (U.μ.map (sc U y)) Stat.map_ac fun A hA hm => by
    rw [Measure.map_apply (Stat.scl_meas _ _) hm]
    refine Stat.loc_meas hw (Bg.t0 U y n) hm ?_
    intro z hz
    have h4 := hA hz
    have k1 := h.tp_bd; have k2 := h.wd4
    refine of_lev hw (b := y + shf U y) ⟨?_, ?_⟩
    · have h5 : lev (gr U y) (y + shf U y) (Bg.t0 U y n) ≤ lev (gr U y) (y + shf U y) z.t :=
        (loc' hw (y + shf U y) (Bg.t0 U y n)).v_strictMono.monotone h4.1
      rw [h.lev_t0] at h5; linarith
    · have h5 : lev (gr U y) (y + shf U y) z.t ≤ tp y + shf U y + wd n y + 1 / 2 := h4.2
      linarith
  have hreg_iff : ∀ z : Mink d, sc U y z ∈ Stat.reg d (Bg.t0 U y n) (rho U y) ↔ z ∈ hreg U n y (tp y) (rho U y) := fun z => by
    change Bg.t0 U y n < (z.t - U.time y) / U.len y ∧
      ‖(U.len y)⁻¹ • z.x‖ < rho U y + ((z.t - U.time y) / U.len y - Bg.t0 U y n) ↔ _ ∧ _
    have e : (z.t - U.time y) / U.len y - Bg.t0 U y n = (z.t - Stat.bot U n y (tp y)) / U.len y := by rw [Bg.t0]; ring
    rw [← sub_pos, e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le, inv_mul_lt_iff₀ hl, mul_add,
      mul_div_cancel₀ _ hl.ne', div_pos_iff_of_pos_right hl, sub_pos]
  have hset : RG U n y (WL U n y kp) = sc U y ⁻¹' S.D := by
    ext z
    rw [mem_preimage, h2]
    change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
    rw [hreg_iff]
    refine and_congr_right fun hz => ?_
    refine and_congr ?_ Iff.rfl
    change _ ↔ lv U y (sc U y z) ≤ _
    by_cases hz2 : z.t ≤ U.time (2 * y)
    · rw [lv_eq hw ⟨h.bot_mem.1.trans hz.1.le, hz2⟩]
      constructor <;> intro <;> linarith
    · push Not at hz2
      have h5 := U.v_strictMono hz2
      rw [U.v_time] at h5
      have h6 : lev (gr U y) (y + shf U y) ((U.time (2 * y) - U.time y) / U.len y) < lv U y (sc U y z) :=
        (loc' hw (y + shf U y) (Bg.t0 U y n)).v_strictMono (by
          change _ < (z.t - U.time y) / U.len y; gcongr)
      rw [lev_eq hw _ (right_mem_Icc.2 hw.time_mono), U.v_time] at h6
      have k1 := h.tp_bd; have k2 := h.wd4
      exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
  refine ⟨sc U y, _, S, Stat.scl_meas _ _, h1, Real.exp_le_exp.2 h.N1, Real.exp_le_exp.2 h.N2, hset, fun z hz => ?_⟩
  have hz' : sc U y z ∈ S.D := by rw [hset] at hz; exact hz
  rw [h3 _ hz']
  exact le_rfl

end Sink

end UniverseBirth
