/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.AllLevels
public import UniverseBirth.Threshold.Birth.CeilingAtScale
public import UniverseBirth.Threshold.Birth.RegularScale

/-!
# The ceiling of a regular expansion, in the original coordinates

`exists_slab` is general in the kernel part `kp`. The explicit kernel `ker` comes next.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Stat

variable {d : ℕ}

/-- The constants for the regular expansion `U`. -/
abbrev RCst (U : Reg d) := Cst d (G₁ U)⁻¹ (G₁ U) (Lgr U)

/-- The shift of the levels. -/
noncomputable def shf (U : Reg d) (y : ℝ) : ℝ := d * Real.log (U.len y)

/-- The time where the region starts, for the top level `T`. -/
noncomputable def bot (U : Reg d) (M : ℕ) (y T : ℝ) : ℝ := U.time (T - (M + 6 : ℕ) * Real.log y)

/-- The supersolution, in the original coordinates. -/
noncomputable def sup (U : Reg d) (P : RCst U) (y T ρ : ℝ) (kp : Jet d) (M : ℕ) (z : Mink d) : ℝ :=
  (P.jet y (T + shf U y) ρ kp M).f (U.v z.t + shf U y) ((U.len y)⁻¹ • z.x)

/-- The region of a ceiling, in the original coordinates. -/
def hreg (U : Reg d) (M : ℕ) (y T ρ : ℝ) : Set (Mink d) :=
  {z | bot U M y T < z.t ∧ ‖z.x‖ < U.len y * ρ + (z.t - bot U M y T)}

lemma upper_hreg (U : Reg d) (M : ℕ) (y T ρ : ℝ) : IsUpperSet (hreg U M y T ρ) := upper_reg _ _

/-- The points of the region under the ceiling. -/
def rreg (U : Reg d) (P : RCst U) (y T ρ : ℝ) (kp : Jet d) (M : ℕ) : Set (Mink d) :=
  {z | z ∈ hreg U M y T ρ ∧ U.v z.t ≤ T + P.c₂ ∧ Real.exp (U.v z.t - T) / sup U P y T ρ kp M z ≤ 1}

/-- **The ceiling of a regular expansion at the level `T`, at the scale `ℓ(y)`, for each kernel part.** -/
theorem exists_slab {U : Reg d} {y : ℝ} (hw : Win U y) {P : RCst U} {M r ck : ℕ} (hP : Large P M y)
    {T ρ : ℝ} (hT : y ≤ T) (hT' : T ≤ y + 1) (hwin : P.c₂ + 2 ≤ y / 2) (hwin' : (M + 6 : ℕ) * Real.log y ≤ y / 2)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ y ^ r) (r1 : 1 ≤ r) {kp : Jet d}
    (gk : kp.Good (T + shf U y + P.c₂ + 1) (((G₁ U)⁻¹) ^ 2) ((((G₁ U)⁻¹)⁻¹) ^ 2) P.K P.δ)
    (kf : ∀ v x, T - (M + 6 : ℕ) * Real.log y ≤ v → kp.f (v + shf U y) x ≤ y ^ ck)
    (hN : Real.exp (y / 2) ≤ Real.exp (T + shf U y)) (hN' : Real.exp (T + shf U y) ≤ Real.exp (y ^ 2)) :
    Slab U.μ (12 * (ck + 2 * M + 21 + (r + 2) * (d + 1) + 1) + 40) y (rreg U P y T ρ kp M)
      (fun z => Real.exp (U.v z.t - T) / sup U P y T ρ kp M z) := by
  have hy := hw.y0
  have hl := U.len_pos y
  have hL : 0 ≤ (M + 6 : ℕ) * Real.log y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [hw.1]))
  have hc := P.hc
  have hG := G₁_pos U
  obtain ⟨b, hb⟩ : ∃ b, b = y + d * Real.log (U.len y) := ⟨_, rfl⟩
  have hbs : b = y + shf U y := hb
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = (bot U M y T - U.time y) / U.len y := ⟨_, rfl⟩
  have hbm : bot U M y T ∈ Icc (U.time (y / 2)) (U.time (2 * y)) :=
    ⟨U.time_strictMono.monotone (by linarith), U.time_strictMono.monotone (by linarith)⟩
  have hv₀ : lev (gr U y) b t₀ = T + shf U y - (M + 6 : ℕ) * Real.log y := by
    rw [ht₀, lev_eq hw b hbm, bot, U.v_time, hbs]; ring
  have hb0 : lev (gr U y) b 0 = b := by simp [lev]
  have hdur : ((M + 6 : ℕ) * Real.log y + P.c₂ + 1) / (G₁ U)⁻¹ ≤ y := hP.timJ
  rw [div_le_iff₀ (inv_pos.2 hG)] at hdur
  have ht₀J : |t₀| ≤ y := by
    have h1 : (G₁ U)⁻¹ * |t₀| ≤ |lev (gr U y) b t₀ - b| := by
      rcases le_total 0 t₀ with h | h
      · have h2 := lev_sub_ge b (gr_cont hw) (gr_ge hw) h
        rw [hb0] at h2
        rw [abs_of_nonneg h]; rw [sub_zero] at h2; exact h2.trans (le_abs_self _)
      · have h2 := lev_sub_ge b (gr_cont hw) (gr_ge hw) h
        rw [hb0] at h2
        rw [abs_of_nonpos h, abs_sub_comm]; rw [zero_sub] at h2; exact h2.trans (le_abs_self _)
    have h2 : |lev (gr U y) b t₀ - b| ≤ (M + 6 : ℕ) * Real.log y + P.c₂ + 1 := by
      rw [hv₀, hbs, abs_le]; constructor <;> linarith
    have h3 : (G₁ U)⁻¹ * |t₀| ≤ (G₁ U)⁻¹ * y := by linarith
    exact le_of_mul_le_mul_left h3 (inv_pos.2 hG)
  have S₀ : SLvl P (loc hw b t₀) y (T + shf U y) t₀ ρ kp M r ck :=
    { big := hP, e₀ := rfl, e₁ := rfl, eL := rfl, hη := le_rfl, ht := hv₀, t₀J := ht₀J, ρ0 := hρ, ρr := hρr,
      r1 := r1, gk := gk
      kf := fun v x h1 _ => by
        have := kf (v - shf U y) x (by linarith)
        rwa [sub_add_cancel] at this }
  obtain ⟨S, h1, h2, h3⟩ := S₀.exists_ceil (U.μ.map (scl d (U.time y) hl)) map_ac fun A hA hm => by
    rw [Measure.map_apply (scl_meas _ _) hm, loc_meas hw t₀ hm, ← hb]
    intro z hz
    have h4 := hA hz
    refine of_lev hw (b := b) ⟨?_, ?_⟩
    · have h5 : lev (gr U y) b t₀ ≤ lev (gr U y) b z.t := (loc hw b t₀).v_strictMono.monotone h4.1
      rw [hv₀] at h5; linarith
    · have h5 : lev (gr U y) b z.t ≤ T + shf U y + P.c₂ + 1 / 2 := h4.2
      linarith
  -- a time in the window
  have hlv : ∀ z : Mink d, z.t ∈ Icc (U.time (y / 2)) (U.time (2 * y)) →
      (loc hw b t₀).v ((scl d (U.time y) hl z).t) = U.v z.t + shf U y := fun z hz => by
    change lev (gr U y) b _ = _
    rw [scl_t, lev_eq hw b hz, hbs]; ring
  have hreg_iff : ∀ z : Mink d, scl d (U.time y) hl z ∈ reg d t₀ ρ ↔ z ∈ hreg U M y T ρ := fun z => by
    change t₀ < (z.t - U.time y) / U.len y ∧ ‖(U.len y)⁻¹ • z.x‖ < ρ + ((z.t - U.time y) / U.len y - t₀) ↔ _ ∧ _
    have e : (z.t - U.time y) / U.len y - t₀ = (z.t - bot U M y T) / U.len y := by rw [ht₀]; ring
    rw [← sub_pos, e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le, inv_mul_lt_iff₀ hl, mul_add,
      mul_div_cancel₀ _ hl.ne', div_pos_iff_of_pos_right hl, sub_pos]
  have hset : rreg U P y T ρ kp M = scl d (U.time y) hl ⁻¹' S.D := by
    ext z
    rw [mem_preimage, h2]
    change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
    rw [hreg_iff]
    refine and_congr_right fun hz => ?_
    have hz1 : U.time (y / 2) ≤ z.t := hbm.1.trans hz.1.le
    by_cases hz2 : z.t ≤ U.time (2 * y)
    · rw [hlv z ⟨hz1, hz2⟩, scl_x]
      refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ?_
      rw [show U.v z.t + shf U y - (T + shf U y) = U.v z.t - T by ring]; exact Iff.rfl
    · push Not at hz2
      have h5 := U.v_strictMono hz2
      rw [U.v_time] at h5
      have h6 : lev (gr U y) b ((U.time (2 * y) - U.time y) / U.len y) <
          (loc hw b t₀).v ((scl d (U.time y) hl z).t) :=
        (loc hw b t₀).v_strictMono (by rw [scl_t]; gcongr)
      rw [lev_eq hw b (right_mem_Icc.2 hw.time_mono), U.v_time] at h6
      exact ⟨fun h => absurd h.1 (by linarith), fun h => absurd h.1 (by linarith)⟩
  refine ⟨scl d (U.time y) hl, _, S, scl_meas _ _, h1, hN, hN', hset, fun z hz => ?_⟩
  have hz' : scl d (U.time y) hl z ∈ S.D := by rw [hset] at hz; exact hz
  have hz1 : U.time (y / 2) ≤ z.t := hbm.1.trans hz.1.1.le
  have hz2 : z.t ≤ U.time (2 * y) := U.le_time_iff.2 (by linarith [hz.2.1])
  rw [h3 _ hz', hlv z ⟨hz1, hz2⟩, scl_x, show U.v z.t + shf U y - (T + shf U y) = U.v z.t - T by ring]
  exact le_rfl

/-! ### The explicit kernel -/

/-- The explicit kernel, at the scale `ℓ(y)`. -/
noncomputable def ker (U : Reg d) (c y e : ℝ) : Jet d :=
  rad (fun v => c * st U y e (v - shf U y)) (fun v => c * (e⁻¹ * (sg U y (v - shf U y) - sg U y (v - shf U y - e))))
    (fun v => c * (e⁻¹ * (qq U y (v - shf U y - e) - qq U y (v - shf U y))))
    (fun u => -((d + 1) * Real.log (1 + U.len y ^ 2 * u))) (fun u => -((d + 1) * U.len y ^ 2) / (1 + U.len y ^ 2 * u))
    (fun u => (d + 1) * U.len y ^ 4 / (1 + U.len y ^ 2 * u) ^ 2) (c * ((G₁ U)⁻¹) ^ 2 * U.len y ^ 2 / 2)

lemma ker_f (U : Reg d) (c y e v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (ker U c y e).f (v + shf U y) ((U.len y)⁻¹ • x) =
      Real.exp (c * st U y e v - (d + 1) * Real.log (1 + ‖x‖ ^ 2)) := by
  have hl := U.len_pos y
  change Real.exp (c * st U y e (v + shf U y - shf U y) + -((d + 1) * Real.log (1 + U.len y ^ 2 * ‖(U.len y)⁻¹ • x‖ ^ 2))) = _
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le, mul_pow, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hl.ne', one_pow, one_mul, ← sub_eq_add_neg]

/-- **The explicit kernel is a supersolution.** The constant `c` is large and `c ℓ(y)²` is small. -/
lemma good_ker {U : Reg d} {y e c K δ v₁ : ℝ} (hw : Win U y) (he : 0 < e) (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hδ : 0 ≤ δ)
    (hK : 2 * G₁ U ^ 4 ≤ K)
    (c1 : 2 * G₁ U ^ 4 * (d * ((d + 1) ^ 2 + 3 * (d + 1))) ≤ c)
    (c2 : 2 * G₁ U ^ 2 * (d + 1) ^ 2 ≤ δ * c)
    (c3 : 2 * G₁ U ^ 2 * ((d + 1) ^ 2 + 3 * (d + 1)) ≤ K * c)
    (c4 : c * G₁ U ^ 2 * U.len y ^ 2 ≤ 1) (c5 : c * U.len y ^ 2 ≤ δ)
    (c6 : 2 * G₁ U ^ 2 * (c * G₁ U ^ 4 * U.len y ^ 2 + 4 * Lgr U / y) ≤ δ) :
    (ker U c y e).Good v₁ (((G₁ U)⁻¹) ^ 2) ((((G₁ U)⁻¹)⁻¹) ^ 2) K δ := by
  have hl := U.len_pos y
  have hG := G₁_pos U
  have hG1 := one_le_G₁ U
  have hy := hw.y0
  have ha : (0 : ℝ) ≤ d + 1 := by positivity
  have hs1 : ((G₁ U)⁻¹)⁻¹ = G₁ U := inv_inv _
  have hL2 : 0 < U.len y ^ 2 := by positivity
  have key : ∀ {A B : ℝ}, 2 * G₁ U ^ 2 * A ≤ B * c → A * U.len y ^ 2 ≤ B * (c * ((G₁ U)⁻¹) ^ 2 * U.len y ^ 2 / 2) :=
    fun {A B} h => by
      have e : B * (c * ((G₁ U)⁻¹) ^ 2 * U.len y ^ 2 / 2) = B * c / (2 * G₁ U ^ 2) * U.len y ^ 2 := by field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 (by linarith)) hL2.le
  have hA : ∀ v, |c * (e⁻¹ * (sg U y (v - shf U y) - sg U y (v - shf U y - e)))| ≤ c * G₁ U ^ 2 * U.len y ^ 2 ∧
      c * (e⁻¹ * (sg U y (v - shf U y) - sg U y (v - shf U y - e))) ≤ -(c * ((G₁ U)⁻¹) ^ 2 * U.len y ^ 2) := fun v => by
    have h := st_mem hw he (v - shf U y)
    rw [hs1] at h
    have h1 := mul_le_mul_of_nonneg_left h.1 hc
    have h2 := mul_le_mul_of_nonneg_left h.2 hc
    have h3 : 0 ≤ c * (((G₁ U)⁻¹) ^ 2 * U.len y ^ 2) := by positivity
    refine ⟨?_, by linarith⟩
    rw [abs_of_nonpos (by linarith)]; linarith
  have hd : ∀ v, HasDerivAt (fun v => v - shf U y) 1 v := fun v => (hasDerivAt_id v).sub_const _
  refine good_rad (p := (d + 1) ^ 2 * U.len y ^ 2) (q := ((d + 1) ^ 2 + 3 * (d + 1)) * U.len y ^ 2)
    (fun v => ?_) (fun v => ?_) (fun u hu => (prof_poly ha u hu).1) (fun u hu => (prof_poly ha u hu).2.1)
    (fun u hu => (prof_poly ha u hu).2.2.1) (fun u hu => (prof_poly ha u hu).2.2.2) (sq_nonneg _) (by positivity)
    (fun v => ?_) (fun v => ?_) ?_ (fun v => ?_) ?_ (fun v => ?_) ?_
  · have := ((st_deriv hw e (v - shf U y)).comp v (hd v)).const_mul c
    rwa [mul_one] at this
  · have := ((st_deriv2 hw e (v - shf U y)).comp v (hd v)).const_mul c
    rwa [mul_one] at this
  · have h1 := (hA v).2
    have h2 := key (A := G₁ U ^ 2 * (d * ((d + 1) ^ 2 + 3 * (d + 1)))) (B := 1) (by linarith)
    rw [hs1]; linarith
  · refine (hA v).1.trans ?_
    refine (key (A := c * G₁ U ^ 2) (B := K) ?_)
    have := mul_le_mul_of_nonneg_right hK hc
    linarith
  · exact key (by linarith)
  · have h1 := (hA v).1
    have h2 := mul_le_mul_of_nonneg_left (st_abs2 hw he (v - shf U y)) hc
    have h3 : (c * (e⁻¹ * (sg U y (v - shf U y) - sg U y (v - shf U y - e)))) ^ 2 ≤ (c * G₁ U ^ 2 * U.len y ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [abs_mul, abs_of_nonneg hc]
    have h4 := key (A := c ^ 2 * G₁ U ^ 4 * U.len y ^ 2 + c * (4 * Lgr U / y)) (B := δ) (by
      have := mul_le_mul_of_nonneg_right c6 hc; linarith)
    refine le_trans (add_le_add h3 h2) (le_trans (le_of_eq ?_) h4)
    ring
  · exact key (by linarith)
  · exact (hA v).1.trans c4
  · have h1 : ((G₁ U)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (inv_pos.2 hG).le (inv_le_one_of_one_le₀ hG1)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hL2.le)
    have h3 := mul_nonneg hc hL2.le
    linarith

end Stat

end UniverseBirth
