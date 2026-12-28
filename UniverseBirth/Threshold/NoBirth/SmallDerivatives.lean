/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.RadialSupersolution
public import UniverseBirth.Threshold.Birth.ScaleChange
public import UniverseBirth.Threshold.NoBirth.SecondOrderCeiling

/-!
# Functions whose relative derivatives are small

If the derivatives of the first order are at most `a` times the function and those of the second order
in time at most `a²` times, the conditions `Jet.Fine` reduce to the gain. This is the case of the wall and
of each term of the sinking barrier.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Sink

variable {d : ℕ}

/-- All the relative derivatives are small. -/
structure Prop' (F : Jet d) (a : ℝ → ℝ) (P : Set (ℝ × EuclideanSpace ℝ (Fin d))) (q : ℝ) (l : ℝ → ℝ) (ω δ : ℝ) : Prop where
  df : ∀ v x, (v, x) ∈ P → HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.f z.1 z.2)
    (dv (F.fv v x) (F.G v x)) (v, x)
  dfv : ∀ v x, (v, x) ∈ P → HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.fv z.1 z.2)
    (dv (F.fvv v x) (F.Gv v x)) (v, x)
  dG : ∀ v x, (v, x) ∈ P → HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F.G z.1 z.2)
    (dV (F.Gv v x) (F.L v x)) (v, x)
  f_nonneg : ∀ v x, (v, x) ∈ P → 0 ≤ F.f v x
  eS : ∀ v x, (v, x) ∈ P → F.S v x = a v ^ 2 * F.f v x
  a_nonneg : ∀ v x, (v, x) ∈ P → 0 ≤ a v
  a_ω : ∀ v x, (v, x) ∈ P → ω ≤ a v
  a_δ : ∀ v x, (v, x) ∈ P → a v ^ 2 ≤ δ
  gain : ∀ v x, (v, x) ∈ P → 
    F.fv v x + l v * tr (F.L v x) ≤ -(100 * q ^ 2 * (1 + d) * (a v ^ 2 * F.f v x))
  hfv : ∀ v x, (v, x) ∈ P → |F.fv v x| ≤ a v * F.f v x
  hG : ∀ v x, (v, x) ∈ P → ‖F.G v x‖ ^ 2 ≤ a v * F.f v x ^ 2
  hfvv : ∀ v x, (v, x) ∈ P → |F.fvv v x| ≤ a v ^ 2 * F.f v x
  hL : ∀ v x, (v, x) ∈ P → ‖F.L v x‖ ≤ a v * F.f v x
  hGv : ∀ v x, (v, x) ∈ P → ‖F.Gv v x‖ ^ 2 ≤ a v ^ 3 * F.f v x ^ 2

lemma Prop'.fine {F : Jet d} {a : ℝ → ℝ} {P : Set (ℝ × EuclideanSpace ℝ (Fin d))} {q : ℝ} {l : ℝ → ℝ} {ω δ : ℝ}
    (h : Prop' F a P q l ω δ) : F.Fine (fun v x => a v * F.f v x) P q l ω δ := by
  refine ⟨h.df, h.dfv, h.dG, h.f_nonneg, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_,
    h.hfv, fun v x hv => ?_, fun v x hv => ?_, h.hL, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_,
    fun v x hv => ?_⟩
  · rw [h.eS v x hv]; exact mul_nonneg (sq_nonneg _) (h.f_nonneg v x hv)
  · exact mul_nonneg (h.a_nonneg v x hv) (h.f_nonneg v x hv)
  · rw [h.eS v x hv]; exact h.gain v x hv
  · refine (h.hG v x hv).trans (le_of_eq ?_); ring
  · rw [h.eS v x hv]; exact h.hfvv v x hv
  · rw [h.eS v x hv]; refine (h.hGv v x hv).trans (le_of_eq ?_); ring
  · rw [h.eS v x hv, Real.norm_eq_abs, sq_abs]; exact le_of_eq (by ring)
  · rw [h.eS v x hv]
    have := mul_le_mul_of_nonneg_right (h.a_ω v x hv) (mul_nonneg (h.a_nonneg v x hv) (h.f_nonneg v x hv))
    linarith
  · rw [h.eS v x hv]; exact mul_le_mul_of_nonneg_right (h.a_δ v x hv) (h.f_nonneg v x hv)

/-- The rate of the wall. -/
noncomputable def rw' (d : ℕ) (q : ℝ) : ℝ := 1 / (200 * q ^ 2 * (1 + d))
/-- The slope of the wall. -/
noncomputable def rx (d : ℕ) (q : ℝ) : ℝ := rw' d q / (12 * q * (d + 1))

lemma rw'_pos (d : ℕ) {q : ℝ} (hq : 1 ≤ q) : 0 < rw' d q := by
  have : 0 < q := by linarith
  rw [rw']; positivity
lemma rx_pos (d : ℕ) {q : ℝ} (hq : 1 ≤ q) : 0 < rx d q := by
  have := rw'_pos d hq
  have : 0 < q := by linarith
  rw [rx]; positivity
lemma rw'_eq (d : ℕ) {q : ℝ} (hq : 1 ≤ q) : 200 * q ^ 2 * (1 + d) * rw' d q = 1 := by
  have : 0 < q := by linarith
  rw [rw']; field_simp
lemma rx_eq (d : ℕ) {q : ℝ} (hq : 1 ≤ q) : 12 * q * (d + 1) * rx d q = rw' d q := by
  have : 0 < q := by linarith
  rw [rx]; field_simp
lemma rw'_le (d : ℕ) {q : ℝ} (hq : 1 ≤ q) : q ^ 2 * rw' d q ≤ 1 / 200 := by
  have h := rw'_eq d hq
  have h1 := rw'_pos d hq
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (mul_nonneg (sq_nonneg q) h1.le)
  linarith
lemma rw'_le' (d : ℕ) {q : ℝ} (hq : 1 ≤ q) : rw' d q ≤ 1 / 200 := by
  have h := rw'_le d hq
  have h1 := rw'_pos d hq
  have h2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  nlinarith
lemma rx_le (d : ℕ) {q : ℝ} (hq : 1 ≤ q) : 12 * rx d q ≤ rw' d q := by
  have h := rx_eq d hq
  have h2 := rx_pos d hq
  have h1 : 1 ≤ q * (d + 1) := one_le_mul_of_one_le_of_one_le hq (by linarith [Nat.cast_nonneg (α := ℝ) d])
  nlinarith

/-- The smallness of `S / Φ`. -/
noncomputable def δq (q : ℝ) : ℝ := 1 / (10000 * q ^ 2)

lemma δq_eq {q : ℝ} (hq : 1 ≤ q) : q ^ 2 * δq q = 1 / 10000 := by
  have : 0 < q := by linarith
  rw [δq]; field_simp
lemma le_δq (d : ℕ) {q a : ℝ} (hq : 1 ≤ q) (h0 : 0 ≤ a) (h : a ≤ rw' d q) : a ^ 2 ≤ δq q := by
  have h1 := rw'_le d hq
  have hq0 : 0 < q := by linarith
  have h2 : q * a ≤ 1 / 200 := by nlinarith
  have h3 : (q * a) ^ 2 ≤ (1 / 200) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  rw [δq, le_div_iff₀ (by positivity)]; nlinarith

/-- The radial wall: `e^{b - c (v - Y) + λ √(1 + |x|²)}`. -/
noncomputable def wall (d : ℕ) (q b Y : ℝ) : Jet d :=
  Stat.rad (fun v => b - rw' d q * (v - Y)) (fun _ => -rw' d q) (fun _ => 0)
    (fun u => rx d q * √(1 + u)) (fun u => rx d q / (2 * √(1 + u)))
    (fun u => -(rx d q / (4 * (1 + u) * √(1 + u)))) (rw' d q ^ 2)

lemma wall_f (q b Y v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : (wall d q b Y).f v x =
    Real.exp (b - rw' d q * (v - Y) + rx d q * √(1 + ‖x‖ ^ 2)) := rfl

lemma prop_wall (b Y : ℝ) (P : Set (ℝ × EuclideanSpace ℝ (Fin d))) {q ω : ℝ} {l : ℝ → ℝ} (hq : 1 ≤ q)
    (hl0 : ∀ v, 0 ≤ l v) (hlq : ∀ v, l v ≤ q) (hω : ω ≤ rw' d q) : Prop' (wall d q b Y) (fun _ => rw' d q) P q l ω (δq q) := by
  have hc := rw'_pos d hq
  have hl := rx_pos d hq
  have e1 := rw'_eq d hq
  have e2 := rx_eq d hq
  have e3 := rx_le d hq
  have e4 := rw'_le' d hq
  have hq0 : 0 < q := by linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : 0 ≤ d * rx d q := mul_nonneg hd hl.le
  have hq3 : rx d q ^ 2 + 2 * rx d q ≤ 3 * rx d q := by nlinarith
  -- the conditions of a radial function, with constants which are not used
  have g := fun v₁ : ℝ => Stat.good_rad (d := d) (v₁ := v₁) (A := fun v => b - rw' d q * (v - Y)) (A₁ := fun _ => -rw' d q) (A₂ := fun _ => 0)
    (φ := fun u => rx d q * √(1 + u)) (φ₁ := fun u => rx d q / (2 * √(1 + u)))
    (φ₂ := fun u => -(rx d q / (4 * (1 + u) * √(1 + u)))) (κ := rw' d q ^ 2) (s₀ := 0) (s₁ := 0)
    (K := 1 / rw' d q) (δ := 1) (p := rx d q ^ 2) (q := rx d q ^ 2 + 2 * rx d q)
    (fun v => by
      refine ((((hasDerivAt_id v).sub_const Y).const_mul (rw' d q)).const_sub b).congr_deriv ?_; ring)
    (fun v => hasDerivAt_const _ _)
    (fun u hu => (Stat.prof_wall hl.le u hu).1) (fun u hu => (Stat.prof_wall hl.le u hu).2.1)
    (fun u hu => (Stat.prof_wall hl.le u hu).2.2.1) (fun u hu => (Stat.prof_wall hl.le u hu).2.2.2)
    le_rfl (sq_nonneg _)
    (fun v => by nlinarith)
    (fun v => by rw [abs_neg, abs_of_pos hc]; exact le_of_eq (by field_simp))
    (by nlinarith) (fun v => by rw [abs_zero]; nlinarith)
    (by
      have e : 1 / rw' d q * rw' d q ^ 2 = rw' d q := by field_simp
      rw [e]; linarith)
    (fun v => by rw [abs_neg, abs_of_pos hc]; linarith) (by nlinarith)
  have hf : ∀ v (x : EuclideanSpace ℝ (Fin d)), 0 < (wall d q b Y).f v x := fun v x => Real.exp_pos _
  have eS : ∀ v (x : EuclideanSpace ℝ (Fin d)), (wall d q b Y).S v x = rw' d q ^ 2 * (wall d q b Y).f v x :=
    fun v x => rfl
  have eK : ∀ y : ℝ, 1 / rw' d q * (rw' d q ^ 2 * y) = rw' d q * y := fun y => by field_simp
  have hLt : ∀ v (x : EuclideanSpace ℝ (Fin d)), ‖(wall d q b Y).L v x‖ ≤ (3 * rx d q) * (wall d q b Y).f v x :=
    fun v x => by
      have he := hf v x
      have hu : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      obtain ⟨-, -, -, h2⟩ := Stat.prof_wall hl.le _ hu
      refine (norm_add_le _ _).trans ?_
      change ‖(2 * (rx d q / (2 * √(1 + ‖x‖ ^ 2))) * (wall d q b Y).f v x) • ContinuousLinearMap.id ℝ _‖ +
        ‖((4 * (rx d q / (2 * √(1 + ‖x‖ ^ 2))) ^ 2 + 4 * (-(rx d q / (4 * (1 + ‖x‖ ^ 2) * √(1 + ‖x‖ ^ 2))))) *
          (wall d q b Y).f v x) • proj x‖ ≤ _
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos he, abs_two]
      have h3 : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      generalize (rx d q / (2 * √(1 + ‖x‖ ^ 2))) = p₁ at h2 ⊢
      generalize (-(rx d q / (4 * (1 + ‖x‖ ^ 2) * √(1 + ‖x‖ ^ 2)))) = p₂ at h2 ⊢
      have h4 : |4 * p₁ ^ 2 + 4 * p₂| ≤ 4 * p₁ ^ 2 + 4 * |p₂| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc _ ≤ 2 * |p₁| * (wall d q b Y).f v x * 1 +
            (4 * p₁ ^ 2 + 4 * |p₂|) * (wall d q b Y).f v x * ‖x‖ ^ 2 := by
            gcongr; exact norm_proj_le x
        _ = (2 * |p₁| + (4 * p₁ ^ 2 + 4 * |p₂|) * ‖x‖ ^ 2) * (wall d q b Y).f v x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans hq3) he.le
  have hGt : ∀ v (x : EuclideanSpace ℝ (Fin d)), ‖(wall d q b Y).G v x‖ ^ 2 ≤ rx d q ^ 2 * (wall d q b Y).f v x ^ 2 :=
    fun v x => by
      obtain ⟨-, -, h1, -⟩ := Stat.prof_wall hl.le _ (sq_nonneg ‖x‖)
      change ‖(2 * (rx d q / (2 * √(1 + ‖x‖ ^ 2))) * (wall d q b Y).f v x) • x‖ ^ 2 ≤ _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((wall d q b Y).f v x))
      linarith
  have hv1 : ∀ v : ℝ, v < v + 1 := fun v => lt_add_one v
  refine ⟨fun v x _ => (g (v + 1)).df v (hv1 v) x, fun v x _ => (g (v + 1)).dfv v (hv1 v) x,
    fun v x _ => (g (v + 1)).dG v (hv1 v) x, fun v x _ => (hf v x).le, fun v x _ => eS v x,
    fun _ _ _ => hc.le, fun _ _ _ => hω, fun _ _ _ => le_δq d hq hc.le le_rfl, fun v x _ => ?_, fun v x _ => ?_,
    fun v x _ => ?_, fun v x _ => ?_, fun v x _ => ?_, fun v x _ => ?_⟩
  · have he := hf v x
    have h1 := (le_abs_self _).trans ((abs_tr_le _).trans (mul_le_mul_of_nonneg_left (hLt v x) hd))
    have h2 := mul_le_mul_of_nonneg_left h1 (hl0 v)
    have h3 : l v * (d * (3 * rx d q * (wall d q b Y).f v x)) ≤ q * (d * (3 * rx d q * (wall d q b Y).f v x)) :=
      mul_le_mul_of_nonneg_right (hlq v) (by positivity)
    change -rw' d q * (wall d q b Y).f v x + _ ≤ _
    have h4 : -rw' d q + 3 * (q * (d * rx d q)) ≤ -(100 * q ^ 2 * (1 + d) * rw' d q ^ 2) := by
      have : 100 * q ^ 2 * (1 + d) * rw' d q ^ 2 = rw' d q / 2 := by
        rw [show 100 * q ^ 2 * (1 + (d : ℝ)) * rw' d q ^ 2 = 200 * q ^ 2 * (1 + d) * rw' d q * rw' d q / 2 by ring, e1]; ring
      have h6 : 0 < q * rx d q := by positivity
      rw [this]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 he.le
    linarith
  · change |-rw' d q * (wall d q b Y).f v x| ≤ _
    rw [abs_mul, abs_neg, abs_of_pos hc, abs_of_pos (hf v x)]
  · refine (hGt v x).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)); nlinarith
  · change |((-rw' d q) ^ 2 + 0) * (wall d q b Y).f v x| ≤ _
    rw [add_zero, neg_sq, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf v x).le)]
  · exact (hLt v x).trans (mul_le_mul_of_nonneg_right (by linarith) (hf v x).le)
  · have e : (wall d q b Y).Gv v x = (-rw' d q) • (wall d q b Y).G v x := by
      change (-rw' d q * _) • x = (-rw' d q) • (_ • x); rw [smul_smul]
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
    have h1 := mul_le_mul_of_nonneg_left (hGt v x) (sq_nonneg (rw' d q))
    have h2 : rx d q ^ 2 ≤ rw' d q := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg (rw' d q)) (sq_nonneg ((wall d q b Y).f v x)))
    linarith

end Sink

end UniverseBirth
