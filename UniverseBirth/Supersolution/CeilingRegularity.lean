/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Outline
public import UniverseBirth.OneStep.WeakDivergence

/-!
# Regularity of a ceiling made from a supersolution

All the bounds are powers of a large number `J`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

/-- On `s`, the function is bounded by `J ^ m` and Lipschitz with this constant. -/
def Pb {X E : Type*} [NormedAddCommGroup X] [SeminormedAddCommGroup E] (s : Set X) (J : ℝ) (m : ℕ)
    (f : X → E) : Prop :=
  (∀ z ∈ s, ‖f z‖ ≤ J ^ m) ∧ ∀ z ∈ s, ∀ w ∈ s, ‖f z - f w‖ ≤ J ^ m * ‖z - w‖

section Pb

variable {X E : Type*} [NormedAddCommGroup X] [SeminormedAddCommGroup E] {s : Set X} {J : ℝ} {m n l : ℕ}

lemma two_pow_le (hJ : 2 ≤ J) (m n : ℕ) : 2 * (J ^ m * J ^ n) ≤ J ^ (m + n + 1) := by
  have : 0 < J ^ m * J ^ n := by positivity
  rw [pow_succ, pow_add]; nlinarith

lemma add_pow_le (hJ : 2 ≤ J) (m n : ℕ) : J ^ m + J ^ n ≤ J ^ (m + n + 1) := by
  have h1 : 1 ≤ J ^ m := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ J ^ n := one_le_pow₀ (by linarith)
  have := two_pow_le hJ m n
  nlinarith

lemma Pb.mono {f : X → E} (h : Pb s J m f) (hJ : 2 ≤ J) (hmn : m ≤ n) : Pb s J n f := by
  have h1 : J ^ m ≤ J ^ n := pow_le_pow_right₀ (by linarith) hmn
  exact ⟨fun z hz => (h.1 z hz).trans h1, fun z hz w hw => (h.2 z hz w hw).trans (by gcongr)⟩

lemma Pb.add {f g : X → E} (hf : Pb s J m f) (hg : Pb s J n g) (hJ : 2 ≤ J) :
    Pb s J (m + n + 1) fun z => f z + g z := by
  have h := add_pow_le hJ m n
  refine ⟨fun z hz => (norm_add_le _ _).trans (by linarith [hf.1 z hz, hg.1 z hz]), fun z hz w hw => ?_⟩
  have e : f z + g z - (f w + g w) = (f z - f w) + (g z - g w) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_right h (norm_nonneg (z - w))
  linarith [hf.2 z hz w hw, hg.2 z hz w hw]

lemma Pb.neg {f : X → E} (hf : Pb s J m f) : Pb s J m fun z => -f z :=
  ⟨fun z hz => by rw [norm_neg]; exact hf.1 z hz, fun z hz w hw => by
    rw [← neg_sub', norm_neg]; exact hf.2 z hz w hw⟩

lemma Pb.sub {f g : X → E} (hf : Pb s J m f) (hg : Pb s J n g) (hJ : 2 ≤ J) :
    Pb s J (m + n + 1) fun z => f z - g z := by
  simp_rw [sub_eq_add_neg]; exact hf.add hg.neg hJ

lemma Pb.smul [NormedSpace ℝ E] {f : X → ℝ} {g : X → E} (hf : Pb s J m f) (hg : Pb s J n g) (hJ : 2 ≤ J) :
    Pb s J (m + n + 1) fun z => f z • g z := by
  have h := two_pow_le hJ m n
  have p1 : 0 < J ^ m := by positivity
  have p2 : 0 < J ^ n := by positivity
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · rw [norm_smul]
    have := mul_le_mul (hf.1 z hz) (hg.1 z hz) (norm_nonneg _) p1.le
    nlinarith
  · have e : f z • g z - f w • g w = (f z - f w) • g z + f w • (g z - g w) := by
      rw [sub_smul, smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := mul_le_mul (hf.2 z hz w hw) (hg.1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hf.1 w hw) (hg.2 z hz w hw) (norm_nonneg _) p1.le
    have := mul_le_mul_of_nonneg_right h (norm_nonneg (z - w))
    linarith

lemma Pb.mul {f g : X → ℝ} (hf : Pb s J m f) (hg : Pb s J n g) (hJ : 2 ≤ J) :
    Pb s J (m + n + 1) fun z => f z * g z := hf.smul hg hJ

lemma Pb.inv {f : X → ℝ} (hf : Pb s J m f) (hJ : 2 ≤ J) (hl : ∀ z ∈ s, (J ^ l)⁻¹ ≤ f z) :
    Pb s J (l + l + m) fun z => (f z)⁻¹ := by
  have p1 : 0 < J ^ l := by positivity
  have h0 : ∀ z ∈ s, 0 < f z := fun z hz => (inv_pos.2 p1).trans_le (hl z hz)
  have h1 : ∀ z ∈ s, (f z)⁻¹ ≤ J ^ l := fun z hz => inv_le_of_inv_le₀ p1 (hl z hz)
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (h0 z hz))]
    exact (h1 z hz).trans (pow_le_pow_right₀ (by linarith) (by omega))
  · have hz0 := (h0 z hz).ne'
    have hw0 := (h0 w hw).ne'
    have e : (f z)⁻¹ - (f w)⁻¹ = (f z)⁻¹ * (f w)⁻¹ * (f w - f z) := by field_simp
    rw [e, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (h0 z hz)), Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (h0 w hw)), norm_sub_rev, pow_add, pow_add]
    have k1 := (inv_pos.2 (h0 z hz)).le
    have k2 := (inv_pos.2 (h0 w hw)).le
    calc _ ≤ (J ^ l * J ^ l) * (J ^ m * ‖z - w‖) :=
          mul_le_mul (mul_le_mul (h1 z hz) (h1 w hw) k2 p1.le) (hf.2 z hz w hw) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring

lemma Pb.of_deriv {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E] {s : Set X} {J : ℝ}
    {m : ℕ} [NormedSpace ℝ X] [NormedSpace ℝ E] {f : X → E} {f' : X → X →L[ℝ] E}
    (hs : Convex ℝ s) (hf : ∀ z ∈ s, HasFDerivAt f (f' z) z) (hb : ∀ z ∈ s, ‖f z‖ ≤ J ^ m)
    (hb' : ∀ z ∈ s, ‖f' z‖ ≤ J ^ m) : Pb s J m f :=
  ⟨hb, fun z hz w hw => by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := f) (f' := f') (s := s)
      (C := J ^ m) (x := w) (y := z) (fun x hx => (hf x hx).hasFDerivWithinAt) hb' hs hw hz
    exact h⟩

lemma Pb.lip {f : X → E} (hf : Pb s J m f) (hJ : 2 ≤ J) : LipschitzOnWith (Real.toNNReal (J ^ m)) f s := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  exact hf.2 z hz w hw

end Pb

variable {d : ℕ}

lemma dv_time {h : ℝ → ℝ} {a η : ℝ} (x : EuclideanSpace ℝ (Fin d)) (hh : HasDerivAt h a η) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => h q.1) (dv a 0) (η, x) := by
  refine (hh.hasFDerivAt.comp (η, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (η, x)))).congr_fderiv ?_
  ext w <;> simp

lemma norm_dv_le (a : ℝ) (G : EuclideanSpace ℝ (Fin d)) : ‖dv a G‖ ≤ |a| + ‖G‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [dv_apply, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, add_mul]
  have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h3 := abs_real_inner_le_norm G z.2
  have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg G)
  linarith

lemma norm_dV_le (a : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ‖dV a L‖ ≤ ‖a‖ + ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [dV_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, add_mul]
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h3 := L.le_opNorm z.2
  have h4 := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg L)
  linarith

lemma Pb.dv {X : Type*} [NormedAddCommGroup X] {s : Set X} {J : ℝ} {m n : ℕ} {a : X → ℝ}
    {G : X → EuclideanSpace ℝ (Fin d)} (ha : Pb s J m a) (hG : Pb s J n G) (hJ : 2 ≤ J) :
    Pb s J (m + n + 1) fun z => dv (a z) (G z) := by
  have h := add_pow_le hJ m n
  refine ⟨fun z hz => (norm_dv_le _ _).trans (by
    have h1 := ha.1 z hz; have h2 := hG.1 z hz; rw [Real.norm_eq_abs] at h1; linarith), fun z hz w hw => ?_⟩
  have e : UniverseBirth.dv (a z) (G z) - UniverseBirth.dv (a w) (G w) = UniverseBirth.dv (a z - a w) (G z - G w) := by
    ext q <;> simp [inner_sub_left]
  rw [e]
  refine (norm_dv_le _ _).trans ?_
  have h1 := ha.2 z hz w hw
  rw [Real.norm_eq_abs] at h1
  have := mul_le_mul_of_nonneg_right h (norm_nonneg (z - w))
  linarith [hG.2 z hz w hw]

/-- A supersolution on a convex region, with bounds. -/
structure Cfg (d : ℕ) where
  U : Uni d
  F : Jet d
  (v₁ s₀ s₁ K δ K₁ J y : ℝ)
  (m₀ : ℝ)
  k : ℕ
  s : Set (Mink d)
  m₀_pos : 0 < m₀
  f_low : ∀ v < v₁, ∀ x, m₀ ≤ F.f v x
  conv : Convex ℝ s
  good : F.Good v₁ s₀ s₁ K δ
  small : Jet.Small d s₀ s₁ K δ K₁
  hℓ : ∀ η, ((U.g η)⁻¹) ^ 2 ∈ Icc s₀ s₁
  hlip : U.Lg * (U.g₀⁻¹) ^ 2 ≤ K₁
  J2 : 2 ≤ J
  g₁J : U.g₁ ≤ J
  g₀J : U.g₀⁻¹ ≤ J
  LJ : U.Lg ≤ J
  KJ : K ≤ J
  lt : ∀ z ∈ s, U.v z.t < v₁
  after : ∀ z ∈ s, U.η₁ ≤ z.t
  f_ge : ∀ z ∈ s, (J ^ k)⁻¹ ≤ F.f (U.v z.t) z.x
  f_le : ∀ z ∈ s, F.f (U.v z.t) z.x ≤ J ^ k
  E_ge : ∀ z ∈ s, (J ^ k)⁻¹ ≤ Real.exp (U.v z.t - y)
  E_le : ∀ z ∈ s, Real.exp (U.v z.t - y) ≤ J ^ k
  S_ge : ∀ z ∈ s, (J ^ k)⁻¹ ≤ F.S (U.v z.t) z.x

namespace Cfg

variable (C : Cfg d)

lemma δ1 : C.δ ≤ 1 := by
  have h2 : 1 ≤ C.K₁ ^ 3 := one_le_pow₀ C.small.one_le
  have h3 := mul_le_mul_of_nonneg_right h2 C.small.δ_pos.le
  have h4 := C.small.hδ
  have := C.small.δ_pos
  nlinarith

lemma J0 : 0 < C.J := by linarith [C.J2]

lemma g_pos (η : ℝ) : 0 < C.U.g η := C.U.g₀_pos.trans_le (C.U.g_ge η)

/-- The functions on events. -/
noncomputable def f (z : Mink d) : ℝ := C.F.f (C.U.v z.t) z.x
noncomputable def fv (z : Mink d) : ℝ := C.F.fv (C.U.v z.t) z.x
noncomputable def G (z : Mink d) : EuclideanSpace ℝ (Fin d) := C.F.G (C.U.v z.t) z.x
noncomputable def N (z : Mink d) : ℝ := C.F.N (C.U.v z.t) z.x
noncomputable def Q (z : Mink d) : ℝ := C.F.Q (C.U.g z.t)⁻¹ (C.U.v z.t) z.x
noncomputable def E (z : Mink d) : ℝ := Real.exp (C.U.v z.t - C.y)
noncomputable def W (z : Mink d) : ℝ := C.E z * (C.f z)⁻¹

lemma f_pos' {z : Mink d} (hz : C.U.v z.t < C.v₁) : 0 < C.f z := C.m₀_pos.trans_le (C.f_low _ hz _)

lemma f_pos {z : Mink d} (hz : z ∈ C.s) : 0 < C.f z := C.f_pos' (C.lt z hz)

lemma S_le {z : Mink d} (hz : z ∈ C.s) : C.F.S (C.U.v z.t) z.x ≤ C.f z := by
  refine (C.good.hS _ (C.lt z hz) _).trans ?_
  have := mul_le_mul_of_nonneg_right C.δ1 (C.f_pos hz).le
  rw [one_mul] at this; exact this

lemma of_sq {a : EuclideanSpace ℝ (Fin d)} {z : Mink d} (hz : z ∈ C.s)
    (h : ‖a‖ ^ 2 ≤ C.δ * C.F.S (C.U.v z.t) z.x * C.F.f (C.U.v z.t) z.x) : ‖a‖ ≤ C.f z := by
  refine le_of_sq_le_sq (h.trans ?_) (C.f_pos hz).le
  have h1 := C.S_le hz
  have h2 := C.good.S_nonneg _ (C.lt z hz) z.x
  have h3 := mul_le_mul C.δ1 h1 h2 zero_le_one
  have h4 := mul_le_mul_of_nonneg_right h3 (C.f_pos hz).le
  rw [one_mul] at h4
  rw [sq]; exact h4

lemma of_K {a : ℝ} {z : Mink d} (hz : z ∈ C.s) (h : a ≤ C.K * C.F.S (C.U.v z.t) z.x) :
    a ≤ C.J ^ (C.k + 1) := by
  refine h.trans ?_
  have h2 := C.good.S_nonneg _ (C.lt z hz) z.x
  rw [pow_succ']
  exact mul_le_mul C.KJ ((C.S_le hz).trans (C.f_le z hz)) h2 C.J0.le

lemma pow_le {m n : ℕ} (h : m ≤ n) : C.J ^ m ≤ C.J ^ n := pow_le_pow_right₀ (by linarith [C.J2]) h

lemma g_mul_le {a : ℝ} {m : ℕ} (η : ℝ) (h0 : 0 ≤ a) (h : a ≤ C.J ^ m) : C.U.g η * a ≤ C.J ^ (m + 1) := by
  rw [pow_succ']
  exact mul_le_mul ((C.U.g_le η).trans C.g₁J) h h0 C.J0.le

lemma hasDeriv_f {z : Mink d} (hz : C.U.v z.t < C.v₁) :
    HasFDerivAt C.f (dv (C.U.g z.t * C.fv z) (C.G z)) z :=
  dv_comp (C.U.deriv_v z.t) (C.good.df _ hz z.x)

lemma pb_f : Pb C.s C.J (C.k + 3) C.f := by
  refine Pb.of_deriv C.conv (fun z hz => C.hasDeriv_f (C.lt z hz)) (fun z hz => ?_) fun z hz => ?_
  · rw [Real.norm_eq_abs, abs_of_pos (C.f_pos hz)]
    exact (C.f_le z hz).trans (C.pow_le (by omega))
  · refine (norm_dv_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (C.g_pos _)]
    have h1 := C.g_mul_le z.t (abs_nonneg _) (C.of_K hz (C.good.hfv _ (C.lt z hz) z.x))
    have h2 := (C.of_sq hz (C.good.hG _ (C.lt z hz) z.x)).trans (C.f_le z hz)
    have h3 : C.J ^ C.k ≤ C.J ^ (C.k + 1 + 1) := C.pow_le (by omega)
    have h4 : 2 * C.J ^ (C.k + 1 + 1) ≤ C.J ^ (C.k + 3) := by
      rw [show C.k + 3 = C.k + 1 + 1 + 1 by ring, pow_succ _ (C.k + 1 + 1)]
      have := pow_pos C.J0 (C.k + 1 + 1); nlinarith [C.J2]
    change C.U.g z.t * |C.F.fv _ _| + ‖C.F.G _ _‖ ≤ _
    linarith

lemma pb_fv : Pb C.s C.J (C.k + 3) C.fv := by
  refine Pb.of_deriv C.conv (fun z hz => dv_comp (C.U.deriv_v z.t) (C.good.dfv _ (C.lt z hz) z.x))
    (fun z hz => ?_) fun z hz => ?_
  · exact (C.of_K hz (C.good.hfv _ (C.lt z hz) z.x)).trans (C.pow_le (by omega))
  · refine (norm_dv_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (C.g_pos _)]
    have h0 : |C.F.fvv (C.U.v z.t) z.x| ≤ C.J ^ C.k := by
      refine (C.good.hfvv _ (C.lt z hz) z.x).trans ?_
      have h2 := C.good.S_nonneg _ (C.lt z hz) z.x
      have := mul_le_mul C.δ1 ((C.S_le hz).trans (C.f_le z hz)) h2 zero_le_one
      rwa [one_mul] at this
    have h1 := C.g_mul_le z.t (abs_nonneg _) h0
    have h2 := (C.of_sq hz (C.good.hGv _ (C.lt z hz) z.x)).trans (C.f_le z hz)
    have h3 : C.J ^ C.k ≤ C.J ^ (C.k + 1 + 1) := C.pow_le (by omega)
    have h3' : C.J ^ (C.k + 1) ≤ C.J ^ (C.k + 1 + 1) := C.pow_le (by omega)
    have h4 : 2 * C.J ^ (C.k + 1 + 1) ≤ C.J ^ (C.k + 3) := by
      rw [show C.k + 3 = C.k + 1 + 1 + 1 by ring, pow_succ _ (C.k + 1 + 1)]
      have := pow_pos C.J0 (C.k + 1 + 1); nlinarith [C.J2]
    linarith

lemma pb_G : Pb C.s C.J (C.k + 3) C.G := by
  refine Pb.of_deriv C.conv (fun z hz => dV_comp (C.U.deriv_v z.t) (C.good.dG _ (C.lt z hz) z.x))
    (fun z hz => ?_) fun z hz => ?_
  · exact ((C.of_sq hz (C.good.hG _ (C.lt z hz) z.x)).trans (C.f_le z hz)).trans (C.pow_le (by omega))
  · refine (norm_dV_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (C.g_pos _)]
    have h1 := C.g_mul_le z.t (norm_nonneg _)
      ((C.of_sq hz (C.good.hGv _ (C.lt z hz) z.x)).trans (C.f_le z hz))
    have h2 := C.of_K hz (C.good.hL _ (C.lt z hz) z.x)
    have h3 : C.J ^ (C.k + 1) ≤ C.J ^ (C.k + 1 + 1) := C.pow_le (by omega)
    have h4 : 2 * C.J ^ (C.k + 1 + 1) ≤ C.J ^ (C.k + 3) := by
      rw [show C.k + 3 = C.k + 1 + 1 + 1 by ring, pow_succ _ (C.k + 1 + 1)]
      have := pow_pos C.J0 (C.k + 1 + 1); nlinarith [C.J2]
    linarith

lemma pb_g : Pb C.s C.J 1 fun z => C.U.g z.t := by
  refine ⟨fun z _ => ?_, fun z _ w _ => ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos (C.g_pos _), pow_one]; exact (C.U.g_le _).trans C.g₁J
  · rw [Real.norm_eq_abs, pow_one]
    refine (C.U.g_lip _ _).trans ?_
    exact mul_le_mul C.LJ (norm_fst_le (z - w : ℝ × EuclideanSpace ℝ (Fin d))) (abs_nonneg _) C.J0.le

lemma pb_E : Pb C.s C.J (C.k + 1) C.E := by
  refine Pb.of_deriv (f' := fun z => dv (C.E z * C.U.g z.t) 0) C.conv (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · have h1 : HasDerivAt (fun η => Real.exp (C.U.v η - C.y)) (C.E z * C.U.g z.t) z.t :=
      ((C.U.deriv_v z.t).sub_const _).exp
    exact dv_time z.x h1
  · rw [Real.norm_eq_abs, E, abs_of_pos (Real.exp_pos _)]
    exact (C.E_le z hz).trans (C.pow_le (by omega))
  · refine (norm_dv_le _ _).trans ?_
    rw [norm_zero, add_zero, abs_mul, E, abs_of_pos (Real.exp_pos _), abs_of_pos (C.g_pos _), mul_comm]
    exact C.g_mul_le _ (Real.exp_pos _).le (C.E_le z hz)

lemma pb_finv : Pb C.s C.J (3 * C.k + 3) fun z => (C.f z)⁻¹ :=
  (C.pb_f.inv C.J2 C.f_ge).mono C.J2 (by omega)

lemma pb_W : Pb C.s C.J (4 * C.k + 5) C.W := (C.pb_E.mul C.pb_finv C.J2).mono C.J2 (by omega)

lemma pb_N : Pb C.s C.J (2 * C.k + 7) C.N := (C.pb_f.sub C.pb_fv C.J2).mono C.J2 (by omega)

lemma pb_ginv : Pb C.s C.J 3 fun z => (C.U.g z.t)⁻¹ := by
  refine (C.pb_g.inv (l := 1) C.J2 fun z _ => ?_).mono C.J2 (by omega)
  rw [pow_one]
  exact (inv_le_of_inv_le₀ C.U.g₀_pos C.g₀J).trans (C.U.g_ge _)

/-- The derivative of the ceiling. -/
noncomputable def W' (z : Mink d) : Mink d →L[ℝ] ℝ :=
  (C.W z * (C.f z)⁻¹) • dv (C.U.g z.t * C.N z) (-C.G z)

lemma pb_W' : Pb C.s C.J (10 * C.k + 25) C.W' :=
  ((C.pb_W.mul C.pb_finv C.J2).smul ((C.pb_g.mul C.pb_N C.J2).dv C.pb_G.neg C.J2) C.J2).mono C.J2
    (by omega)

lemma hasDeriv_W {z : Mink d} (hz : C.U.v z.t < C.v₁) : HasFDerivAt C.W (C.W' z) z := by
  have h1 : HasDerivAt (fun η => Real.exp (C.U.v η - C.y)) (C.E z * C.U.g z.t) z.t :=
    ((C.U.deriv_v z.t).sub_const _).exp
  have h2 : HasFDerivAt C.E (dv (C.E z * C.U.g z.t) 0) z := by
    exact dv_time z.x h1
  have h3 := Jet.dv_mul (q := z) h2 (dv_inv (C.hasDeriv_f hz) (C.f_pos' hz).ne')
  refine HasFDerivAt.congr_fderiv h3 ?_
  have h0 := (C.f_pos' hz).ne'
  have eN : C.N z = C.f z - C.fv z := rfl
  change _ = (C.W z * (C.f z)⁻¹) • dv (C.U.g z.t * C.N z) (-C.G z)
  rw [eN, W]
  refine ContinuousLinearMap.ext fun (w : ℝ × EuclideanSpace ℝ (Fin d)) => ?_
  simp [real_inner_smul_left]; field_simp; ring

end Cfg

end UniverseBirth
