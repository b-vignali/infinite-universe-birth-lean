/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.ConstantAndWall

/-!
# The slowly decaying kernel `T^(a-b) (T + |x - z|²)^(-a)`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

namespace Jet

/-- The kernel, for `T = A + M (V - v)`. -/
noncomputable def ker (a b A M c V : ℝ) (z : EuclideanSpace ℝ (Fin d)) : Jet d :=
  let T : ℝ → ℝ := fun v => A + M * (V - v)
  let R : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun v x => T v + ‖x - z‖ ^ 2
  let k : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun v x => T v ^ (a - b) * R v x ^ (-a)
  { f := k
    fv := fun v x => k v x * (-M * ((a - b) / T v - a / R v x))
    fvv := fun v x => k v x * (M ^ 2 * (((a - b) / T v - a / R v x) ^ 2 - (a - b) / T v ^ 2 + a / R v x ^ 2))
    G := fun v x => (k v x * (-(2 * a) / R v x)) • (x - z)
    Gv := fun v x => (k v x * (-M * (((a - b) / T v - a / R v x) * (-(2 * a) / R v x) +
      2 * a / R v x ^ 2))) • (x - z)
    L := fun v x => (k v x * (-(2 * a) / R v x)) • ContinuousLinearMap.id ℝ _ +
      (k v x * (4 * a * (a + 1) / R v x ^ 2)) • proj (x - z)
    S := fun v x => k v x * (c * a / T v) }

section
variable {a b A M c V : ℝ} {z : EuclideanSpace ℝ (Fin d)}

lemma hasFDerivAt_ker (hA : 0 < A) (hM : 0 ≤ M) {v : ℝ} (hv : v < V) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (ker a b A M c V z).f q.1 q.2)
      (dv ((ker a b A M c V z).fv v x) ((ker a b A M c V z).G v x)) (v, x) ∧
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (A + M * (V - q.1) + ‖q.2 - z‖ ^ 2)⁻¹)
      (dv (M / (A + M * (V - v) + ‖x - z‖ ^ 2) ^ 2)
        ((-2 / (A + M * (V - v) + ‖x - z‖ ^ 2) ^ 2) • (x - z))) (v, x) := by
  have hT : 0 < A + M * (V - v) := by have := mul_nonneg hM (sub_pos.2 hv).le; linarith
  have hR : 0 < A + M * (V - v) + ‖x - z‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => A + M * (V - q.1))
      (dv (-M) 0) (v, x) := by
    have h := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (v, x))).const_sub V).const_mul M).const_add A)
    refine h.congr_fderiv ?_
    ext q <;> simp
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => ‖q.2 - z‖ ^ 2)
      (dv 0 ((2 : ℝ) • (x - z))) (v, x) := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (v, x))).sub_const z).norm_sq
    refine h.congr_fderiv ?_
    ext q <;> simp [real_inner_smul_left, inner_sub_left]
  have h3 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => A + M * (V - q.1) + ‖q.2 - z‖ ^ 2)
      (dv (-M) ((2 : ℝ) • (x - z))) (v, x) := (h1.add h2).congr_fderiv (by ext q <;> simp)
  constructor
  · have h4 := (h1.rpow_const (p := a - b) (Or.inl hT.ne')).mul (h3.rpow_const (p := -a) (Or.inl hR.ne'))
    refine h4.congr_fderiv ?_
    have e1 : (A + M * (V - v)) ^ (a - b - 1) = (A + M * (V - v)) ^ (a - b) / (A + M * (V - v)) := by
      rw [Real.rpow_sub_one hT.ne']
    have e2 : (A + M * (V - v) + ‖x - z‖ ^ 2) ^ (-a - 1) =
        (A + M * (V - v) + ‖x - z‖ ^ 2) ^ (-a) / (A + M * (V - v) + ‖x - z‖ ^ 2) := by
      rw [Real.rpow_sub_one hR.ne']
    ext q
    · simp [ker, e1, e2]; field_simp; ring
    · simp [ker, e1, e2, real_inner_smul_left]; field_simp
  · refine ((hasDerivAt_inv hR.ne').comp_hasFDerivAt (v, x) h3).congr_fderiv ?_
    ext q
    · simp; field_simp
    · simp [real_inner_smul_left]; field_simp

lemma dv_mul {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {α β : ℝ} {G H : EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f (dv α G) q) (hg : HasFDerivAt g (dv β H) q) :
    HasFDerivAt (fun q => f q * g q) (dv (α * g q + f q * β) (g q • G + f q • H)) q := by
  refine (hf.mul hg).congr_fderiv ?_
  ext w
  · simp; ring
  · simp [real_inner_smul_left, inner_add_left]; ring

set_option maxHeartbeats 800000 in
-- six inequalities
/-- The inequalities, with `i = 1 / T`, `w = T / R`. -/
lemma ker_num {s₀ s₁ K δ i w s D : ℝ} (hD : 1 ≤ D) (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁) (hδ : 0 < δ)
    (hM : M = 8 * s₁) (ha : 0 < a) (ha1 : a ≤ 1 / 10) (hb : M * b = a * s₀) (hb0 : 0 < b)
    (hba : b ≤ a) (haδ : a ≤ δ * s₀) (hi : 0 < i) (hi1 : i ≤ 1) (hAδ : 2 * M ^ 2 * i ≤ δ * s₀)
    (hK : M ≤ K * s₀) (hK8 : 8 ≤ K * s₀) (hw : 0 < w) (hw1 : w ≤ 1) (hs' : s ∈ Icc s₀ s₁) :
    (-M * (i * (a - b - a * w)) + s * (-(2 * a) * (w * i) * D + 4 * a * (a + 1) * ((1 - w) * w * i))
      ≤ -(s₀ * a * i)) ∧
    |-M * (i * (a - b - a * w))| ≤ K * (s₀ * a * i) ∧
    (2 * a) ^ 2 * ((1 - w) * w * i) ≤ δ * (s₀ * a * i) ∧
    |M ^ 2 * ((i * (a - b - a * w)) ^ 2 - (a - b) * i ^ 2 + a * (w * i) ^ 2)| ≤ δ * (s₀ * a * i) ∧
    2 * a * (w * i) + 4 * a * (a + 1) * ((1 - w) * w * i) ≤ K * (s₀ * a * i) ∧
    (M * (2 * a) * i * (w - (a - b - a * w))) ^ 2 * ((1 - w) * w * i) ≤ δ * (s₀ * a * i) := by
  have hM0 : 0 < M := by rw [hM]; linarith
  have hw2 : 0 ≤ (1 - w) * w := mul_nonneg (by linarith) hw.le
  have hw4 : (1 - w) * w ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
  have haw : a * w ≤ a := by nlinarith
  have haw0 : 0 < a * w := by positivity
  have hP : |a - b - a * w| ≤ a := by rw [abs_le]; constructor <;> linarith
  have hsa : 0 < s₀ * a := by positivity
  have hai : 0 < a * i := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : -M * (a - b - a * w) + s * (-(2 * a) * w * D + 4 * a * (a + 1) * ((1 - w) * w)) ≤
        -(s₀ * a) := by
      have h2 : s * (4 * a * (a + 1) * ((1 - w) * w)) ≤ s₁ * (6 * a * (1 - w)) := by
        refine mul_le_mul hs'.2 ?_ (by positivity) (by linarith)
        have h3 : 4 * (a + 1) * w ≤ 6 := by
          have : 4 * (a + 1) * w ≤ 4 * (1 / 10 + 1) * 1 := by gcongr
          linarith
        have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ a * (1 - w) from
          mul_nonneg ha.le (by linarith))
        linarith
      have h3 : s₀ * (2 * a * w) ≤ s * (2 * a * w * D) :=
        mul_le_mul hs'.1 (le_mul_of_one_le_right (by positivity) hD) (by positivity)
          (hs₀.le.trans hs'.1)
      have h4 : s₀ * (a * (1 - w)) ≤ s₁ * (a * (1 - w)) :=
        mul_le_mul_of_nonneg_right hs (mul_nonneg ha.le (by linarith))
      have h5 : M * (a * (1 - w)) = 8 * (s₁ * (a * (1 - w))) := by rw [hM]; ring
      have h6 : 0 ≤ s₀ * (a * (1 - w)) := mul_nonneg hs₀.le (mul_nonneg ha.le (by linarith))
      linarith
    have := mul_le_mul_of_nonneg_right h1 hi.le
    linarith
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos hM0, abs_of_pos hi]
    have h1 : M * (i * |a - b - a * w|) ≤ (K * s₀) * (i * a) := by gcongr
    linarith
  · have h1 : (2 * a) ^ 2 * ((1 - w) * w * i) ≤ (2 * a) ^ 2 * (1 / 4 * i) := by gcongr
    have h2 : a * (a * i) ≤ δ * s₀ * (a * i) := mul_le_mul_of_nonneg_right haδ hai.le
    linarith
  · have h1 : |(a - b - a * w) ^ 2 - (a - b) + a * w ^ 2| ≤ 2 * a := by
      have h2 : (a - b - a * w) ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hP).1]) (by linarith [(abs_le.1 hP).2])
      have h3 : a * w ^ 2 ≤ a := by nlinarith
      have h4 : 0 ≤ a * w ^ 2 := by positivity
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - b - a * w)]
    have e : M ^ 2 * ((i * (a - b - a * w)) ^ 2 - (a - b) * i ^ 2 + a * (w * i) ^ 2) =
      (M ^ 2 * i * i) * ((a - b - a * w) ^ 2 - (a - b) + a * w ^ 2) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ M ^ 2 * i * i by positivity)
    have h3 := mul_le_mul_of_nonneg_right hAδ hai.le
    linarith
  · have h1 : 2 * a * (w * i) ≤ 2 * a * (1 * i) := by gcongr
    have h2 : 4 * a * (a + 1) * ((1 - w) * w * i) ≤ 4 * a * (1 / 10 + 1) * (1 / 4 * i) := by gcongr
    have h3 := mul_le_mul_of_nonneg_right hK8 hai.le
    linarith
  · have h1 : (w - (a - b - a * w)) ^ 2 ≤ 2 := by
      have := abs_le.1 hP
      have h2 : |w - (a - b - a * w)| ≤ 11 / 10 := by rw [abs_le]; constructor <;> linarith
      have h3 := sq_abs (w - (a - b - a * w))
      nlinarith [abs_nonneg (w - (a - b - a * w))]
    have e : (M * (2 * a) * i * (w - (a - b - a * w))) ^ 2 * ((1 - w) * w * i) =
      (4 * M ^ 2 * a ^ 2 * i ^ 2 * i) * ((w - (a - b - a * w)) ^ 2 * ((1 - w) * w)) := by ring
    have h2 : (w - (a - b - a * w)) ^ 2 * ((1 - w) * w) ≤ 2 * (1 / 4) := by gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * M ^ 2 * a ^ 2 * i ^ 2 * i by positivity)
    have h4 := mul_le_mul_of_nonneg_right hAδ (show 0 ≤ a ^ 2 * i ^ 2 by positivity)
    have h5 : a ^ 2 * i ^ 2 ≤ a * i := by
      have : a * i ≤ 1 := by nlinarith
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ δ * s₀ by positivity)
    rw [e]; linarith

set_option maxHeartbeats 1600000 in
-- six inequalities and three derivatives
lemma good_ker {s₀ s₁ K δ : ℝ} (hd : 1 ≤ d) (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁) (hδ : 0 < δ)
    (hA : 1 ≤ A) (hM : M = 8 * s₁) (ha : 0 < a) (ha1 : a ≤ 1 / 10) (hb : M * b = a * s₀)
    (haδ : a ≤ δ * s₀) (haδ' : s₀ * a ≤ δ) (hAδ : 2 * M ^ 2 ≤ δ * s₀ * A) (hK : M ≤ K * s₀)
    (hK8 : 8 ≤ K * s₀) : (ker a b A M s₀ V z).Good V s₀ s₁ K δ := by
  have hM0 : 0 < M := by rw [hM]; linarith
  have hb0 : 0 < b := by
    have : 0 < M * b := by rw [hb]; positivity
    exact pos_of_mul_pos_right this hM0.le
  have hba : b ≤ a := by
    have : M * b ≤ M * a := by rw [hb, hM]; nlinarith
    exact le_of_mul_le_mul_left this hM0
  have hT : ∀ v < V, 1 ≤ A + M * (V - v) := fun v hv => by
    have := mul_nonneg hM0.le (sub_pos.2 hv).le; linarith
  have hTA : ∀ v < V, A ≤ A + M * (V - v) := fun v hv => by
    have := mul_nonneg hM0.le (sub_pos.2 hv).le; linarith
  have hk : ∀ v < V, ∀ x, 0 < (ker a b A M s₀ V z).f v x := fun v hv x => by
    have := hT v hv
    have h2 : 0 < A + M * (V - v) + ‖x - z‖ ^ 2 := by positivity
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos h2 _)
  have hTi : ∀ v < V, ∀ x, HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (A + M * (V - q.1))⁻¹)
      (dv (M / (A + M * (V - v)) ^ 2) 0) (v, x) := fun v hv x => by
    have h1 : 0 < A + M * (V - v) := by linarith [hT v hv]
    have h := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (v, x))).const_sub V).const_mul M).const_add A)
    refine ((hasDerivAt_inv h1.ne').comp_hasFDerivAt (v, x) h).congr_fderiv ?_
    ext q <;> simp; field_simp
  -- the numbers
  have key : ∀ v < V, ∀ x : EuclideanSpace ℝ (Fin d), ∃ T ρ R P : ℝ, T = A + M * (V - v) ∧
      ρ = ‖x - z‖ ^ 2 ∧ R = T + ρ ∧ P = (a - b) / T - a / R ∧ A ≤ T ∧ 1 ≤ T ∧ 0 ≤ ρ ∧ T ≤ R :=
    fun v hv x => ⟨_, _, _, _, rfl, rfl, rfl, rfl, hTA v hv, hT v hv, by positivity,
      le_add_of_nonneg_right (by positivity)⟩
  refine ⟨fun v hv x => (hasFDerivAt_ker (by linarith) hM0.le hv x).1, fun v hv x => ?_,
    fun v hv x => ?_, fun v hv x => (hk v hv x).le, fun v hv x => ?_, fun v hv x s hs' => ?_,
    fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_, fun v hv x => ?_,
    fun v hv x => ?_⟩
  · have h1 := (hasFDerivAt_ker (a := a) (b := b) (c := s₀) (z := z) (show 0 < A by linarith) hM0.le hv x).1
    have h2 := (hasFDerivAt_ker (a := a) (b := b) (c := s₀) (z := z) (show 0 < A by linarith) hM0.le hv x).2
    have h3 := (((hTi v hv x).const_mul (a - b)).sub (h2.const_mul a)).const_mul (-M)
    have h4 := (h1.mul h3)
    have e : (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (ker a b A M s₀ V z).fv q.1 q.2) =
        fun q => (ker a b A M s₀ V z).f q.1 q.2 * (-M * ((a - b) * (A + M * (V - q.1))⁻¹ -
          a * (A + M * (V - q.1) + ‖q.2 - z‖ ^ 2)⁻¹)) := by
      ext q; simp only [ker, div_eq_mul_inv]
    rw [e]
    refine h4.congr_fderiv ?_
    obtain ⟨T, ρ, R, P, hT1, hρ, hR1, hP, -, -, -, -⟩ := key v hv x
    ext w
    · simp only [ker]; simp; simp only [← hT1, ← hρ, ← hR1]; ring
    · simp only [ker]; simp [real_inner_smul_left]; simp only [← hT1, ← hρ, ← hR1]; ring
  · have h1 := (hasFDerivAt_ker (a := a) (b := b) (c := s₀) (z := z) (show 0 < A by linarith) hM0.le hv x).1
    have h2 := (hasFDerivAt_ker (a := a) (b := b) (c := s₀) (z := z) (show 0 < A by linarith) hM0.le hv x).2
    have h4 := (h1.mul (h2.const_mul (-(2 * a)))).smul
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (v, x))).sub_const z)
    have e : (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (ker a b A M s₀ V z).G q.1 q.2) =
        fun q => ((ker a b A M s₀ V z).f q.1 q.2 * (-(2 * a) *
          (A + M * (V - q.1) + ‖q.2 - z‖ ^ 2)⁻¹)) • (q.2 - z) := by
      ext q; simp only [ker, div_eq_mul_inv]
    rw [e]
    refine h4.congr_fderiv ?_
    obtain ⟨T, ρ, R, P, hT1, hρ, hR1, hP, -, -, -, -⟩ := key v hv x
    ext w j
    · simp only [ker]; simp; simp only [← hT1, ← hρ, ← hR1]; ring
    · simp only [ker]; simp [real_inner_smul_left]; simp only [← hT1, ← hρ, ← hR1]; ring
  · have := hk v hv x; have := hT v hv
    exact mul_nonneg (hk v hv x).le (div_nonneg (by positivity) (by linarith))
  all_goals
    obtain ⟨T, ρ, R, P, hT1, hρ, hR1, hP, hAT, h1T, hρ0, hTR⟩ := key v hv x
    have hk0 := hk v hv x
    have hT0 : 0 < T := by linarith
    have hR0 : 0 < R := by linarith
    have hi : 0 < T⁻¹ := inv_pos.2 hT0
    have hi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1T
    have hw : 0 < T / R := by positivity
    have hw1 : T / R ≤ 1 := (div_le_one hR0).2 hTR
    have hAi : 2 * M ^ 2 * T⁻¹ ≤ δ * s₀ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hT0]
      exact hAδ.trans (mul_le_mul_of_nonneg_left hAT (by positivity))
    have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have num := fun s hs' => ker_num (i := T⁻¹) (w := T / R) (s := s) hD hs₀ hs hδ hM ha ha1 hb
      hb0 hba haδ hi hi1 hAi hK hK8 hw hw1 hs'
    have eP : P = T⁻¹ * (a - b - a * (T / R)) := by rw [hP]; field_simp
    have eR : 1 / R = T / R * T⁻¹ := by field_simp
    have eρ : ρ / R ^ 2 = (1 - T / R) * (T / R) * T⁻¹ := by
      have : ρ = R - T := by rw [hR1]; ring
      rw [this]; field_simp
    set k := (ker a b A M s₀ V z).f v x with hkdef
  · obtain ⟨h, -⟩ := num s hs'
    have e1 : (ker a b A M s₀ V z).fv v x = k * (-M * P) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1, hP]
    have e2 : tr ((ker a b A M s₀ V z).L v x) = k * (-(2 * a) * (1 / R) * d +
        4 * a * (a + 1) * (ρ / R ^ 2)) := by
      simp only [hkdef, ker, tr_add, tr_smul, tr_id, tr_proj, ← hT1, ← hρ, ← hR1]; ring
    have e3 : (ker a b A M s₀ V z).S v x = k * (s₀ * a * T⁻¹) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1]; ring
    rw [e1, e2, e3, eP, eR, eρ]
    have := mul_le_mul_of_nonneg_left h hk0.le
    linarith
  · obtain ⟨-, h, -⟩ := num s₀ ⟨le_rfl, hs⟩
    have e1 : (ker a b A M s₀ V z).fv v x = k * (-M * P) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1, hP]
    have e3 : (ker a b A M s₀ V z).S v x = k * (s₀ * a * T⁻¹) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1]; ring
    rw [e1, e3, eP, abs_mul, abs_of_pos hk0]
    have := mul_le_mul_of_nonneg_left h hk0.le
    linarith
  · obtain ⟨-, -, h, -⟩ := num s₀ ⟨le_rfl, hs⟩
    have e1 : ‖(ker a b A M s₀ V z).G v x‖ ^ 2 = k ^ 2 * ((2 * a) ^ 2 * (ρ / R ^ 2)) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
    have e3 : (ker a b A M s₀ V z).S v x = k * (s₀ * a * T⁻¹) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1]; ring
    rw [e1, e3, eρ]
    have := mul_le_mul_of_nonneg_left h (sq_nonneg k)
    linarith
  · obtain ⟨-, -, -, h, -⟩ := num s₀ ⟨le_rfl, hs⟩
    have e1 : (ker a b A M s₀ V z).fvv v x = k * (M ^ 2 * (P ^ 2 - (a - b) * T⁻¹ ^ 2 +
        a * (1 / R) ^ 2)) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1, hP]; field_simp
    have e3 : (ker a b A M s₀ V z).S v x = k * (s₀ * a * T⁻¹) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1]; ring
    rw [e1, e3, eP, eR, abs_mul, abs_of_pos hk0]
    have := mul_le_mul_of_nonneg_left h hk0.le
    linarith
  · obtain ⟨-, -, -, -, h, -⟩ := num s₀ ⟨le_rfl, hs⟩
    have e1 : ‖(ker a b A M s₀ V z).L v x‖ ≤ k * (2 * a * (1 / R) +
        4 * a * (a + 1) * (ρ / R ^ 2)) := by
      have h1 : (ker a b A M s₀ V z).L v x = (k * (-(2 * a) / R)) • ContinuousLinearMap.id ℝ _ +
          (k * (4 * a * (a + 1) / R ^ 2)) • proj (x - z) := by
        simp only [hkdef, ker, ← hT1, ← hρ, ← hR1]
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hk0,
        abs_div, abs_neg, abs_of_pos hR0, abs_of_pos (show 0 < 2 * a by positivity),
        abs_of_pos (show 0 < 4 * a * (a + 1) / R ^ 2 by positivity)]
      have h2 := norm_proj_le (x - z)
      rw [← hρ] at h2
      have h3 : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      calc _ ≤ k * (2 * a / R) * 1 + k * (4 * a * (a + 1) / R ^ 2) * ρ := by gcongr
        _ = _ := by ring
    have e3 : (ker a b A M s₀ V z).S v x = k * (s₀ * a * T⁻¹) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1]; ring
    refine e1.trans ?_
    rw [e3, eR, eρ]
    have := mul_le_mul_of_nonneg_left h hk0.le
    linarith
  · obtain ⟨-, -, -, -, -, h⟩ := num s₀ ⟨le_rfl, hs⟩
    have e1 : ‖(ker a b A M s₀ V z).Gv v x‖ ^ 2 = k ^ 2 * ((M * (2 * a) * T⁻¹ *
        (T / R - (a - b - a * (T / R)))) ^ 2 * (ρ / R ^ 2)) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [← hP, eP]; field_simp; ring
    have e3 : (ker a b A M s₀ V z).S v x = k * (s₀ * a * T⁻¹) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1]; ring
    rw [e1, e3, eρ]
    have := mul_le_mul_of_nonneg_left h (sq_nonneg k)
    linarith
  · have e3 : (ker a b A M s₀ V z).S v x = k * (s₀ * a * T⁻¹) := by
      simp only [hkdef, ker, ← hT1, ← hρ, ← hR1]; ring
    rw [e3]
    have h1 : s₀ * a * T⁻¹ ≤ δ := by nlinarith [mul_pos hs₀ ha]
    have := mul_le_mul_of_nonneg_left h1 hk0.le
    linarith

end

end Jet

end UniverseBirth
