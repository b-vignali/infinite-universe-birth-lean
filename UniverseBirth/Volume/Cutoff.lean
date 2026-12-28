/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.Tiling

/-!
# A smooth cutoff function of a box
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

/-- `f` has values in `[0,1]`, a derivative of norm at most `A`, and this derivative has
Lipschitz constant `B`. -/
structure Tame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (f' : E → E →L[ℝ] ℝ)
    (A B : ℝ) : Prop where
  deriv : ∀ z, HasFDerivAt f (f' z) z
  nonneg : ∀ z, 0 ≤ f z
  le_one : ∀ z, f z ≤ 1
  bound : ∀ z, ‖f' z‖ ≤ A
  lip : ∀ z w, ‖f' z - f' w‖ ≤ B * ‖z - w‖

section Tame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
  {f' g' : E → E →L[ℝ] ℝ} {A B A' B' : ℝ}

lemma Tame.nonneg_bound (h : Tame f f' A B) : 0 ≤ A := (norm_nonneg _).trans (h.bound 0)

lemma Tame.lipschitz (h : Tame f f' A B) (z w : E) : |f z - f w| ≤ A * ‖z - w‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f) (f' := f') (C := A)
    (fun x _ => (h.deriv x).hasFDerivWithinAt) (fun x _ => h.bound x) (mem_univ w) (mem_univ z)
  simpa using this

lemma Tame.mul (h : Tame f f' A B) (h' : Tame g g' A' B') :
    Tame (fun z => f z * g z) (fun z => f z • g' z + g z • f' z) (A + A') (B + B' + 2 * A * A') where
  deriv z := (h.deriv z).mul (h'.deriv z)
  nonneg z := mul_nonneg (h.nonneg z) (h'.nonneg z)
  le_one z := mul_le_one₀ (h.le_one z) (h'.nonneg z) (h'.le_one z)
  bound z := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (h.nonneg z), Real.norm_of_nonneg (h'.nonneg z)]
    have h1 := mul_le_mul (h.le_one z) (h'.bound z) (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul (h'.le_one z) (h.bound z) (norm_nonneg _) zero_le_one
    linarith
  lip z w := by
    have e : f z • g' z + g z • f' z - (f w • g' w + g w • f' w) =
        (f z • (g' z - g' w) + (f z - f w) • g' w) + (g z • (f' z - f' w) + (g z - g w) • f' w) := by
      ext x; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    rw [e]
    have hn := norm_nonneg (z - w)
    have a1 : ‖f z • (g' z - g' w)‖ ≤ B' * ‖z - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (h.nonneg z)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h.le_one z)).trans (h'.lip z w)
    have a2 : ‖g z • (f' z - f' w)‖ ≤ B * ‖z - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (h'.nonneg z)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h'.le_one z)).trans (h.lip z w)
    have a3 : ‖(f z - f w) • g' w‖ ≤ A * ‖z - w‖ * A' := by
      rw [norm_smul]
      exact mul_le_mul (h.lipschitz z w) (h'.bound w) (norm_nonneg _)
        (mul_nonneg h.nonneg_bound hn)
    have a4 : ‖(g z - g w) • f' w‖ ≤ A' * ‖z - w‖ * A := by
      rw [norm_smul]
      exact mul_le_mul (h'.lipschitz z w) (h.bound w) (norm_nonneg _)
        (mul_nonneg h'.nonneg_bound hn)
    refine (norm_add_le _ _).trans ?_
    have b1 := norm_add_le (f z • (g' z - g' w)) ((f z - f w) • g' w)
    have b2 := norm_add_le (g z • (f' z - f' w)) ((g z - g w) • f' w)
    nlinarith

/-- Finite products. -/
lemma Tame.prod {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (h : ∀ i, ∃ f', Tame (f i) f' A B) :
    ∃ F', Tame (fun z => ∏ i ∈ s, f i z) F' (s.card * A) (s.card * B + 2 * (s.card * A) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun z => ?_, fun z => by simp, fun z => by simp, fun z => by simp,
      fun z w => by simp⟩
    simpa using hasFDerivAt_const (1 : ℝ) z
  | @insert i s hi ih =>
    obtain ⟨F', hF⟩ := ih
    obtain ⟨f', hf⟩ := h i
    · have := hf.mul hF
      simp only [Finset.prod_insert hi]
      refine ⟨_, this.deriv, this.nonneg, this.le_one, fun z => (this.bound z).trans (le_of_eq ?_),
        fun z w => (this.lip z w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
      · rw [Finset.card_insert_of_notMem hi]; push_cast; ring
      · rw [Finset.card_insert_of_notMem hi]; push_cast
        have : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
        nlinarith [mul_nonneg this (sq_nonneg A), sq_nonneg A]

/-- Composition with a linear form and a translation. -/
lemma Tame.comp {g : ℝ → ℝ} {g' : ℝ → ℝ →L[ℝ] ℝ} (h : Tame g g' A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (L : E →L[ℝ] ℝ) {c : ℝ} (hL : ‖L‖ ≤ c) (a : ℝ) :
    Tame (fun z => g (L z + a)) (fun z => (g' (L z + a)).comp L) (A * c) (B * c ^ 2) where
  deriv z := (h.deriv _).comp z (L.hasFDerivAt.add_const a)
  nonneg z := h.nonneg _
  le_one z := h.le_one _
  bound z := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h.bound _) hL (norm_nonneg _) hA)
  lip z w := by
    have hc := (norm_nonneg L).trans hL
    rw [← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖L z + a - (L w + a)‖ ≤ c * ‖z - w‖ := by
      rw [add_sub_add_right_eq_sub, ← map_sub]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    calc _ ≤ B * (c * ‖z - w‖) * c := mul_le_mul ((h.lip _ _).trans
            (mul_le_mul_of_nonneg_left h1 hB)) hL (norm_nonneg _)
            (mul_nonneg hB (mul_nonneg hc (norm_nonneg _)))
      _ = _ := by ring

/-- A smooth step from `0` to `1` on `[0,1]`. -/
lemma exists_step : ∃ C : ℝ, 1 ≤ C ∧ ∃ g', Tame Real.smoothTransition g' C C := by
  set f := Real.smoothTransition
  have hs : ContDiff ℝ 2 f := Real.smoothTransition.contDiff (n := 2)
  have hs1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 (by exact_mod_cast hs)).2.2
  have hs2 : Continuous (deriv (deriv f)) := hs1.continuous_deriv le_rfl
  have hz : ∀ x, x ∉ Icc (0 : ℝ) 1 → ∃ c, f =ᶠ[nhds x] fun _ => c := by
    intro x hx
    rcases lt_or_ge x 0 with h | h
    · exact ⟨0, by filter_upwards [Iio_mem_nhds h] with y hy
                   exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)⟩
    · have h1 : 1 < x := by by_contra h'; exact hx ⟨h, not_lt.1 h'⟩
      exact ⟨1, by filter_upwards [Ioi_mem_nhds h1] with y hy
                   exact Real.smoothTransition.one_of_one_le (le_of_lt hy)⟩
  have hz1 : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv f =ᶠ[nhds x] fun _ => 0 := by
    intro x hx
    obtain ⟨c, hc⟩ := hz x hx
    have := hc.deriv
    simpa using this
  obtain ⟨C₁, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := deriv f) hs1.continuous.continuousOn
  obtain ⟨C₂, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := deriv (deriv f)) hs2.continuousOn
  let C := max 1 (max C₁ C₂)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have h1' : ∀ x, ‖deriv f x‖ ≤ C := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (h1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [(hz1 x hx).eq_of_nhds, norm_zero]; exact hC
  have h2' : ∀ x, ‖deriv (deriv f) x‖ ≤ C := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (h2 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [(hz1 x hx).deriv_eq, deriv_const, norm_zero]; exact hC
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hs.differentiable (by norm_num) x).hasDerivAt
  refine ⟨C, le_max_left _ _, fun x => ContinuousLinearMap.toSpanSingleton ℝ (deriv f x),
    fun x => (hd x).hasFDerivAt, Real.smoothTransition.nonneg, Real.smoothTransition.le_one,
    fun x => ?_, fun x y => ?_⟩
  · rw [ContinuousLinearMap.norm_toSpanSingleton]; exact h1' x
  · have e : ContinuousLinearMap.toSpanSingleton ℝ (deriv f x) -
        ContinuousLinearMap.toSpanSingleton ℝ (deriv f y) =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv f x - deriv f y) := by
      ext; simp
    rw [e, ContinuousLinearMap.norm_toSpanSingleton]
    exact convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv f)
      (fun x _ => hs1.differentiable (by norm_num) x) (fun x _ => h2' x) (mem_univ y) (mem_univ x)

end Tame

/-- The box with its faces moved by `δ` towards the inside. -/
def shrunk (α δ : ℝ) : Set (Mink d) :=
  {z | z.t ∈ Ioo δ (α - δ) ∧ ∀ i, z.x i ∈ Ioo (-(α / 2) + δ) (α / 2 - δ)}

lemma shrunk_anti {α δ δ' : ℝ} (h : δ ≤ δ') : (shrunk α δ' : Set (Mink d)) ⊆ shrunk α δ := fun z hz =>
  ⟨⟨h.trans_lt hz.1.1, hz.1.2.trans_le (by linarith)⟩, fun i =>
    ⟨(by linarith : -(α / 2) + δ ≤ -(α / 2) + δ').trans_lt (hz.2 i).1,
      (hz.2 i).2.trans_le (by linarith)⟩⟩

lemma shrunk_zero {α : ℝ} : (shrunk α 0 : Set (Mink d)) = box α α := by
  ext z; simp [shrunk, box]

/-- **The cutoff function.** -/
theorem exists_template (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ α δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ (χ : Mink d → ℝ) (χ' : Mink d → Mink d →L[ℝ] ℝ), Tame χ χ' (C / δ) (C / δ ^ 2) ∧
      (∀ z, χ z ≠ 0 → z ∈ shrunk α δ) ∧ ∀ z ∈ shrunk α (2 * δ), χ z = 1 := by
  obtain ⟨C, hC, g', hg⟩ := exists_step
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let L : Option (Fin d) → Mink d →L[ℝ] ℝ := fun o => match o with
    | none => ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
    | some i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hL : ∀ o, ‖L o‖ ≤ 1 := by
    rintro (_ | i)
    · exact ContinuousLinearMap.norm_fst_le _ _ _
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]
      exact (PiLp.norm_apply_le z.x i).trans (norm_snd_le (z : ℝ × EuclideanSpace ℝ (Fin d)))
  have hLt : ∀ z, L none z = z.t := fun z => rfl
  have hLx : ∀ i z, L (some i) z = z.x i := fun i z => rfl
  let n : ℝ := (Finset.univ : Finset (Option (Fin d) × Bool)).card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨1 + n * C + 2 * (n * C) ^ 2, by nlinarith [mul_nonneg hn hC0, sq_nonneg (n * C)],
    fun α δ hδ hδ1 => ?_⟩
  let up : Option (Fin d) → ℝ := fun o => match o with | none => α | some _ => α / 2
  let dn : Option (Fin d) → ℝ := fun o => match o with | none => 0 | some _ => -(α / 2)
  let f : Option (Fin d) × Bool → Mink d → ℝ := fun q z =>
    if q.2 then Real.smoothTransition ((L q.1 z - (dn q.1 + δ)) / δ)
    else Real.smoothTransition ((up q.1 - δ - L q.1 z) / δ)
  have hf : ∀ q, ∃ f', Tame (f q) f' (C / δ) (C / δ ^ 2) := by
    rintro ⟨o, b⟩
    rw [div_eq_mul_inv C δ, div_eq_mul_inv C, ← inv_pow]
    cases b
    · have := hg.comp hC0 hC0 (-(δ⁻¹ • L o)) (c := δ⁻¹) (by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hL o)) ((up o - δ) / δ)
      have e : f (o, false) = fun z => Real.smoothTransition ((-(δ⁻¹ • L o)) z + (up o - δ) / δ) := by
        funext z
        change Real.smoothTransition _ = Real.smoothTransition (-(δ⁻¹ * L o z) + _)
        congr 1; ring
      rw [e]; exact ⟨_, this⟩
    · have := hg.comp hC0 hC0 (δ⁻¹ • L o) (c := δ⁻¹) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hL o)) (-(dn o + δ) / δ)
      have e : f (o, true) = fun z => Real.smoothTransition ((δ⁻¹ • L o) z + -(dn o + δ) / δ) := by
        funext z
        change Real.smoothTransition _ = Real.smoothTransition (δ⁻¹ * L o z + _)
        congr 1; ring
      rw [e]; exact ⟨_, this⟩
  obtain ⟨F', hF⟩ := Tame.prod Finset.univ (by positivity) (by positivity) hf
  refine ⟨_, F', ⟨hF.deriv, hF.nonneg, hF.le_one, fun z => (hF.bound z).trans ?_, fun z w =>
    (hF.lip z w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩, fun z hz => ?_,
    fun z hz => ?_⟩
  · change n * (C / δ) ≤ _
    rw [mul_div_assoc']
    gcongr; nlinarith [sq_nonneg (n * C)]
  · change n * (C / δ ^ 2) + 2 * (n * (C / δ)) ^ 2 ≤ _
    have e : n * (C / δ ^ 2) + 2 * (n * (C / δ)) ^ 2 = (n * C + 2 * (n * C) ^ 2) / δ ^ 2 := by
      field_simp
    rw [e]; gcongr; linarith
  · rw [Finset.prod_ne_zero_iff] at hz
    have h1 : ∀ o, dn o + δ < L o z := fun o => by
      have h2 : Real.smoothTransition ((L o z - (dn o + δ)) / δ) ≠ 0 := hz (o, true) (Finset.mem_univ _)
      rw [ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le] at h2
      have := (div_pos_iff_of_pos_right hδ).1 h2
      linarith
    have h1' : ∀ o, L o z < up o - δ := fun o => by
      have h2 : Real.smoothTransition ((up o - δ - L o z) / δ) ≠ 0 := hz (o, false) (Finset.mem_univ _)
      rw [ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le] at h2
      have := (div_pos_iff_of_pos_right hδ).1 h2
      linarith
    refine ⟨⟨?_, h1' none⟩, fun i => ⟨h1 (some i), h1' (some i)⟩⟩
    have : 0 + δ < z.t := h1 none
    linarith
  · refine Finset.prod_eq_one ?_
    have h1 : ∀ o, dn o + 2 * δ ≤ L o z := by
      rintro (_ | i)
      · have := hz.1.1; change 0 + 2 * δ ≤ z.t; linarith
      · exact (hz.2 i).1.le
    have h2 : ∀ o, L o z ≤ up o - 2 * δ := by
      rintro (_ | i)
      · exact hz.1.2.le
      · exact (hz.2 i).2.le
    rintro ⟨o, b⟩ -
    cases b
    · refine Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ?_)
      linarith [h2 o]
    · refine Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ?_)
      linarith [h1 o]

end UniverseBirth
