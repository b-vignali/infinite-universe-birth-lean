/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.McDiarmid.Independent
public import UniverseBirth.Basic.PoissonModel
public import UniverseBirth.NoFirstEvent.Sparse

/-!
# Concentration for functions of a Poisson process

`F` is a function of finite sets that changes by at most `log (K (n + 1))` when a point is added to
a set of `n` points. If the mean number of points is at most `R`, then `F` is close to its mean.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {M : Type u} [MeasurableSpace M]

/-- Small changes when a point is added. -/
structure SlowlyVarying (F : Set M → ℝ) (K : ℝ) : Prop where
  law : LawF F
  empty : F ∅ = 0
  step : ∀ (S : Set M) (x : M), S.Finite → x ∉ S → |F (insert x S) - F S| ≤ Real.log (K * (S.ncard + 1))

lemma SlowlyVarying.insert_le {F : Set M → ℝ} {K : ℝ} (hF : SlowlyVarying F K) (hK : 1 ≤ K)
    {S : Set M} (x : M) (hS : S.Finite) {R : ℝ} (hR : (S.ncard : ℝ) + 1 ≤ R) :
    |F (insert x S) - F S| ≤ Real.log (K * R) := by
  have h0 : (0 : ℝ) ≤ S.ncard := Nat.cast_nonneg _
  by_cases hx : x ∈ S
  · rw [insert_eq_of_mem hx, sub_self, abs_zero]
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hK (by linarith))
  · refine (hF.step S x hS hx).trans (Real.log_le_log (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left hR (by linarith)

omit [MeasurableSpace M] in
lemma ncard_range_le {n : ℕ} (v : Fin n → M) : (range v).ncard ≤ n := by
  have := ncard_image_le (f := v) (s := univ) finite_univ
  rwa [image_univ, ncard_univ, Nat.card_fin] at this

/-- The first `n` points of a sequence. -/
def firsts (u : ℕ → M) (n : ℕ) : Set M := range fun i : Fin n => u i

omit [MeasurableSpace M] in
lemma firsts_succ (u : ℕ → M) (n : ℕ) : firsts u (n + 1) = insert (u n) (firsts u n) := by
  ext x
  simp only [firsts, mem_range, mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last n, rfl⟩
    · exact ⟨j.castSucc, rfl⟩

lemma SlowlyVarying.firsts_le {F : Set M → ℝ} {K : ℝ} (hF : SlowlyVarying F K) (hK : 1 ≤ K)
    (u : ℕ → M) {R : ℝ} (n k : ℕ) (hR : ((n + k : ℕ) : ℝ) ≤ R) :
    |F (firsts u (n + k)) - F (firsts u n)| ≤ k * Real.log (K * R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (le_trans (by exact_mod_cast Nat.le_succ _) hR)
    have h2 := hF.insert_le hK (S := firsts u (n + k)) (u (n + k)) (finite_range _) (R := R) (by
      refine le_trans ?_ hR
      have := ncard_range_le fun i : Fin (n + k) => u i
      exact_mod_cast Nat.succ_le_succ this)
    rw [← firsts_succ] at h2
    calc _ ≤ |F (firsts u (n + (k + 1))) - F (firsts u (n + k))| +
          |F (firsts u (n + k)) - F (firsts u n)| := abs_sub_le _ _ _
      _ ≤ _ := by push_cast; rw [← add_assoc] at *; linarith

lemma SlowlyVarying.firsts_abs_le {F : Set M → ℝ} {K : ℝ} (hF : SlowlyVarying F K) (hK : 1 ≤ K)
    (u : ℕ → M) (n n' : ℕ) {R : ℝ} (hn : (n : ℝ) ≤ R) (hn' : (n' : ℝ) ≤ R) :
    |F (firsts u n) - F (firsts u n')| ≤ |(n : ℝ) - n'| * Real.log (K * R) := by
  rcases le_total n n' with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have := hF.firsts_le hK u n k hn'
    rw [abs_sub_comm, abs_sub_comm (n : ℝ)]
    refine this.trans_eq ?_
    push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg k)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have := hF.firsts_le hK u n' k hn
    refine this.trans_eq ?_
    push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg k)]

/-- McDiarmid's inequality for `n` independent points. -/
lemma SlowlyVarying.mcdiarmid {F : Set M → ℝ} {K : ℝ} (hF : SlowlyVarying F K) (hK : 1 ≤ K)
    (Q : Measure M) [IsProbabilityMeasure Q] {n : ℕ} {R : ℝ} (hn : 0 < n) (hR : (n : ℝ) ≤ R) {h : ℝ}
    (hh : 0 ≤ h) (hL : 0 < Real.log (K * R)) :
    ∃ a : ℝ, (Measure.infinitePi fun _ : ℕ => Q).real
      {u | h * Real.log (K * R) ≤ |F (firsts u n) - a|} ≤ 2 * Real.exp (-(h ^ 2 / (2 * n))) := by
  set L := Real.log (K * R)
  have hind : iIndepFun (fun (i : Fin n) (u : ℕ → M) => u i) (Measure.infinitePi fun _ : ℕ => Q) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ => id) fun _ => measurable_id).precomp
      Fin.val_injective
  have hbd : ∀ (i : Fin n) (x x' : Fin n → M), (∀ l, l ≠ i → x l = x' l) →
      |F (range x) - F (range x')| ≤ ((⟨2 * L, by positivity⟩ : ℝ≥0) : ℝ) := by
    intro i x x' hxx
    have hr : ∀ y : Fin n → M, range y = insert (y i) (y '' {l | l ≠ i}) := by
      intro y; ext z
      constructor
      · rintro ⟨l, rfl⟩
        by_cases h : l = i
        · exact Or.inl (congrArg y h)
        · exact Or.inr ⟨l, h, rfl⟩
      · rintro (rfl | ⟨l, -, rfl⟩) <;> exact mem_range_self _
    have himg : x '' {l | l ≠ i} = x' '' {l | l ≠ i} := image_congr fun l hl => hxx l hl
    have hc : (((x '' {l | l ≠ i}).ncard : ℕ) : ℝ) + 1 ≤ R := by
      refine le_trans ?_ hR
      have h1 := ncard_image_le (f := x) (s := {l | l ≠ i}) (toFinite _)
      have h2 : ({l | l ≠ i} : Set (Fin n)).ncard = n - 1 := by
        have : ({l | l ≠ i} : Set (Fin n)) = univ \ {i} := by ext; simp
        rw [this, ncard_sdiff_singleton_of_mem (mem_univ i), ncard_univ, Nat.card_fin]
      have : (x '' {l | l ≠ i}).ncard + 1 ≤ n := by omega
      exact_mod_cast this
    have h1 := hF.insert_le hK (x i) ((toFinite {l | l ≠ i}).image x) hc
    have h2 := hF.insert_le hK (x' i) ((toFinite {l | l ≠ i}).image x) hc
    rw [hr x, hr x', ← himg]
    change _ ≤ 2 * L
    calc _ ≤ |F (insert (x i) (x '' {l | l ≠ i})) - F (x '' {l | l ≠ i})| +
          |F (x '' {l | l ≠ i}) - F (insert (x' i) (x '' {l | l ≠ i}))| := abs_sub_le _ _ _
      _ ≤ _ := by rw [abs_sub_comm (F (x '' _))]; linarith
  have h3 := hind.measureReal_abs_sub_integral_ge_le_of_bounded_differences
    (fun i => (measurable_pi_apply _).aemeasurable) (fun v => F (range v)) (hF.law n)
    (fun _ => ⟨2 * L, by positivity⟩) hbd (t := h * L) (by positivity)
  refine ⟨_, h3.trans_eq ?_⟩
  congr 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change -2 * (h * L) ^ 2 / (n * (2 * L) ^ 2) = _
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-! ### The number of points -/

lemma integrable_exp_poisson (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => Real.exp (t * n)) (poissonMeasure r) := by
  have h := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r t
  have h2 := (integrable_map_measure (μ := poissonMeasure r) (f := fun n : ℕ => (n : ℝ))
    (g := fun x : ℝ => Real.exp (t * x)) (by fun_prop)
    (measurable_of_countable _).aemeasurable).1 h
  exact h2

lemma integral_exp_poisson (r : ℝ≥0) (t : ℝ) :
    ∫ n : ℕ, Real.exp (t * n) ∂poissonMeasure r = Real.exp (r * (Real.exp t - 1)) := by
  have h := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) t
  rw [mgf, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)] at h
  exact h

/-- Deviations of a Poisson variable. -/
lemma poisson_tail (r : ℝ≥0) {R h : ℝ} (hr : (r : ℝ) ≤ R) (hh : 0 ≤ h) (hhR : h ≤ R) (hR : 0 < R) :
    (poissonMeasure r).real {n : ℕ | h ≤ |(n : ℝ) - r|} ≤ 2 * Real.exp (-(h ^ 2 / (4 * R))) := by
  have key : ∀ s : ℝ, |s| ≤ 1 → (poissonMeasure r).real {n : ℕ | s * r + |s| * h ≤ s * n} ≤
      Real.exp (r * s ^ 2 - |s| * h) := by
    intro s hs
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := poissonMeasure r)
      (f := fun n : ℕ => Real.exp (s * n)) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (integrable_exp_poisson r s) (Real.exp (s * r + |s| * h))
    rw [integral_exp_poisson] at h1
    have h2 : {n : ℕ | Real.exp (s * r + |s| * h) ≤ Real.exp (s * n)} =
        {n : ℕ | s * r + |s| * h ≤ s * n} := by ext n; simp
    rw [h2] at h1
    have h3 : (poissonMeasure r).real {n : ℕ | s * r + |s| * h ≤ s * n} ≤
        Real.exp (r * (Real.exp s - 1)) / Real.exp (s * r + |s| * h) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact h1
    refine h3.trans ?_
    rw [← Real.exp_sub]
    refine Real.exp_le_exp.2 ?_
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hs)).2
    have h5 : (0 : ℝ) ≤ r := r.2
    nlinarith
  have hs : |h / (2 * R)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  have hexp : ∀ s : ℝ, |s| = h / (2 * R) → Real.exp (r * s ^ 2 - |s| * h) ≤
      Real.exp (-(h ^ 2 / (4 * R))) := by
    intro s hs
    refine Real.exp_le_exp.2 ?_
    rw [← sq_abs, hs]
    have : (r : ℝ) * (h / (2 * R)) ^ 2 ≤ R * (h / (2 * R)) ^ 2 :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    have h2 : R * (h / (2 * R)) ^ 2 - h / (2 * R) * h = -(h ^ 2 / (4 * R)) := by field_simp; ring
    linarith
  rcases hh.eq_or_lt with rfl | hpos
  · have : (poissonMeasure r).real {n : ℕ | (0 : ℝ) ≤ |(n : ℝ) - r|} ≤ 1 := measureReal_le_one
    refine this.trans ?_
    norm_num
  have hp : 0 < h / (2 * R) := by positivity
  have hsub : {n : ℕ | h ≤ |(n : ℝ) - r|} ⊆
      {n : ℕ | h / (2 * R) * r + |h / (2 * R)| * h ≤ h / (2 * R) * n} ∪
      {n : ℕ | -(h / (2 * R)) * r + |-(h / (2 * R))| * h ≤ -(h / (2 * R)) * n} := by
    intro n hn
    rcases le_abs.1 (show h ≤ |(n : ℝ) - r| from hn) with h1 | h1
    · left
      change h / (2 * R) * r + |h / (2 * R)| * h ≤ h / (2 * R) * n
      rw [abs_of_pos hp]; nlinarith
    · right
      change -(h / (2 * R)) * r + |-(h / (2 * R))| * h ≤ -(h / (2 * R)) * n
      rw [abs_neg, abs_of_pos hp]; nlinarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have k1 := (key _ hs).trans (hexp _ (abs_of_pos hp))
  have k2 := (key (-(h / (2 * R))) (by rwa [abs_neg])).trans (hexp _ (by rw [abs_neg, abs_of_pos hp]))
  linarith

/-- The fourth moment. -/
lemma poisson_fourth (r : ℝ≥0) {R : ℝ} (hr : (r : ℝ) ≤ R) (hR : 1 ≤ R) :
    Integrable (fun n : ℕ => ((n : ℝ) + 1) ^ 4) (poissonMeasure r) ∧
    ∫ n : ℕ, ((n : ℝ) + 1) ^ 4 ∂poissonMeasure r ≤ 600 * R ^ 4 := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hpt : ∀ n : ℕ, ((n : ℝ) + 1) ^ 4 ≤ 24 * R ^ 4 * Real.exp 1 * Real.exp (1 / R * n) := by
    intro n
    have h1 := Real.pow_div_factorial_le_exp (x := ((n : ℝ) + 1) / R) (by positivity) 4
    have h2 : Real.exp (((n : ℝ) + 1) / R) ≤ Real.exp 1 * Real.exp (1 / R * n) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
      calc ((n : ℝ) + 1) / R = 1 / R * n + 1 / R := by ring
        _ ≤ _ := by linarith
    have h3 := h1.trans h2
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h3
    refine h3.trans_eq ?_
    norm_num [Nat.factorial]; ring
  have hi := (integrable_exp_poisson r (1 / R)).const_mul (24 * R ^ 4 * Real.exp 1)
  have hint : Integrable (fun n : ℕ => ((n : ℝ) + 1) ^ 4) (poissonMeasure r) :=
    hi.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun n => by rw [Real.norm_of_nonneg (by positivity)]; exact hpt n)
  refine ⟨hint, (integral_mono hint hi hpt).trans ?_⟩
  rw [integral_const_mul, integral_exp_poisson]
  have h1 : Real.exp (r * (Real.exp (1 / R) - 1)) ≤ Real.exp 2 := by
    refine Real.exp_le_exp.2 ?_
    have hs : |1 / R| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hR0]; exact hR
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hs)).2
    have h3 : (1 / R) ^ 2 ≤ 1 / R := by
      have : 1 / R ≤ 1 := (abs_le.1 hs).2
      have : 0 < 1 / R := by positivity
      nlinarith
    have h4 : Real.exp (1 / R) - 1 ≤ 2 / R := by
      have : 2 / R = 1 / R + 1 / R := by ring
      linarith
    calc (r : ℝ) * (Real.exp (1 / R) - 1) ≤ r * (2 / R) := mul_le_mul_of_nonneg_left h4 r.2
      _ ≤ R * (2 / R) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = 2 := by field_simp
  have h5 : Real.exp 1 * Real.exp 2 ≤ 25 := by
    rw [← Real.exp_add]
    have h6 := Real.exp_one_lt_d9
    have h7 : Real.exp (1 + 2) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h7]
    have : Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 3
    norm_num at this ⊢; linarith
  calc _ ≤ 24 * R ^ 4 * Real.exp 1 * Real.exp 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 24 * R ^ 4 * (Real.exp 1 * Real.exp 2) := by ring
    _ ≤ 24 * R ^ 4 * 25 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-! ### Concentration -/

/-- **Concentration.** -/
theorem SlowlyVarying.concentration [StandardBorelSpace M] {F : Set M → ℝ} {K : ℝ}
    (hF : SlowlyVarying F K) (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {m : Measure M} [NullSingletonClass m] {X : Ω → Set M}
    (hX : IsPoissonProcess m Pr X) {B : Set M} (hB : MeasurableSet B) (hfin : m B < ∞) {R h : ℝ}
    (hR : (m B).toReal ≤ R) (hR2 : 2 ≤ R) (hh : 1 ≤ h) (hhR : h ≤ R)
    (hp : 4 * Real.exp (-(h ^ 2 / (4 * R))) * (1300 * K ^ 2 * R ^ 4) ≤ 1) :
    Integrable (fun ω => F (X ω ∩ B)) Pr ∧
    Pr.real {ω | 10 * h * Real.log (K * (2 * R)) ≤ |F (X ω ∩ B) - ∫ ω', F (X ω' ∩ B) ∂Pr|} ≤
      4 * Real.exp (-(h ^ 2 / (4 * R))) := by
  classical
  set L := Real.log (K * (2 * R)) with hLdef
  have hR0 : (0 : ℝ) < R := by linarith
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  rcases eq_or_ne (m B) 0 with h0 | h0
  · -- no point
    have he : (fun ω => F (X ω ∩ B)) =ᵐ[Pr] fun _ => 0 := by
      have h1 := lintegral_encard hX hB hfin
      rw [h0, lintegral_eq_zero_iff (measurable_encard hX hB)] at h1
      filter_upwards [h1] with ω hω
      have h2 : (X ω ∩ B).encard = 0 := by simpa using hω
      rw [encard_eq_zero.1 h2, hF.empty]
    refine ⟨(integrable_const 0).congr he.symm, ?_⟩
    have h3 : ∫ ω', F (X ω' ∩ B) ∂Pr = 0 := by rw [integral_congr_ae he]; simp
    have h4 : Pr {ω | 10 * h * L ≤ |F (X ω ∩ B) - ∫ ω', F (X ω' ∩ B) ∂Pr|} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [he] with ω hω
      rw [hω, h3, sub_zero, abs_zero, not_le]
      positivity
    rw [measureReal_def, h4, ENNReal.toReal_zero]
    positivity
  have : IsFiniteMeasure (m.restrict B) := isFiniteMeasure_restrict.2 hfin.ne
  have : NeZero (m.restrict B) := ⟨fun h => h0 (Measure.restrict_eq_zero.1 h)⟩
  obtain ⟨Y, hY, hY'⟩ := exists_iid (m.restrict B)
  have hu : (m.restrict B) univ = m B := Measure.restrict_apply_univ B
  rw [hu] at hY hY'
  set Q : Measure M := (m B)⁻¹ • m.restrict B with hQ
  have : IsProbabilityMeasure Q := ⟨by
    rw [hQ, Measure.smul_apply, hu, smul_eq_mul, ENNReal.inv_mul_cancel h0 hfin.ne]⟩
  set r := (m B).toNNReal
  have hr : (r : ℝ) = (m B).toReal := rfl
  set I : Measure (ℕ → M) := Measure.infinitePi fun _ : ℕ => Q
  set P := (poissonMeasure r).prod I
  let g : ℕ × (ℕ → M) → ℝ := fun p => F (firsts p.2 p.1)
  have hid : IdentDistrib (fun ω => F (X ω ∩ B)) g Pr P := by
    have h1 := identDistrib_law' (hX.restrict hB) hY MeasurableSet.univ
      (measure_lt_top _ _) (fun _ _ _ => rfl) hF.law
    simp only [inter_univ] at h1
    refine h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd ?_)
    filter_upwards [hY'] with p hp
    rw [hp]; rfl
  suffices hs : Integrable g P ∧ P.real {p | 10 * h * L ≤ |g p - ∫ q, g q ∂P|} ≤
      4 * Real.exp (-(h ^ 2 / (4 * R))) by
    refine ⟨hid.integrable_iff.2 hs.1, ?_⟩
    rw [hid.integral_eq]
    have h1 := hid.measure_mem_eq (s := {y | 10 * h * L ≤ |y - ∫ q, g q ∂P|})
      (measurableSet_le measurable_const (by fun_prop))
    rw [measureReal_def]
    exact (congrArg ENNReal.toReal h1).trans_le hs.2
  -- the reference number of points
  let n₀ : ℕ := ⌈(r : ℝ)⌉₊ + 1
  have hn1 : (r : ℝ) ≤ n₀ := (Nat.le_ceil _).trans (by simp [n₀])
  have hn2 : (n₀ : ℝ) ≤ r + 2 := by
    have := Nat.ceil_lt_add_one (NNReal.coe_nonneg r)
    have e : (n₀ : ℝ) = (⌈(r : ℝ)⌉₊ : ℝ) + 1 := by simp [n₀]
    rw [e]; linarith
  have hn3 : (n₀ : ℝ) ≤ 2 * R := by linarith
  obtain ⟨a, ha⟩ := hF.mcdiarmid hK Q (n := n₀) (R := 2 * R) (Nat.succ_pos _) hn3 (h := h)
    (by linarith) (by linarith)
  have hexp : Real.exp (-(h ^ 2 / (2 * n₀))) ≤ Real.exp (-(h ^ 2 / (4 * R))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) ?_ (by linarith)))
    have : (0 : ℝ) < n₀ := by exact_mod_cast Nat.succ_pos _
    positivity
  set e := Real.exp (-(h ^ 2 / (4 * R)))
  have he0 : 0 < e := Real.exp_pos _
  have hq1 : (1 : ℝ) ≤ 1300 * K ^ 2 * R ^ 4 := by
    have h1 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
    have h2 : (1 : ℝ) ≤ R ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [one_le_mul_of_one_le_of_one_le h1 h2]
  set q := 1300 * K ^ 2 * R ^ 4 with hqdef
  have he1 : 4 * e ≤ 1 := by nlinarith
  -- the exceptional events
  let A₁ : Set (ℕ × (ℕ → M)) := Prod.fst ⁻¹' {n : ℕ | h ≤ |(n : ℝ) - r|}
  let U : Set (ℕ → M) := {u | h * L ≤ |F (firsts u n₀) - a|}
  have hmf : Measurable fun u : ℕ → M => F (firsts u n₀) :=
    (hF.law n₀).comp (Measurable.of_eval fun i => measurable_pi_apply _)
  have hU : MeasurableSet U := measurableSet_le measurable_const ((hmf.sub_const a).abs)
  let A₂ : Set (ℕ × (ℕ → M)) := Prod.snd ⁻¹' U
  have hA1 : MeasurableSet A₁ := measurable_fst (MeasurableSet.of_discrete)
  have hA2 : MeasurableSet A₂ := measurable_snd hU
  have hP1 : P.real A₁ ≤ 2 * e := by
    have h1 : P A₁ = poissonMeasure r {n : ℕ | h ≤ |(n : ℝ) - r|} :=
      measurePreserving_fst.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet
    rw [measureReal_def, h1]
    exact poisson_tail r (hr ▸ hR) (by linarith) hhR hR0
  have hP2 : P.real A₂ ≤ 2 * e := by
    have h1 : P A₂ = I U := measurePreserving_snd.measure_preimage hU.nullMeasurableSet
    rw [measureReal_def, h1]
    exact ha.trans (by linarith)
  have hPA : P.real (A₁ ∪ A₂) ≤ 4 * e := (measureReal_union_le _ _).trans (by linarith)
  -- off these events
  have hgood : ∀ p ∉ A₁ ∪ A₂, |g p - a| ≤ 4 * h * L := by
    intro p hp
    have h1 : |(p.1 : ℝ) - r| < h := not_le.1 fun h => hp (Or.inl h)
    have h2 : |F (firsts p.2 n₀) - a| < h * L := not_le.1 fun h => hp (Or.inr h)
    have h1' := abs_lt.1 h1
    have h3 := hF.firsts_abs_le hK p.2 p.1 n₀ (R := 2 * R) (by linarith) hn3
    have h4 : |(p.1 : ℝ) - n₀| ≤ 3 * h := abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : |(p.1 : ℝ) - n₀| * L ≤ 3 * h * L := mul_le_mul_of_nonneg_right h4 (by linarith)
    calc |g p - a| ≤ |g p - F (firsts p.2 n₀)| + |F (firsts p.2 n₀) - a| := abs_sub_le _ _ _
      _ ≤ _ := by change |F _ - _| + _ ≤ _; linarith
  -- size
  have hlog : ∀ y : ℝ, 1 ≤ y → Real.log (K * y) ≤ K * y := fun y hy =>
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hab : |a| ≤ 6 * K * R ^ 2 := by
    obtain ⟨u, hu⟩ : ∃ u, u ∉ U := by
      by_contra hc
      push Not at hc
      have : U = univ := eq_univ_of_forall hc
      have h1 : I.real U ≤ 2 * e := ha.trans (by linarith)
      rw [this, probReal_univ] at h1
      linarith
    have h2 : |F (firsts u n₀) - a| < h * L := not_le.1 hu
    have h3 := hF.firsts_abs_le hK u n₀ 0 (R := 2 * R) hn3 (by simp; linarith)
    have h4 : firsts u 0 = ∅ := by ext; simp [firsts]
    rw [h4, hF.empty, sub_zero, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at h3
    have h5 : |a| ≤ |F (firsts u n₀)| + |F (firsts u n₀) - a| := by
      have := abs_sub_abs_le_abs_sub a (F (firsts u n₀))
      rw [abs_sub_comm a] at this; linarith
    have h6 : L ≤ K * (2 * R) := hlog _ (by linarith)
    have h7 : (n₀ : ℝ) * L ≤ 2 * R * L := mul_le_mul_of_nonneg_right hn3 (by linarith)
    have h8 : h * L ≤ R * L := mul_le_mul_of_nonneg_right hhR (by linarith)
    have h9 : 3 * R * L ≤ 3 * R * (K * (2 * R)) := mul_le_mul_of_nonneg_left h6 (by linarith)
    calc |a| ≤ 3 * R * L := by linarith
      _ ≤ _ := h9.trans_eq (by ring)
  have hgb : ∀ p, |g p| ≤ K * ((p.1 : ℝ) + 1) ^ 2 := by
    intro p
    have h3 := hF.firsts_abs_le hK p.2 p.1 0 (R := p.1 + 1) (by linarith) (by simp; positivity)
    have h4 : firsts p.2 0 = ∅ := by ext; simp [firsts]
    rw [h4, hF.empty, sub_zero, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at h3
    have h0 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
    have h5 := hlog (p.1 + 1) (by linarith)
    refine h3.trans ((mul_le_mul_of_nonneg_left h5 h0).trans ?_)
    have : 0 ≤ K * ((p.1 : ℝ) + 1) := by positivity
    nlinarith
  obtain ⟨hf1, hf2⟩ := poisson_fourth r (hr ▸ hR) (by linarith : (1 : ℝ) ≤ R)
  have hmp : MeasurePreserving (Prod.fst : ℕ × (ℕ → M) → ℕ) P (poissonMeasure r) :=
    measurePreserving_fst
  have hf1' : Integrable (fun p : ℕ × (ℕ → M) => ((p.1 : ℝ) + 1) ^ 4) P :=
    hmp.integrable_comp_of_integrable hf1
  have hf2' : ∫ p : ℕ × (ℕ → M), ((p.1 : ℝ) + 1) ^ 4 ∂P ≤ 600 * R ^ 4 := by
    have h1 := integral_map (μ := P) measurable_fst.aemeasurable
      (f := fun n : ℕ => ((n : ℝ) + 1) ^ 4) (measurable_of_countable _).aestronglyMeasurable
    rw [hmp.map_eq] at h1
    rw [← h1]; exact hf2
  have hgm : AEStronglyMeasurable g P := hid.aemeasurable_snd.aestronglyMeasurable
  have hgi : Integrable g P := by
    refine (hf1'.const_mul K).mono' hgm (Filter.Eventually.of_forall fun p => ?_)
    refine (hgb p).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact pow_le_pow_right₀ (by have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _; linarith) (by norm_num)
  have hsq : ∀ p, (g p - a) ^ 2 ≤ 2 * K ^ 2 * ((p.1 : ℝ) + 1) ^ 4 + 72 * K ^ 2 * R ^ 4 := by
    intro p
    have h1 : g p ^ 2 ≤ (K * ((p.1 : ℝ) + 1) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb p) 2
    have h2 : a ^ 2 ≤ (6 * K * R ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    nlinarith [sq_nonneg (g p + a)]
  have hmean : |∫ p, g p ∂P - a| ≤ 4 * h * L + 1 := by
    have hq0 : 0 < q := by linarith
    have hpt : ∀ p, |g p - a| ≤ 4 * h * L + 1 / (2 * q) * (2 * K ^ 2 * ((p.1 : ℝ) + 1) ^ 4 +
        72 * K ^ 2 * R ^ 4) + q / 2 * (A₁ ∪ A₂).indicator 1 p := by
      intro p
      have h3 : 0 ≤ 1 / (2 * q) * (2 * K ^ 2 * ((p.1 : ℝ) + 1) ^ 4 + 72 * K ^ 2 * R ^ 4) := by
        positivity
      by_cases hp : p ∈ A₁ ∪ A₂
      · rw [indicator_of_mem hp, Pi.one_apply]
        have h1 : |g p - a| ≤ 1 / (2 * q) * (g p - a) ^ 2 + q / 2 := by
          rw [← sq_abs (g p - a)]
          have : 1 / (2 * q) * |g p - a| ^ 2 + q / 2 - |g p - a| = (|g p - a| - q) ^ 2 / (2 * q) := by
            field_simp; ring
          have h9 : 0 ≤ (|g p - a| - q) ^ 2 / (2 * q) := by positivity
          linarith
        have h2 := mul_le_mul_of_nonneg_left (hsq p) (by positivity : 0 ≤ 1 / (2 * q))
        have h4 : 0 ≤ 4 * h * L := by positivity
        linarith
      · rw [indicator_of_notMem hp]
        have := hgood p hp
        linarith
    have hi1 : Integrable (fun p : ℕ × (ℕ → M) => 1 / (2 * q) * (2 * K ^ 2 * ((p.1 : ℝ) + 1) ^ 4 +
        72 * K ^ 2 * R ^ 4)) P := ((hf1'.const_mul _).add (integrable_const _)).const_mul _
    have hi2 : Integrable (fun p => q / 2 * (A₁ ∪ A₂).indicator (1 : ℕ × (ℕ → M) → ℝ) p) P :=
      ((integrable_const (1 : ℝ)).indicator (hA1.union hA2)).const_mul _
    have hI2 : ∫ p, (A₁ ∪ A₂).indicator (1 : ℕ × (ℕ → M) → ℝ) p ∂P = P.real (A₁ ∪ A₂) :=
      integral_indicator_one (hA1.union hA2)
    calc |∫ p, g p ∂P - a| = |∫ p, (g p - a) ∂P| := by
          rw [integral_sub hgi (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ ∫ p, |g p - a| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ p, (4 * h * L + 1 / (2 * q) * (2 * K ^ 2 * ((p.1 : ℝ) + 1) ^ 4 +
            72 * K ^ 2 * R ^ 4) + q / 2 * (A₁ ∪ A₂).indicator 1 p) ∂P :=
          integral_mono (hgi.sub (integrable_const _)).abs
            (((integrable_const _).add hi1).add hi2) hpt
      _ = 4 * h * L + 1 / (2 * q) * (2 * K ^ 2 * ∫ p : ℕ × (ℕ → M), ((p.1 : ℝ) + 1) ^ 4 ∂P +
            72 * K ^ 2 * R ^ 4) + q / 2 * P.real (A₁ ∪ A₂) := by
          have hi0 : Integrable (fun p : ℕ × (ℕ → M) => 4 * h * L + 1 / (2 * q) *
              (2 * K ^ 2 * ((p.1 : ℝ) + 1) ^ 4 + 72 * K ^ 2 * R ^ 4)) P := (integrable_const _).add hi1
          rw [integral_add hi0 hi2, integral_add (integrable_const _) hi1,
            integral_const_mul, integral_const_mul _ (fun p => (A₁ ∪ A₂).indicator (1 : ℕ × (ℕ → M) → ℝ) p),
            hI2, integral_const, probReal_univ, one_smul, integral_const_mul (1 / (2 * q)), integral_add (hf1'.const_mul _)
            (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ 4 * h * L + 1 / (2 * q) * q + 1 / 2 := by
          have h1 : 2 * K ^ 2 * ∫ p : ℕ × (ℕ → M), ((p.1 : ℝ) + 1) ^ 4 ∂P + 72 * K ^ 2 * R ^ 4 ≤ q := by
            have := mul_le_mul_of_nonneg_left hf2' (by positivity : 0 ≤ 2 * K ^ 2)
            have h5 : 0 ≤ K ^ 2 * R ^ 4 := by positivity
            rw [hqdef]; nlinarith
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * q))
          have h3 : q / 2 * P.real (A₁ ∪ A₂) ≤ q / 2 * (4 * e) :=
            mul_le_mul_of_nonneg_left hPA (by positivity)
          linarith
      _ = _ := by field_simp; ring
  refine ⟨hgi, (measureReal_mono (s₂ := A₁ ∪ A₂) fun p hp => ?_).trans hPA⟩
  by_contra hc
  have h1 := hgood p hc
  have h2 : 10 * h * L ≤ |g p - ∫ q, g q ∂P| := hp
  have h3 : |g p - ∫ q, g q ∂P| ≤ |g p - a| + |∫ q, g q ∂P - a| := by
    rw [abs_sub_comm (∫ q, g q ∂P)]; exact abs_sub_le _ _ _
  have h4 : 1 ≤ h * L := one_le_mul_of_one_le_of_one_le hh hL
  linarith

end UniverseBirth
