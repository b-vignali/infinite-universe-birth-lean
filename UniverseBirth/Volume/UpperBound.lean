/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.Tiling

/-!
# Upper bound for one cube

The labelings of the points of a Poisson process in a region `Q`, between two bounds: the mean of the
logarithm of their volume is bounded by means of boxes at rest. The bounds are averaged over
the positions of the boxes and over a reflection of space.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

section General

variable {M N : Type*} [PartialOrder M] [PartialOrder N] {m : ℕ}

/-- Composition with a monotone map. -/
def Bounds.comp (b : Bounds M m) (f : N → M) (hf : Monotone f) : Bounds N m where
  lo := b.lo ∘ f
  hi := b.hi ∘ f
  lo_mono := b.lo_mono.comp hf
  hi_mono := b.hi_mono.comp hf
  lt x := b.lt (f x)
  le x := b.le (f x)

lemma Bounds.logVol_comp (b : Bounds M m) (e : N ↪o M) (S : Set N) :
    (b.comp e e.monotone).logVol S = b.logVol (e '' S) := by
  refine congrArg Real.log (Zb_congr (⟨Equiv.Set.image e S e.injective, by
    intro y z; exact e.le_iff_le⟩ : S ≃o ↥(e '' S)) (fun x => rfl) fun x => rfl)

/-- **Forgetting the relations**, logarithmic form, for finitely many disjoint sets. -/
lemma Bounds.logVol_le_sum (b : Bounds M m) {ι : Type*} (s : Finset ι) (B : ι → Set M)
    (hB : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (B j) (B k)) {S : Set M} (hS : S.Finite) :
    b.logVol S ≤ ∑ k ∈ s, b.logVol (S ∩ B k) := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty => simpa using b.logVol_nonpos hS
  | @insert j s hj ih =>
    have h2 : b.logVol S ≤ b.logVol (S ∩ B j) + b.logVol (S \ B j) := by
      have h := Zb_le_prod_classes hS (fun x => decide (x ∈ B j)) (fun x => (b.lo x : ℝ) / m)
        (fun x => (b.hi x : ℝ) / m)
      rw [Fintype.prod_bool] at h
      have e1 : S ∩ (fun x => decide (x ∈ B j)) ⁻¹' {true} = S ∩ B j := by ext x; simp
      have e2 : S ∩ (fun x => decide (x ∈ B j)) ⁻¹' {false} = S \ B j := by ext x; simp
      rw [e1, e2] at h
      have p1 := b.vol_pos (hS.subset (inter_subset_left (t := B j)))
      have p2 := b.vol_pos (hS.subset (sdiff_subset (t := B j)))
      refine (Real.log_le_log (b.vol_pos hS) h).trans_eq ?_
      exact Real.log_mul p1.ne' p2.ne'
    rw [Finset.sum_insert hj]
    refine h2.trans (add_le_add_right ?_ _)
    refine (ih (fun i hi k hk => hB i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk))
      (hS.subset sdiff_subset)).trans_eq (Finset.sum_congr rfl fun k hk => ?_)
    congr 1
    ext x
    have hd := hB j (Finset.mem_insert_self _ _) k (Finset.mem_insert_of_mem hk)
      (fun h => hj (h ▸ hk))
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun h => disjoint_left.1 hd h h3⟩, h3⟩

lemma Bounds.abs_logVol_le (b : Bounds M m) {S : Set M} (hS : S.Finite) :
    |b.logVol S| ≤ m * (S.ncard : ℝ) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [Bounds.logVol, b.vol_empty]
  · have hm := b.m_pos x
    have hn : 0 < S.ncard := (ncard_pos hS).2 ⟨x, hx⟩
    have h := b.logVol_union (S := ∅) finite_empty hS (R := S.ncard) (by rw [empty_union]) hm
    rw [empty_union, show b.logVol ∅ = 0 by simp [Bounds.logVol, b.vol_empty]] at h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < S.ncard := by exact_mod_cast hn
    have h2 : Real.log (m * S.ncard) ≤ m * S.ncard :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [abs_of_nonpos (b.logVol_nonpos hS)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hn'.le]

/-- **Average of the bounds** against a probability measure (Brunn–Minkowski and Jensen). -/
theorem integral_log_Zb_le {N : Type*} [MeasurableSpace N] (ν : Measure N) [IsProbabilityMeasure ν]
    {S : Set M} (hS : S.Finite) {lo hi : N → M → ℕ} (hl : ∀ x, Measurable fun w => lo w x)
    (hh : ∀ x, Measurable fun w => hi w x) (hlm : ∀ w x, lo w x ≤ m) (hhm : ∀ w x, hi w x ≤ m)
    (hpos : ∀ w, 0 < Zb S (fun x => (lo w x : ℝ) / m) (fun x => (hi w x : ℝ) / m)) :
    ∫ w, Real.log (Zb S (fun x => (lo w x : ℝ) / m) (fun x => (hi w x : ℝ) / m)) ∂ν ≤
      Real.log (Zb S (fun x => ∫ w, (lo w x : ℝ) / m ∂ν) (fun x => ∫ w, (hi w x : ℝ) / m ∂ν)) ∧
    0 < Zb S (fun x => ∫ w, (lo w x : ℝ) / m ∂ν) (fun x => ∫ w, (hi w x : ℝ) / m ∂ν) := by
  classical
  have := hS.fintype
  let V := S → Fin (m + 1) × Fin (m + 1)
  let c : N → V := fun w x => (⟨lo w x, Nat.lt_succ_of_le (hlm w x)⟩,
    ⟨hi w x, Nat.lt_succ_of_le (hhm w x)⟩)
  have hc : Measurable c := Measurable.of_eval fun x => by
    refine Measurable.prodMk ?_ ?_
    · refine measurable_to_countable' fun j => ?_
      have : (fun w => (⟨lo w x, Nat.lt_succ_of_le (hlm w x)⟩ : Fin (m + 1))) ⁻¹' {j} =
          (fun w => lo w x) ⁻¹' {(j : ℕ)} := by ext w; simp [Fin.ext_iff]
      rw [this]; exact hl x (measurableSet_singleton _)
    · refine measurable_to_countable' fun j => ?_
      have : (fun w => (⟨hi w x, Nat.lt_succ_of_le (hhm w x)⟩ : Fin (m + 1))) ⁻¹' {j} =
          (fun w => hi w x) ⁻¹' {(j : ℕ)} := by ext w; simp [Fin.ext_iff]
      rw [this]; exact hh x (measurableSet_singleton _)
  let l : V → M → ℝ := fun v x => if h : x ∈ S then ((v ⟨x, h⟩).1 : ℕ) / (m : ℝ) else 0
  let u : V → M → ℝ := fun v x => if h : x ∈ S then ((v ⟨x, h⟩).2 : ℕ) / (m : ℝ) else 0
  have hlc : ∀ w, ∀ x ∈ S, l (c w) x = (lo w x : ℝ) / m := fun w x hx => dite_eq_left hx
  have huc : ∀ w, ∀ x ∈ S, u (c w) x = (hi w x : ℝ) / m := fun w x hx => dite_eq_left hx
  have : IsProbabilityMeasure (ν.map c) := isProb_map hc.aemeasurable
  let q : V → ℝ := fun v => (ν.map c).real {v}
  have key : ∀ f : V → ℝ, ∫ w, f (c w) ∂ν = ∑ v ∈ Finset.univ.filter (fun v => q v ≠ 0), q v * f v := by
    intro f
    rw [← integral_map (f := f) hc.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
      integral_fintype .of_finite, Finset.sum_filter_of_ne]
    · rfl
    · intro v _ h h0; exact h (by rw [h0, zero_mul])
  have hq0 : ∀ v, q v ≠ 0 → ∃ w, c w = v := by
    intro v hv
    by_contra hne
    push Not at hne
    refine hv ?_
    have : c ⁻¹' {v} = ∅ := eq_empty_of_forall_notMem fun w hw => hne w hw
    change ((ν.map c) {v}).toReal = 0
    rw [Measure.map_apply hc (measurableSet_singleton v), this, measure_empty, ENNReal.toReal_zero]
  have h1 : ∑ v ∈ Finset.univ.filter (fun v => q v ≠ 0), q v = 1 := by
    have := key fun _ => 1
    simpa using this.symm
  have hZ : ∀ w, Zb S (fun x => (lo w x : ℝ) / m) (fun x => (hi w x : ℝ) / m) =
      Zb S (l (c w)) (u (c w)) := fun w =>
    Zb_congr_bounds (fun x hx => (hlc w x hx).symm) fun x hx => (huc w x hx).symm
  have hp : ∀ v ∈ Finset.univ.filter (fun v => q v ≠ 0), 0 < Zb S (l v) (u v) := fun v hv => by
    obtain ⟨w, rfl⟩ := hq0 v (Finset.mem_filter.1 hv).2
    rw [← hZ]; exact hpos w
  have h2 := sum_log_Zb_le hS (Finset.univ.filter fun v => q v ≠ 0) (w := q) (l := l) (s := u)
    (fun v _ => measureReal_nonneg) h1 hp
  have h3 : 0 < Zb S (∑ v ∈ Finset.univ.filter (fun v => q v ≠ 0), q v • l v)
      (∑ v ∈ Finset.univ.filter (fun v => q v ≠ 0), q v • u v) := by
    have := (concaveOn_log_Zb hS).1.sum_mem (t := Finset.univ.filter fun v => q v ≠ 0) (w := q)
      (z := fun v => (l v, u v)) (fun v _ => measureReal_nonneg) h1 hp
    simp only [Prod.smul_mk] at this
    have h4 : 0 < Zb S (∑ v ∈ Finset.univ.filter (fun v => q v ≠ 0), (q v • l v, q v • u v)).1
      (∑ v ∈ Finset.univ.filter (fun v => q v ≠ 0), (q v • l v, q v • u v)).2 := this
    rwa [Prod.fst_sum, Prod.snd_sum] at h4
  rw [← key fun v => Real.log (Zb S (l v) (u v))] at h2
  have h5 : Zb S (∑ v ∈ Finset.univ.filter (fun v => q v ≠ 0), q v • l v)
      (∑ v ∈ Finset.univ.filter (fun v => q v ≠ 0), q v • u v) =
      Zb S (fun x => ∫ w, (lo w x : ℝ) / m ∂ν) (fun x => ∫ w, (hi w x : ℝ) / m ∂ν) := by
    refine Zb_congr_bounds (fun x hx => ?_) fun x hx => ?_
    · rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← key fun v => l v x]
      simp only [hlc _ x hx]
    · rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← key fun v => u v x]
      simp only [huc _ x hx]
  rw [h5] at h2 h3
  exact ⟨by simpa only [hZ] using h2, h3⟩

end General

section Integrable

variable {M : Type*} [MeasurableSpace M] [StandardBorelSpace M] [PartialOrder M] {m : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : Measure M}
  {X : Ω → Set M}

lemma Bounds.integrable_logVol (b : Bounds M m) (hF : LawF b.logVol)
    (hX : IsPoissonProcess μ Pr X) {B : Set M} (hB : MeasurableSet B) (hf : μ B < ∞) :
    Integrable (fun ω => b.logVol (X ω ∩ B)) Pr := by
  have h1 := (identDistrib_law' hX hX hB hf (fun _ _ _ => rfl) hF).aemeasurable_fst
  refine ((integrable_ncard_sq hX hB hf).const_mul (m : ℝ)).mono' h1.aestronglyMeasurable ?_
  filter_upwards [hX.ae_finite hB hf] with ω hω
  exact b.abs_logVol_le hω

end Integrable

end UniverseBirth
