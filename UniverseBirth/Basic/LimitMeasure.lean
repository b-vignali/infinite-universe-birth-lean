/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.InitialSegments
public import UniverseBirth.Basic.Statements

/-!
# Limits of uniform linear extensions

* `exists_measure_of_words`: Lemma 2.2 (1), a consistent family of probabilities of initial segments
  gives the law of a random sequence.
* `exists_limit`: if the uniform linear extensions of finite down-sets `D n`, which exhaust `P`, do not
  lose mass at infinity, some limit of them is an order-invariant measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace UniverseBirth

open Classical

lemma tsum_le_of_sums {ι : Type*} {f : ι → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ s : Finset ι, ∑ i ∈ s, f i ≤ c) :
    ∑' i, f i ≤ c := by
  rw [ENNReal.tsum_eq_iSup_sum]; exact iSup_le h

section words
variable {P : Type*} [Countable P] [MeasurableSpace P] [DiscreteMeasurableSpace P]

/-- The measure on words of length `k` with masses `f`. -/
noncomputable def wordMeasure {k : ℕ} (f : (Fin k → P) → ℝ≥0∞) : Measure (Fin k → P) :=
  Measure.sum fun w => f w • Measure.dirac w

lemma wordMeasure_apply {k : ℕ} (f : (Fin k → P) → ℝ≥0∞) (s : Set (Fin k → P)) :
    wordMeasure f s = ∑' w, f w * s.indicator 1 w := by
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  rw [wordMeasure, Measure.sum_apply _ hs]
  simp [Measure.dirac_apply' _ hs]

lemma wordMeasure_singleton {k : ℕ} (f : (Fin k → P) → ℝ≥0∞) (w : Fin k → P) :
    wordMeasure f {w} = f w := by
  rw [wordMeasure_apply, tsum_eq_single w]
  · simp
  · intro v hv; simp [hv]

omit [Countable P] [MeasurableSpace P] [DiscreteMeasurableSpace P] in
lemma tsum_snoc {k : ℕ} (g : (Fin (k + 1) → P) → ℝ≥0∞) :
    ∑' w, g w = ∑' u : Fin k → P, ∑' z : P, g (Fin.snoc u z) := by
  rw [← tsum_prod, ← (Fin.snocEquiv fun _ : Fin (k + 1) => P).tsum_eq,
    ← (Equiv.prodComm _ _).tsum_eq]
  rfl

lemma map_init_wordMeasure {k : ℕ} {f : (Fin k → P) → ℝ≥0∞} {f' : (Fin (k + 1) → P) → ℝ≥0∞}
    (h : ∀ u, ∑' z, f' (Fin.snoc u z) = f u) :
    (wordMeasure f').map (fun w i => w (Fin.castSucc i)) = wordMeasure f := by
  refine Measure.ext_of_singleton fun u => ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton u), wordMeasure_apply,
    wordMeasure_singleton, tsum_snoc, tsum_eq_single u]
  · rw [← h u]
    refine tsum_congr fun z => ?_
    simp
  · intro v hv
    simp [hv]

/-- **Lemma 2.2 (1).** Consistent probabilities of initial segments come from a random sequence. -/
theorem exists_measure_of_words (f : ∀ k, (Fin k → P) → ℝ≥0∞) (h0 : ∀ u, f 0 u = 1)
    (hs : ∀ k u, ∑' z, f (k + 1) (Fin.snoc u z) = f k u) :
    ∃ μ : Measure (ℕ → P), IsProbabilityMeasure μ ∧
      ∀ k (w : Fin k → P), μ {x | ∀ i : Fin k, x i = w i} = f k w := by
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have : BorelSpace P := ⟨by
    ext s; exact ⟨fun _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s),
      fun _ => .of_discrete⟩⟩
  have hp : ∀ k, IsProbabilityMeasure (wordMeasure (f k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_⟩
      rw [wordMeasure_apply, tsum_eq_single (default : Fin 0 → P)
        (fun v hv => absurd (Subsingleton.elim v _) hv)]
      simp [h0]
    | succ k ih =>
      rw [← map_init_wordMeasure (hs k)] at ih
      refine ⟨?_⟩
      have := ih.measure_univ
      rwa [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ] at this
  let e : ∀ n : ℕ, (Fin (n + 1) → P) → (Finset.Iic n → P) := fun n w i =>
    w ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.1 i.2)⟩
  have he : ∀ n, Measurable (e n) := fun n => by fun_prop
  let ν : ∀ n : ℕ, Measure (Finset.Iic n → P) := fun n => (wordMeasure (f (n + 1))).map (e n)
  have hν : ∀ n, IsProbabilityMeasure (ν n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (he n).aemeasurable).2 (hp _)
  have hstep : ∀ a b : ℕ, ∀ hab : a ≤ b,
      (ν b).map (Preorder.frestrictLe₂ (π := fun _ => P) hab) = ν a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      have : (Preorder.frestrictLe₂ (π := fun _ => P) le_rfl : (Finset.Iic a → P) → _) = id := rfl
      rw [this, Measure.map_id]
    | succ b hab ih =>
      rw [← ih]
      simp only [ν]
      rw [Measure.map_map (by fun_prop) (he _), Measure.map_map (by fun_prop) (he _),
        ← map_init_wordMeasure (hs (b + 1)), Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
  have hproj := isProjectiveMeasureFamily_inducedFamily (X := fun _ => P) ν hstep
  have : ∀ I, IsProbabilityMeasure (inducedFamily (X := fun _ => P) ν I) := fun I => inferInstance
  refine ⟨projectiveLimit _ hproj, inferInstance, fun k w => ?_⟩
  have hlim := isProjectiveLimit_projectiveLimit hproj
  set μ := projectiveLimit _ hproj
  have hμ : IsProbabilityMeasure μ := inferInstance
  have key : ∀ k (w : Fin (k + 1) → P), μ {x | ∀ i : Fin (k + 1), x i = w i} = f (k + 1) w := by
    intro k w
    have h1 := hlim (Finset.Iic k)
    rw [inducedFamily_Iic] at h1
    have h2 : {x : ℕ → P | ∀ i : Fin (k + 1), x i = w i}
        = (Finset.Iic k).restrict (π := fun _ => P) ⁻¹' ({e k w} : Set (Finset.Iic k → P)) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff]
      constructor
      · rintro h ⟨i, hi⟩
        exact h ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.1 hi)⟩
      · intro h i
        exact h ⟨i, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩
    have h3 : e k ⁻¹' {e k w} = {w} := by
      ext v
      simp only [mem_preimage, mem_singleton_iff]
      refine ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
      exact congrFun h ⟨i, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩
    rw [h2, ← Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _), h1,
      Measure.map_apply (he k) (measurableSet_singleton _), h3, wordMeasure_singleton]
  cases k with
  | zero =>
    rw [h0]
    rw [← hμ.measure_univ]
    congr 1
    exact eq_univ_of_forall fun x i => i.elim0
  | succ k => exact key k w

end words

section limit
variable {P : Type*} [PartialOrder P] [Countable P] [MeasurableSpace P] [DiscreteMeasurableSpace P]

/-- No mass is lost at infinity in the uniform linear extensions of the sets `D n`. -/
def Tight (D : ℕ → Finset P) : Prop :=
  ∀ k, ∀ ε : ℝ, 0 < ε → ∃ W : Finset (Fin k → P),
    ∀ᶠ n in atTop, 1 - ε ≤ ∑ u ∈ W, wordProb (D n) u

/-- A limit of uniform linear extensions of finite down-sets which exhaust `P` is an order-invariant
measure, if no mass is lost. The limit is taken along an ultrafilter. -/
theorem exists_limit [Infinite P] {D : ℕ → Finset P} (hD : ∀ n, IsLowerSet (D n : Set P))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ D n) (ht : Tight D) :
    ∃ μ : Measure (ℕ → P), IsOrderInvariant μ ∧ ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∀ k (w : Fin k → P), Tendsto (fun n => wordProb (D n) w) U
        (𝓝 (μ.real {x | ∀ i : Fin k, x i = w i})) := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hle1 : ∀ n k (w : Fin k → P), wordProb (D n) w ≤ 1 := fun n k w => by
    simpa using sum_wordProb_le (D n) {w}
  have hg : ∀ k (w : Fin k → P), ∃ g : ℝ, Tendsto (fun n => wordProb (D n) w) U (𝓝 g) := by
    intro k w
    obtain ⟨g, -, hg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
      (U.map fun n => wordProb (D n) w) (by
        rw [le_principal_iff]
        exact Filter.mem_map.2 (univ_mem' fun n => ⟨wordProb_nonneg _ _, hle1 n k w⟩))
    exact ⟨g, hg⟩
  choose g hg using hg
  have hg0 : ∀ k w, 0 ≤ g k w := fun k w => ge_of_tendsto' (hg k w) fun n => wordProb_nonneg _ _
  -- the cardinals tend to infinity
  have hcard : ∀ N : ℕ, ∀ᶠ n in atTop, N ≤ (D n).card := by
    intro N
    obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq P N
    have : ∀ᶠ n in atTop, ∀ x ∈ S, x ∈ D n := (Finset.eventually_all S).2 fun x _ => hex x
    filter_upwards [this] with n hn
    exact hS ▸ Finset.card_le_card hn
  have hcinf : Tendsto (fun n => ((D n).card : ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_atTop.2 hcard).mono_left hU)
  -- total mass one
  have htot : ∀ k, ∑' w : Fin k → P, ENNReal.ofReal (g k w) = 1 := by
    intro k
    refine le_antisymm ?_ ?_
    · refine tsum_le_of_sums fun W => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => hg0 k w, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (le_of_tendsto' (tendsto_finsetSum W fun w _ => hg k w) fun n => sum_wordProb_le _ _)
    · refine le_of_forall_lt fun c hc => ?_
      obtain ⟨c', hc1, hc2⟩ := exists_between hc
      have hct : c' ≠ ∞ := (hc2.trans ENNReal.one_lt_top).ne
      have hc3 : c'.toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal hct ENNReal.one_ne_top).2 hc2
      obtain ⟨W, hW⟩ := ht k (1 - c'.toReal) (by linarith)
      have h1 : c'.toReal ≤ ∑ w ∈ W, g k w := by
        refine ge_of_tendsto (tendsto_finsetSum W fun w _ => hg k w) ?_
        filter_upwards [hU hW] with n hn
        linarith
      refine hc1.trans_le ((?_ : c' ≤ _).trans (sum_le_tsum W))
      rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => hg0 k w, ← ENNReal.ofReal_toReal hct]
      exact ENNReal.ofReal_le_ofReal h1
  -- consistency
  have hle : ∀ k (u : Fin k → P),
      ∑' z, ENNReal.ofReal (g (k + 1) (Fin.snoc u z)) ≤ ENNReal.ofReal (g k u) := by
    intro k u
    refine tsum_le_of_sums fun F => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => hg0 _ _]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Tendsto (fun n => (1 - (((∅ : Finset P).card : ℝ) - k) / (D n).card)
        * wordProb (D n) u) U (𝓝 ((1 - 0) * g k u)) :=
      ((tendsto_const_nhds.div_atTop hcinf).const_sub 1).mul (hg k u)
    rw [sub_zero, one_mul] at h1
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum F fun z _ => hg (k + 1) (Fin.snoc u z)) h1 ?_
    filter_upwards [hU (hcard (k + 1))] with n hn
    exact sum_snoc_le ⟨Finset.empty_subset _, by simp⟩ u hn F (Finset.disjoint_empty_right _)
  have hcons : ∀ k (u : Fin k → P),
      ∑' z, ENNReal.ofReal (g (k + 1) (Fin.snoc u z)) = ENNReal.ofReal (g k u) := by
    intro k
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ := hcon
    have h1 : ∑' u : Fin k → P, ∑' z, ENNReal.ofReal (g (k + 1) (Fin.snoc u z)) = 1 := by
      rw [← tsum_snoc fun w => ENNReal.ofReal (g (k + 1) w), htot]
    have := ENNReal.tsum_lt_tsum (by rw [h1]; exact ENNReal.one_ne_top) (hle k)
      ((hle k u).lt_of_ne hu)
    rw [h1, htot] at this
    exact lt_irrefl _ this
  have hzero : ∀ u, ENNReal.ofReal (g 0 u) = 1 := by
    intro u
    rw [← htot 0, tsum_eq_single u (fun v hv => absurd (Subsingleton.elim v _) hv)]
  obtain ⟨μ, hμ, hμw⟩ := exists_measure_of_words (fun k w => ENNReal.ofReal (g k w)) hzero hcons
  have hreal : ∀ k (w : Fin k → P), μ.real {x | ∀ i : Fin k, x i = w i} = g k w := fun k w => by
    rw [measureReal_def, hμw, ENNReal.toReal_ofReal (hg0 k w)]
  refine ⟨μ, ?_, U, hU, fun k w => by rw [hreal]; exact hg k w⟩
  -- words of positive probability
  have hpos : ∀ k (w : Fin k → P), g k w ≠ 0 →
      w ∈ LinExt k (Finset.univ.image w) ∧ IsLowerSet (Finset.univ.image w : Set P) := by
    intro k w hw
    obtain ⟨n, hn⟩ : ∃ n, wordProb (D n) w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hw (tendsto_nhds_unique (hg k w) (by simp [hcon]))
    obtain ⟨h1, h2⟩ := mem_of_wordProb_ne hn
    exact ⟨h1, fun x y hyx hx => h2.2 x hx y (hD n hyx (h2.1 hx)) hyx⟩
  have hae : ∀ᵐ x ∂μ, ∀ k, g k (fun i : Fin k => x i) ≠ 0 := by
    refine ae_all_iff.2 fun k => ?_
    have h1 : ∀ w : Fin k → P, ∀ᵐ x ∂μ, g k w = 0 → ¬ ∀ i : Fin k, x i = w i := by
      intro w
      by_cases h : g k w = 0
      · have h2 : μ {x | ∀ i : Fin k, x i = w i} = 0 := by rw [hμw, h, ENNReal.ofReal_zero]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with x hx _
        exact hx
      · exact Eventually.of_forall fun x h' => absurd h' h
    filter_upwards [ae_all_iff.2 h1] with x hx h
    exact hx _ h fun _ => rfl
  have hrange : ∀ k (x : ℕ → P), Xi k x = (Finset.univ.image fun i : Fin k => x i : Finset P) :=
    fun k x => by rw [Xi_eq_range]; simp
  have hlow : ∀ᵐ x ∂μ, ∀ k, IsLowerSet (Xi k x) := by
    filter_upwards [hae] with x hx k
    rw [hrange]; exact (hpos k _ (hx k)).2
  have hdist : ∀ᵐ x ∂μ, Function.Injective x := by
    filter_upwards [hae] with x hx a b hab
    have := (hpos (max a b + 1) _ (hx _)).1.1
      (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) hab
    simpa using this
  refine ⟨hμ, hdist, hlow, ?_⟩
  intro k S hS w hw
  -- `S` is a down-set
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : ℕ → P, Xi k x = (S : Set P) ∧ Function.Injective x ∧
      ∀ k, IsLowerSet (Xi k x) := by
    have hf : ∃ᵐ x ∂μ, Xi k x = (S : Set P) := fun hn => hS (by
      have := ae_iff.1 hn
      simpa using this)
    obtain ⟨x, a, b, c⟩ := (hf.and_eventually (hdist.and hlow)).exists
    exact ⟨x, a, b, c⟩
  have hSl : IsLowerSet (S : Set P) := hx1 ▸ hx3 k
  -- all words of `S` have the same probability
  have hsame : ∀ v ∈ LinExt k S, g k v = g k w := by
    intro v hv
    refine tendsto_nhds_unique_of_eventuallyEq (hg k v) (hg k w) ?_
    have : ∀ᶠ n in atTop, ∀ x ∈ S, x ∈ D n := (Finset.eventually_all S).2 fun x _ => hex x
    filter_upwards [hU this] with n hn
    have hr := relLower_of_isLowerSet hn hSl
    rw [wordProb_of_mem hr hv, wordProb_of_mem hr hw]
  have hfin := LinExt_finite k S
  have hXi : μ {x | Xi k x = S} = (LinExt k S).ncard * ENNReal.ofReal (g k w) := by
    have e : ({x | Xi k x = S} : Set (ℕ → P))
        =ᵐ[μ] ⋃ v ∈ hfin.toFinset, {x | ∀ i : Fin k, x i = v i} := by
      filter_upwards [hdist, hlow] with x h1 h2
      constructor
      · intro h
        exact mem_iUnion₂.2 ⟨fun i => x i, hfin.mem_toFinset.2 (prefix_mem h1 h2 h), fun _ => rfl⟩
      · intro h
        obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
        have hv' := (hfin.mem_toFinset.1 hv).2.1
        change Xi k x = S
        rw [Xi_eq_range, ← hv']
        congr 1
        funext i; exact h i
    rw [measure_congr e, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl fun v hv => by
        rw [hμw, hsame v (hfin.mem_toFinset.1 hv)], Finset.sum_const, nsmul_eq_mul,
        Set.ncard_eq_toFinset_card _ hfin]
    · intro v _ v' _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x a b
      exact hne (funext fun i => (a i).symm.trans (b i))
    · exact fun v _ => measurableSet_prefix v
  have hinter : ({x | Xi k x = S} ∩ {x | ∀ i : Fin k, x i = w i} : Set (ℕ → P))
      = {x | ∀ i : Fin k, x i = w i} := by
    refine inter_eq_right.2 fun x hx => ?_
    change Xi k x = S
    rw [Xi_eq_range, ← hw.2.1]
    congr 1
    funext i; exact hx i
  rw [ProbabilityTheory.cond_apply (measurableSet_Xi k S), hinter, hμw, hXi]
  rw [hXi] at hS
  have h2 : ENNReal.ofReal (g k w) ≠ 0 := fun h => hS (by rw [h, mul_zero])
  rw [ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr h2), mul_assoc,
    ENNReal.inv_mul_cancel h2 ENNReal.ofReal_ne_top, mul_one]

end limit

end UniverseBirth
