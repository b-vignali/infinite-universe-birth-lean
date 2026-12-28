/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Poisson

/-!
# The points of a Poisson process in a set of finite measure, as random variables

The points of `X ∩ B` are listed in increasing order of a measurable embedding of the space into
`ℝ`. A function of finite sets that is measurable as a function of a list of points then gives a
random variable, and its law depends only on the intensity: two Poisson processes whose
intensities correspond under a map `Φ` give the same expectation. This is the form in which the
article uses "the image is again a Poisson process".
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

local instance : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩

lemma encard_biUnion {ι M : Type*} (J : Finset ι) (f : ι → Set M)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ J, f i).encard = ∑ i ∈ J, (f i).encard := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, encard_union_eq, ih]
    · exact fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    · refine Set.disjoint_iUnion₂_right.2 fun i hi => hd a (Finset.mem_insert_self _ _) i
        (Finset.mem_insert_of_mem hi) fun h => ha (h ▸ hi)

/-- The number of points at most `t`, for rational `t`. -/
noncomputable def cdfCount (S : Set ℝ) (t : ℝ) : ℕ∞ := (S ∩ Iic t).encard

/-- The point of rank `k`, read from the counts at rational levels. -/
noncomputable def rankPoint (c : ℝ → ℕ∞) (k : ℕ) : EReal :=
  ⨅ q : ℚ, if (k : ℕ∞) < c q then ((q : ℝ) : EReal) else ⊤

lemma measurable_rankPoint (k : ℕ) : Measurable fun c : ℝ → ℕ∞ => rankPoint c k := by
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  have h : MeasurableSet (Ioi (k : ℕ∞)) := MeasurableSet.of_discrete
  have h2 : Measurable fun c : ℝ → ℕ∞ => c q := measurable_pi_apply _
  exact h2 h

/-- The increasing enumeration of a finite set is read by `rankPoint`. -/
lemma rankPoint_eq {S : Set ℝ} {n : ℕ} (f : Fin n → ℝ) (hf : StrictMono f) (hS : range f = S)
    (k : Fin n) : rankPoint (cdfCount S) k = (f k : EReal) := by
  subst hS
  have hcard : ∀ t : ℝ, (range f ∩ Iic t).encard = ((Finset.univ.filter fun i => f i ≤ t).card : ℕ∞) := by
    intro t
    have h1 : range f ∩ Iic t = f '' {i | f i ≤ t} := by
      ext y; constructor
      · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
      · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
    rw [h1, hf.injective.encard_image, ← encard_coe_eq_coe_finsetCard]
    congr 1; ext i; simp
  have hiff : ∀ t : ℝ, ((k : ℕ) : ℕ∞) < cdfCount (range f) t ↔ f k ≤ t := by
    intro t
    rw [cdfCount, hcard, Nat.cast_lt]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have h2 : (Finset.univ.filter fun i => f i ≤ t) ⊆ Finset.Iio k := fun i hi =>
        Finset.mem_Iio.2 (hf.lt_iff_lt.1 ((Finset.mem_filter.1 hi).2.trans_lt hc))
      have := Finset.card_le_card h2
      rw [Fin.card_Iio] at this
      omega
    · intro h
      have h2 : Finset.Iic k ⊆ Finset.univ.filter fun i => f i ≤ t := fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hf.monotone (Finset.mem_Iic.1 hi)).trans h⟩
      have := Finset.card_le_card h2
      rw [Fin.card_Iic] at this
      omega
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  · refine le_of_forall_gt fun b hb => ?_
    obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hb
    refine (iInf_le _ q).trans_lt ?_
    rw [ite_eq_left ((hiff q).2 (by exact_mod_cast h1.le))]
    exact h2
  · split_ifs with h
    · exact_mod_cast (hiff q).1 h
    · exact le_top

section

variable {M : Type*} [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}

/-- The counts of `X ∩ B` along the embedding `e`. -/
noncomputable def counts (e : M → ℝ) (B : Set M) (S : Set M) : ℝ → ℕ∞ :=
  fun t => (S ∩ (B ∩ e ⁻¹' Iic t)).encard

/-- A function of finite sets, read from the counts. -/
noncomputable def readOff (r : ℝ → M) (F : Set M → ℝ) (c : ℝ → ℕ∞) : ℝ :=
  F (range fun k : Fin (⨆ q : ℚ, c q).toNat => r (rankPoint c k).toReal)

lemma measurable_readOff {r : ℝ → M} (hr : Measurable r) {F : Set M → ℝ}
    (hF : ∀ n, Measurable fun v : Fin n → M => F (range v)) : Measurable (readOff r F) := by
  have h1 : Measurable fun c : ℝ → ℕ∞ => (⨆ q : ℚ, c q).toNat :=
    (measurable_of_countable ENat.toNat).comp
      (Measurable.iSup fun q : ℚ => measurable_pi_apply (q : ℝ))
  have h2 : Measurable fun p : ℕ × (ℝ → ℕ∞) =>
      F (range fun k : Fin p.1 => r (rankPoint p.2 k).toReal) := by
    refine measurable_from_prod_countable_right fun n => ?_
    exact (hF n).comp (Measurable.of_eval fun k =>
      hr.comp (measurable_ereal_toReal.comp (measurable_rankPoint k)))
  exact h2.comp (h1.prodMk measurable_id)

omit [MeasurableSpace M] in
/-- `readOff` recovers the value of the function. -/
lemma readOff_counts {e : M → ℝ} (he : Function.Injective e) {r : ℝ → M} (hre : ∀ x, r (e x) = x)
    (F : Set M → ℝ) {B S : Set M} (hS : (S ∩ B).Finite) :
    readOff r F (counts e B S) = F (S ∩ B) := by
  classical
  set T : Finset ℝ := (hS.image e).toFinset
  let f : Fin T.card → ℝ := T.orderEmbOfFin rfl
  have hf : StrictMono f := (T.orderEmbOfFin rfl).strictMono
  have hrange : range f = e '' (S ∩ B) := by
    simp only [f, Finset.range_orderEmbOfFin, T, Finite.coe_toFinset]
  have hc : counts e B S = cdfCount (range f) := by
    ext1 t
    have h1 : e '' (S ∩ B) ∩ Iic t = e '' (S ∩ (B ∩ e ⁻¹' Iic t)) := by
      rw [← inter_assoc, image_inter_preimage]
    rw [cdfCount, hrange, h1, he.encard_image]; rfl
  have hsup : (⨆ q : ℚ, cdfCount (range f) q) = (T.card : ℕ∞) := by
    have hle : ∀ t, cdfCount (range f) t ≤ (T.card : ℕ∞) := fun t => by
      refine (encard_le_encard inter_subset_left).trans ?_
      rw [← image_univ]
      refine (encard_image_le _ _).trans ?_
      simp
    refine le_antisymm (iSup_le fun q => hle q) ?_
    obtain ⟨b, hb⟩ := (T.finite_toSet.bddAbove : BddAbove (T : Set ℝ))
    obtain ⟨q, hq⟩ := exists_rat_gt b
    refine le_trans ?_ (le_iSup _ q)
    have h2 : range f ∩ Iic (q : ℝ) = T := by
      rw [hrange]
      have : (T : Set ℝ) = e '' (S ∩ B) := by simp [T]
      rw [← this, inter_eq_left]
      exact fun x hx => (hb hx).trans hq.le
    rw [cdfCount, h2, encard_coe_eq_coe_finsetCard]
  have h3 : ∀ n (hn : n = T.card), (range fun k : Fin n => r (rankPoint (cdfCount (range f)) k).toReal)
      = S ∩ B := by
    rintro n rfl
    have h4 : (fun k : Fin T.card => r (rankPoint (cdfCount (range f)) k).toReal) = r ∘ f := by
      ext1 k
      rw [rankPoint_eq f hf rfl k, EReal.toReal_coe]; rfl
    rw [h4, range_comp, hrange, ← image_comp]
    have : r ∘ e = id := funext hre
    rw [this, image_id]
  rw [readOff, hc, h3 _ (by rw [hsup]; rfl)]

omit [MeasurableSpace M] in
lemma counts_eq_sum (e : M → ℝ) (B S : Set M) {t : ℝ} {n : ℕ} (A : Fin n → Set ℝ)
    (hd : Pairwise (Function.onFun Disjoint A)) {I : Finset (Fin n)}
    (h : Iic t = ⋃ j ∈ I, A j) :
    counts e B S t = ∑ i ∈ I, (S ∩ (B ∩ e ⁻¹' A i)).encard := by
  have h1 : S ∩ (B ∩ e ⁻¹' Iic t) = ⋃ j ∈ I, S ∩ (B ∩ e ⁻¹' A j) := by
    rw [h]
    ext x; simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]; tauto
  rw [counts, h1, encard_biUnion]
  intro i _ j _ hij
  exact ((hd hij).preimage e).mono (inter_subset_right.trans inter_subset_right)
    (inter_subset_right.trans inter_subset_right)

lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

/-- The joint law of the counts at finitely many levels is determined by the intensity. -/
lemma counts_law {M' : Type*} [MeasurableSpace M'] {Ω' : Type*} [MeasurableSpace Ω']
    {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr'] {m : Measure M}
    {m' : Measure M'} {X : Ω → Set M} {X' : Ω' → Set M'} (hX : IsPoissonProcess m Pr X)
    (hX' : IsPoissonProcess m' Pr' X') {e : M → ℝ} (he : Measurable e) {e' : M' → ℝ}
    (he' : Measurable e') {B : Set M} (hB : MeasurableSet B) {B' : Set M'} (hB' : MeasurableSet B')
    (hfin : m B < ∞) (hm : ∀ A : Set ℝ, MeasurableSet A → m (B ∩ e ⁻¹' A) = m' (B' ∩ e' ⁻¹' A)) :
    Pr.map (fun ω => counts e B (X ω)) = Pr'.map fun ω => counts e' B' (X' ω) := by
  classical
  have hme : ∀ A : Set ℝ, MeasurableSet A → MeasurableSet (B ∩ e ⁻¹' A) := fun A hA => hB.inter (he hA)
  have hme' : ∀ A : Set ℝ, MeasurableSet A → MeasurableSet (B' ∩ e' ⁻¹' A) :=
    fun A hA => hB'.inter (he' hA)
  have hc : Measurable fun ω => counts e B (X ω) :=
    Measurable.of_eval fun t => hX.measurable_count _ (hme _ measurableSet_Iic)
  have hc' : Measurable fun ω => counts e' B' (X' ω) :=
    Measurable.of_eval fun t => hX'.measurable_count _ (hme' _ measurableSet_Iic)
  have := isProb_map (μ := Pr) hc.aemeasurable
  have := isProb_map (μ := Pr') hc'.aemeasurable
  -- one cell
  have hone : ∀ A : Set ℝ, MeasurableSet A → Pr.map (fun ω => (X ω ∩ (B ∩ e ⁻¹' A)).encard)
      = Pr'.map fun ω => (X' ω ∩ (B' ∩ e' ⁻¹' A)).encard := by
    intro A hA
    have h1 : m (B ∩ e ⁻¹' A) < ∞ := (measure_mono inter_subset_left).trans_lt hfin
    have h2 : m' (B' ∩ e' ⁻¹' A) < ∞ := hm A hA ▸ h1
    have := isProb_map (μ := Pr) (hX.measurable_count _ (hme A hA)).aemeasurable
    have := isProb_map (μ := Pr') (hX'.measurable_count _ (hme' A hA)).aemeasurable
    refine Measure.ext_of_singleton fun k => ?_
    rw [Measure.map_apply (hX.measurable_count _ (hme A hA)) (measurableSet_singleton _),
      Measure.map_apply (hX'.measurable_count _ (hme' A hA)) (measurableSet_singleton _)]
    induction k with
    | top =>
      have h3 := hX.ae_finite (hme A hA) h1
      have h4 := hX'.ae_finite (hme' A hA) h2
      have h5 : Pr ((fun ω => (X ω ∩ (B ∩ e ⁻¹' A)).encard) ⁻¹' {⊤}) = 0 := by
        rw [ae_iff] at h3
        exact measure_mono_null (by intro ω hω hf; exact (encard_ne_top_iff.2 hf) hω) h3
      have h6 : Pr' ((fun ω => (X' ω ∩ (B' ∩ e' ⁻¹' A)).encard) ⁻¹' {⊤}) = 0 := by
        rw [ae_iff] at h4
        exact measure_mono_null (by intro ω hω hf; exact (encard_ne_top_iff.2 hf) hω) h4
      rw [h5, h6]
    | coe n =>
      have h3 := hX.law_count _ (hme A hA) h1 n
      have h4 := hX'.law_count _ (hme' A hA) h2 n
      rw [← hm A hA] at h4
      exact h3.trans h4.symm
  -- finitely many cells
  have hmany : ∀ (n : ℕ) (A : Fin n → Set ℝ), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) →
      Pr.map (fun ω i => (X ω ∩ (B ∩ e ⁻¹' A i)).encard)
        = Pr'.map fun ω i => (X' ω ∩ (B' ∩ e' ⁻¹' A i)).encard := by
    intro n A hA hd
    have h1 := hX.indep_count n (fun i => B ∩ e ⁻¹' A i) (fun i => hme _ (hA i)) fun i j hij =>
      ((hd hij).preimage e).mono inter_subset_right inter_subset_right
    have h2 := hX'.indep_count n (fun i => B' ∩ e' ⁻¹' A i) (fun i => hme' _ (hA i)) fun i j hij =>
      ((hd hij).preimage e').mono inter_subset_right inter_subset_right
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i =>
        (hX.measurable_count _ (hme _ (hA i))).aemeasurable).1 h1,
      (iIndepFun_iff_map_fun_eq_pi_map fun i =>
        (hX'.measurable_count _ (hme' _ (hA i))).aemeasurable).1 h2]
    congr 1
    exact funext fun i => hone _ (hA i)
  -- finitely many levels: the counts are sums over the cells between consecutive levels
  refine IsProjectiveLimit.unique (P := fun J : Finset ℝ =>
    (Pr'.map fun ω => counts e' B' (X' ω)).map J.restrict) (fun J => ?_) fun J => rfl
  set n := J.card
  let f : Fin n → ℝ := J.orderEmbOfFin rfl
  have hf : StrictMono f := (J.orderEmbOfFin rfl).strictMono
  let A : Fin n → Set ℝ := fun i => {t | t ≤ f i ∧ ∀ j < i, f j < t}
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    have : A i = Iic (f i) ∩ ⋂ j, ⋂ (_ : j < i), Ioi (f j) := by ext t; simp [A]
    rw [this]
    exact measurableSet_Iic.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_Ioi)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    have h1 : ∀ i j, i < j → Disjoint (A i) (A j) := fun i j hij =>
      Set.disjoint_left.2 fun t h1 h2 => absurd h1.1 (not_le.2 (h2.2 i hij))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact h1 i j h
    · exact (h1 j i h).symm
  have hU : ∀ i, Iic (f i) = ⋃ j ∈ Finset.Iic i, A j := by
    intro i
    ext t
    simp only [mem_Iic, mem_iUnion, Finset.mem_Iic, exists_prop]
    constructor
    · intro h
      have hne : (Finset.univ.filter fun j => t ≤ f j).Nonempty := ⟨i, by simpa using h⟩
      refine ⟨_, Finset.min'_le _ i (by simpa using h),
        (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
      by_contra hc
      exact absurd (Finset.min'_le _ j (by simpa using hc)) (not_le.2 hj)
    · rintro ⟨j, hj, h1, -⟩
      exact h1.trans (hf.monotone hj)
  have hidx : ∀ t : J, ∃ i, f i = t := fun t => by
    have : (t : ℝ) ∈ range f := by simp only [f, Finset.range_orderEmbOfFin]; exact t.2
    exact this
  choose idx hidx using hidx
  let Sg : (Fin n → ℕ∞) → J → ℕ∞ := fun c t => ∑ j ∈ Finset.Iic (idx t), c j
  have hSg : Measurable Sg := Measurable.of_eval fun t =>
    Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  change _ = (Pr'.map fun ω => counts e' B' (X' ω)).map J.restrict
  rw [Measure.map_map (Finset.measurable_restrict J) hc,
    Measure.map_map (Finset.measurable_restrict J) hc']
  have h1 : J.restrict ∘ (fun ω => counts e B (X ω))
      = Sg ∘ fun ω i => (X ω ∩ (B ∩ e ⁻¹' A i)).encard :=
    funext fun ω => funext fun t => counts_eq_sum e B (X ω) A hd (hidx t ▸ hU (idx t))
  have h2 : J.restrict ∘ (fun ω => counts e' B' (X' ω))
      = Sg ∘ fun ω i => (X' ω ∩ (B' ∩ e' ⁻¹' A i)).encard :=
    funext fun ω => funext fun t => counts_eq_sum e' B' (X' ω) A hd (hidx t ▸ hU (idx t))
  rw [h1, h2, ← Measure.map_map hSg (Measurable.of_eval fun i => hX.measurable_count _ (hme _ (hA i))),
    ← Measure.map_map hSg (Measurable.of_eval fun i => hX'.measurable_count _ (hme' _ (hA i))),
    hmany n A hA hd]

/-- **Equality in law for functions of the points.** Two Poisson processes whose intensities
correspond under `Φ` give the same law to a function of the points that is compatible with `Φ`. -/
theorem law_eq {M' : Type*} [MeasurableSpace M'] {Ω' : Type*} [MeasurableSpace Ω']
    {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr'] {m : Measure M}
    {m' : Measure M'} {X : Ω → Set M} {X' : Ω' → Set M'} (hX : IsPoissonProcess m Pr X)
    (hX' : IsPoissonProcess m' Pr' X') [StandardBorelSpace M'] [Nonempty M'] {Φ : M → M'}
    (hΦ : MeasurableEmbedding Φ) {B' : Set M'} (hB' : MeasurableSet B')
    (hfin : m' B' < ∞)
    (hm : ∀ A ⊆ B', MeasurableSet A → m (Φ ⁻¹' A) = m' A) {F : Set M → ℝ} {F' : Set M' → ℝ}
    (hF' : ∀ n, Measurable fun v : Fin n → M' => F' (range v))
    (hFF' : ∀ S : Set M, S.Finite → F' (Φ '' S) = F S) :
    ∃ (G : (ℝ → ℕ∞) → ℝ) (c : Ω → ℝ → ℕ∞) (c' : Ω' → ℝ → ℕ∞), Measurable G ∧ Measurable c ∧
      Measurable c' ∧ Pr.map c = Pr'.map c' ∧ (∀ᵐ ω ∂Pr, F (X ω ∩ Φ ⁻¹' B') = G (c ω)) ∧
      ∀ᵐ ω ∂Pr', F' (X' ω ∩ B') = G (c' ω) := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real M'
  obtain ⟨r, hr, hre⟩ := he.exists_measurable_extend measurable_id fun _ => inferInstance
  have hre' : ∀ x, r (e x) = x := fun x => congrFun hre x
  have hB : MeasurableSet (Φ ⁻¹' B') := hΦ.measurable hB'
  have hmB : m (Φ ⁻¹' B') < ∞ := by rw [hm B' le_rfl hB']; exact hfin
  refine ⟨readOff r F', fun ω => counts (e ∘ Φ) (Φ ⁻¹' B') (X ω), fun ω => counts e B' (X' ω),
    measurable_readOff hr hF', ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.of_eval fun t => hX.measurable_count _
      (hB.inter ((he.measurable.comp hΦ.measurable) measurableSet_Iic))
  · exact Measurable.of_eval fun t => hX'.measurable_count _
      (hB'.inter (he.measurable measurableSet_Iic))
  · exact counts_law hX hX' (he.measurable.comp hΦ.measurable) he.measurable hB hB' hmB
      fun A hA => hm (B' ∩ e ⁻¹' A) inter_subset_left (hB'.inter (he.measurable hA))
  · filter_upwards [hX.ae_finite hB hmB] with ω hω
    have h1 : counts (e ∘ Φ) (Φ ⁻¹' B') (X ω) = counts e B' (Φ '' X ω) := by
      ext1 t
      have h2 : Φ '' X ω ∩ (B' ∩ e ⁻¹' Iic t) = Φ '' (X ω ∩ (Φ ⁻¹' B' ∩ e ∘ Φ ⁻¹' Iic t)) := by
        rw [preimage_comp, ← preimage_inter, image_inter_preimage]
      rw [counts, counts, h2, hΦ.injective.encard_image]
    have h2 : Φ '' X ω ∩ B' = Φ '' (X ω ∩ Φ ⁻¹' B') := (image_inter_preimage _ _ _).symm
    rw [h1, readOff_counts he.injective hre' F' (h2 ▸ hω.image Φ), h2, hFF' _ hω]
  · filter_upwards [hX'.ae_finite hB' hfin] with ω hω
    rw [readOff_counts he.injective hre' F' hω]

end

end UniverseBirth
