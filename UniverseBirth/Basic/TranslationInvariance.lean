/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.PoissonEnumeration
public import UniverseBirth.NoFirstEvent.CountingByPlace

/-!
# Translation invariance of an event about down-sets

`Bad S C B K ε`: some down-set of `S` with `K` elements, contained in `C`, has its first birth in
`B` with probability more than `ε`. For a Poisson process `X` this event has the same probability
for `(C, B)` and for `(Φ C, Φ B)` if `Φ` is an automorphism of the order that preserves the
intensity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Classical

section order

variable {M : Type*} [PartialOrder M] {N : Type*} [PartialOrder N]

/-- Some down-set of `S` with `K` elements, contained in `C`, has its first birth in `B` with
probability more than `ε`. -/
def Bad (S C B : Set M) (K : ℕ) (ε : ℝ) : Prop :=
  ∃ D : Finset M, (D : Set M) ⊆ S ∩ C ∧ (∀ x ∈ D, ∀ z ∈ S, z ≤ x → z ∈ D) ∧ D.card = K ∧
    ε < massIn D B

lemma Bad.of_iso {S C B : Set M} {S' C' B' : Set N} {K : ℕ} {ε : ℝ} (h : Bad S C B K ε)
    (e : S ≃o S') (hC : ∀ x : S, (x : M) ∈ C ↔ (e x : N) ∈ C')
    (hB : ∀ x : S, (x : M) ∈ B ↔ (e x : N) ∈ B') : Bad S' C' B' K ε := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  let i : S ↪o M := OrderEmbedding.subtype _
  let j : S ↪o N := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let D₁ : Finset S := D.subtype (· ∈ S)
  have hD : D₁.map i.toEmbedding = D := Finset.subtype_map_of_mem fun x hx => (h1 hx).1
  have hmem : ∀ x : S, x ∈ D₁ ↔ (x : M) ∈ D := fun x => Finset.mem_subtype
  refine ⟨D₁.map j.toEmbedding, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    exact ⟨(e x).2, (hC x).1 (h1 ((hmem x).1 hx)).2⟩
  · intro y hy z hz hzy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    refine Finset.mem_map.2 ⟨e.symm ⟨z, hz⟩, (hmem _).2 (h2 x ((hmem x).1 hx) _
      (e.symm ⟨z, hz⟩).2 ?_), ?_⟩
    · have : (⟨z, hz⟩ : S') ≤ e x := hzy
      exact (e.symm_apply_le).2 this
    · change ((e (e.symm ⟨z, hz⟩) : S') : N) = z
      rw [e.apply_symm_apply]
  · rw [Finset.card_map, ← h3, ← hD, Finset.card_map]
  · rw [massIn_map]
    rw [← hD, massIn_map] at h4
    have : i ⁻¹' B = j ⁻¹' B' := Set.ext fun x => hB x
    rwa [← this]

/-- If `C` contains finitely many points of `S`, the event is the limit of the events in larger and
larger windows. -/
lemma bad_iff_forall {S C B : Set M} {K : ℕ} {ε : ℝ} (hf : (S ∩ C).Finite) {A : ℕ → Set M}
    (hA : Monotone A) (hC : C ⊆ A 0) (hex : ∀ x ∈ C, ∀ z ≤ x, ∃ n, z ∈ A n) :
    Bad S C B K ε ↔ ∀ n, Bad (S ∩ A n) C B K ε := by
  constructor
  · rintro ⟨D, h1, h2, h3, h4⟩ n
    exact ⟨D, fun x hx => ⟨⟨(h1 hx).1, hA (Nat.zero_le n) (hC (h1 hx).2)⟩, (h1 hx).2⟩,
      fun x hx z hz => h2 x hx z hz.1, h3, h4⟩
  · intro h
    choose D h1 h2 h3 h4 using h
    have hfin : (range D).Finite := by
      refine (hf.toFinset.powerset.finite_toSet).subset ?_
      rintro _ ⟨n, rfl⟩
      refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => hf.mem_toFinset.2 ?_)
      exact ⟨(h1 n hx).1.1, (h1 n hx).2⟩
    obtain ⟨D₀, hD₀⟩ : ∃ D₀, ∃ᶠ n in atTop, D n = D₀ := by
      by_contra hc
      push Not at hc
      have h5 : ∀ᶠ n in atTop, ∀ D₀ ∈ range D, D n ≠ D₀ :=
        (hfin.eventually_all).2 fun D₀ _ => hc D₀
      obtain ⟨n, hn⟩ := h5.exists
      exact hn (D n) ⟨n, rfl⟩ rfl
    obtain ⟨n₀, hn₀⟩ := hD₀.exists
    refine ⟨D₀, fun x hx => ?_, fun x hx z hz hzx => ?_, hn₀ ▸ h3 n₀, hn₀ ▸ h4 n₀⟩
    · have := h1 n₀ (hn₀ ▸ hx); exact ⟨this.1.1, this.2⟩
    · have hxC : x ∈ C := (h1 n₀ (hn₀ ▸ hx)).2
      obtain ⟨m, hm⟩ := hex x hxC z hzx
      obtain ⟨n, hn, hmn⟩ := (hD₀.and_eventually (eventually_ge_atTop m)).exists
      rw [← hn] at hx ⊢
      exact h2 n x hx z ⟨hz, hA hmn hm⟩ hzx

end order

variable {M : Type*} [MeasurableSpace M] [PartialOrder M]

/-- The event, as a function of a list of points, is measurable. -/
lemma measurable_bad (hM : MeasurableSet {q : M × M | q.1 ≤ q.2}) {C B : Set M}
    (hC : MeasurableSet C) (hB : MeasurableSet B) (K : ℕ) (ε : ℝ) (n : ℕ) :
    Measurable fun v : Fin n → M => if Bad (range v) C B K ε then (1 : ℝ) else 0 := by
  let pat : (Fin n → M) → (Fin n × Fin n → Prop) × (Fin n → Prop) × (Fin n → Prop) :=
    fun v => (fun q => v q.1 ≤ v q.2, fun i => v i ∈ C, fun i => v i ∈ B)
  have hpat : Measurable pat := by
    refine Measurable.prodMk (Measurable.of_eval fun q => ?_) (Measurable.prodMk
      (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_))
    · have h1 : Measurable fun v : Fin n → M => (v q.1, v q.2) :=
        (measurable_pi_apply q.1).prodMk (measurable_pi_apply q.2)
      exact measurableSet_setOf.1 (h1 hM)
    · have h1 : Measurable fun v : Fin n → M => v i := measurable_pi_apply i
      exact measurableSet_setOf.1 (h1 hC)
    · have h1 : Measurable fun v : Fin n → M => v i := measurable_pi_apply i
      exact measurableSet_setOf.1 (h1 hB)
  have himp : ∀ v v', pat v = pat v' → Bad (range v) C B K ε → Bad (range v') C B K ε := by
    intro v v' h hb
    have h1 : ∀ i j, v i ≤ v j ↔ v' i ≤ v' j := fun i j =>
      iff_of_eq (congrFun (congrArg Prod.fst h) (i, j))
    have h2 : ∀ i j, v i = v j ↔ v' i = v' j := fun i j => by
      rw [le_antisymm_iff, le_antisymm_iff, h1, h1]
    let e : range v ≃o range v' := ⟨⟨fun y => ⟨v' y.2.choose, mem_range_self _⟩,
      fun y => ⟨v y.2.choose, mem_range_self _⟩, fun y => by
        refine Subtype.ext ?_
        have h3 := (mem_range_self y.2.choose : v' y.2.choose ∈ range v').choose_spec
        exact ((h2 _ _).2 h3).trans y.2.choose_spec, fun y => by
        refine Subtype.ext ?_
        have h3 := (mem_range_self y.2.choose : v y.2.choose ∈ range v).choose_spec
        exact ((h2 _ _).1 h3).trans y.2.choose_spec⟩, by
      intro y z
      change v' _ ≤ v' _ ↔ _
      rw [← h1, y.2.choose_spec, z.2.choose_spec]; rfl⟩
    refine hb.of_iso e (fun x => ?_) fun x => ?_
    · have h3 := iff_of_eq (congrFun (congrArg (fun p => p.2.1) h) x.2.choose)
      have h4 : v x.2.choose = x := x.2.choose_spec
      change v x.2.choose ∈ C ↔ v' x.2.choose ∈ C at h3
      rw [h4] at h3; exact h3
    · have h3 := iff_of_eq (congrFun (congrArg (fun p => p.2.2) h) x.2.choose)
      have h4 : v x.2.choose = x := x.2.choose_spec
      change v x.2.choose ∈ B ↔ v' x.2.choose ∈ B at h3
      rw [h4] at h3; exact h3
  let g : (Fin n × Fin n → Prop) × (Fin n → Prop) × (Fin n → Prop) → ℝ := fun q =>
    if ∃ v, pat v = q ∧ Bad (range v) C B K ε then 1 else 0
  have hg : (fun v : Fin n → M => if Bad (range v) C B K ε then (1 : ℝ) else 0) = g ∘ pat := by
    ext1 v
    refine if_congr ⟨fun h => ⟨v, rfl, h⟩, ?_⟩ rfl rfl
    rintro ⟨v', h, hb⟩
    exact himp _ _ h hb
  rw [hg]
  exact (measurable_of_countable g).comp hpat

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {m : Measure M} {X : Ω → Set M}

/-- Invariance in a window. -/
lemma prob_bad_window [StandardBorelSpace M] (hM : MeasurableSet {q : M × M | q.1 ≤ q.2})
    (hX : IsPoissonProcess m Pr X) (Φ : M ≃o M) (hΦ : MeasurableEmbedding Φ)
    (hm : ∀ A, m (Φ ⁻¹' A) = m A) {A C B : Set M} (hA : MeasurableSet A) (hAf : m A < ∞)
    (hC : MeasurableSet C) (hB : MeasurableSet B) (K : ℕ) (ε : ℝ) :
    NullMeasurableSet {ω | Bad (X ω ∩ A) C B K ε} Pr ∧
    Pr {ω | Bad (X ω ∩ A) C B K ε} = Pr {ω | Bad (X ω ∩ Φ '' A) (Φ '' C) (Φ '' B) K ε} := by
  rcases isEmpty_or_nonempty M with hemp | hne
  · have h1 : Φ '' A = A := Subsingleton.elim _ _
    have h2 : Φ '' C = C := Subsingleton.elim _ _
    have h3 : Φ '' B = B := Subsingleton.elim _ _
    have h4 : {ω | Bad (X ω ∩ A) C B K ε} = {_ω | Bad ∅ C B K ε} := by
      ext ω; simp only [mem_ofPred_eq, show X ω ∩ A = ∅ from Subsingleton.elim _ _]
    rw [h1, h2, h3]
    exact ⟨h4 ▸ (MeasurableSet.const _).nullMeasurableSet, rfl⟩
  have hpre : Φ ⁻¹' (Φ '' A) = A := preimage_image_eq _ Φ.injective
  obtain ⟨G, c, c', hG, hc, hc', hlaw, h1, h2⟩ := law_eq (Pr := Pr) (Pr' := Pr) hX hX hΦ
    (hΦ.measurableSet_image.2 hA) (by rw [← hm, hpre]; exact hAf) (fun A _ _ => hm A)
    (F := fun S => if Bad S C B K ε then (1 : ℝ) else 0)
    (F' := fun S => if Bad S (Φ '' C) (Φ '' B) K ε then (1 : ℝ) else 0)
    (measurable_bad hM (hΦ.measurableSet_image.2 hC) (hΦ.measurableSet_image.2 hB) K ε)
    (fun S _ => by
      let e : S ≃o Φ '' S := ⟨Equiv.Set.image Φ S Φ.injective, fun {a b} => Φ.le_iff_le⟩
      have hC' : ∀ x : S, (x : M) ∈ C ↔ (e x : M) ∈ Φ '' C := fun x =>
        (Φ.injective.mem_set_image (s := C)).symm
      have hB' : ∀ x : S, (x : M) ∈ B ↔ (e x : M) ∈ Φ '' B := fun x =>
        (Φ.injective.mem_set_image (s := B)).symm
      refine if_congr ⟨fun h => h.of_iso e.symm (fun x => ?_) fun x => ?_,
        fun h => h.of_iso e hC' hB'⟩ rfl rfl
      · rw [hC', e.apply_symm_apply]
      · rw [hB', e.apply_symm_apply])
  rw [hpre] at h1
  have hs : MeasurableSet (G ⁻¹' {1}) := hG (measurableSet_singleton _)
  have e1 : {ω | Bad (X ω ∩ A) C B K ε} =ᵐ[Pr] c ⁻¹' (G ⁻¹' {1}) := by
    filter_upwards [h1] with ω hω
    change Bad (X ω ∩ A) C B K ε ↔ G (c ω) = 1
    rw [← hω]
    split_ifs with h <;> simp [h]
  have e2 : {ω | Bad (X ω ∩ Φ '' A) (Φ '' C) (Φ '' B) K ε} =ᵐ[Pr] c' ⁻¹' (G ⁻¹' {1}) := by
    filter_upwards [h2] with ω hω
    change Bad (X ω ∩ Φ '' A) (Φ '' C) (Φ '' B) K ε ↔ G (c' ω) = 1
    rw [← hω]
    split_ifs with h <;> simp [h]
  refine ⟨(hc hs).nullMeasurableSet.congr e1.symm, ?_⟩
  rw [measure_congr e1, measure_congr e2, ← Measure.map_apply hc hs, hlaw, Measure.map_apply hc' hs]

/-- **Invariance.** -/
theorem prob_bad [StandardBorelSpace M] (hM : MeasurableSet {q : M × M | q.1 ≤ q.2})
    (hX : IsPoissonProcess m Pr X) (Φ : M ≃o M) (hΦ : MeasurableEmbedding Φ)
    (hm : ∀ A, m (Φ ⁻¹' A) = m A) {A : ℕ → Set M} {C B : Set M} (hA : ∀ n, MeasurableSet (A n))
    (hAf : ∀ n, m (A n) < ∞) (hAm : Monotone A) (hCA : C ⊆ A 0)
    (hex : ∀ x ∈ C, ∀ z ≤ x, ∃ n, z ∈ A n)
    (hC : MeasurableSet C) (hB : MeasurableSet B) (K : ℕ) (ε : ℝ) :
    NullMeasurableSet {ω | Bad (X ω) C B K ε} Pr ∧
    Pr {ω | Bad (X ω) (Φ '' C) (Φ '' B) K ε} = Pr {ω | Bad (X ω) C B K ε} := by
  have hanti : ∀ (A : ℕ → Set M) (C B : Set M), Monotone A → C ⊆ A 0 →
      Antitone fun n => {ω | Bad (X ω ∩ A n) C B K ε} := by
    intro A C B hAm hCA k n hkn ω
    rintro ⟨D, h1, h2, h3, h4⟩
    exact ⟨D, fun x hx => ⟨⟨(h1 hx).1.1, hAm (Nat.zero_le k) (hCA (h1 hx).2)⟩, (h1 hx).2⟩,
      fun x hx z hz => h2 x hx z ⟨hz.1, hAm hkn hz.2⟩, h3, h4⟩
  have hw := fun n => prob_bad_window hM hX Φ hΦ hm (hA n) (hAf n) hC hB K ε
  have hsymm : MeasurableEmbedding Φ.symm := by
    refine ⟨Φ.symm.injective, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← Φ.image_eq_preimage_symm]; exact hΦ.measurableSet_image.2 hs
    · rw [Φ.symm.image_eq_preimage_symm]; exact hΦ.measurable hs
  have hw' := fun n => prob_bad_window hM hX (OrderIso.refl M) MeasurableEmbedding.id
    (fun A => rfl) (hΦ.measurableSet_image.2 (hA n))
    (by rw [← hm, preimage_image_eq _ Φ.injective]; exact hAf n)
    (hΦ.measurableSet_image.2 hC) (hΦ.measurableSet_image.2 hB) K ε
  have e1 : {ω | Bad (X ω) C B K ε} =ᵐ[Pr] ⋂ n, {ω | Bad (X ω ∩ A n) C B K ε} := by
    filter_upwards [hX.ae_finite hC ((measure_mono hCA).trans_lt (hAf 0))] with ω hω
    simp only [mem_iInter, mem_ofPred_eq]
    exact bad_iff_forall hω hAm hCA hex
  have e2 : {ω | Bad (X ω) (Φ '' C) (Φ '' B) K ε}
      =ᵐ[Pr] ⋂ n, {ω | Bad (X ω ∩ Φ '' A n) (Φ '' C) (Φ '' B) K ε} := by
    have hfC : m (Φ '' C) < ∞ := by
      rw [← hm, preimage_image_eq _ Φ.injective]
      exact (measure_mono hCA).trans_lt (hAf 0)
    filter_upwards [hX.ae_finite (hΦ.measurableSet_image.2 hC) hfC] with ω hω
    simp only [mem_iInter, mem_ofPred_eq]
    refine bad_iff_forall hω (fun a b hab => image_mono (hAm hab)) (image_mono hCA) ?_
    rintro _ ⟨x, hx, rfl⟩ z hz
    obtain ⟨n, hn⟩ := hex x hx (Φ.symm z) (Φ.symm_apply_le.2 hz)
    exact ⟨n, Φ.symm z, hn, Φ.apply_symm_apply z⟩
  refine ⟨(NullMeasurableSet.iInter fun n => (hw n).1).congr e1.symm, ?_⟩
  rw [measure_congr e1, measure_congr e2]
  have l1 := tendsto_measure_iInter_atTop (μ := Pr) (fun n => (hw n).1) (hanti A C B hAm hCA)
    ⟨0, measure_ne_top _ _⟩
  have l2 := tendsto_measure_iInter_atTop (μ := Pr) (fun n => (hw' n).1)
    (hanti (fun n => Φ '' A n) (Φ '' C) (Φ '' B) (fun a b hab => image_mono (hAm hab))
      (image_mono hCA)) ⟨0, measure_ne_top _ _⟩
  refine tendsto_nhds_unique l2 (l1.congr fun n => ?_)
  exact (hw n).2

end UniverseBirth
