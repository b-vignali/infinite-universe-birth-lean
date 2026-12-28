/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Labeling.Bounded
public import UniverseBirth.Volume.Concentration
public import UniverseBirth.Volume.OneBox

/-!
# The logarithm of the volume of the labelings between two bounds

Products over the classes of a finite partition, positivity, and the functional
`logZb m lc sc S = log Zb S (lc/m) (sc/m)`, to which concentration applies.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Nat

universe u

namespace UniverseBirth

section Product

variable {M : Type*} [PartialOrder M]

/-- Labelings that are increasing in each class of a partition. -/
theorem volume_classes {S : Set M} [Fintype S] {J : Type*} [Fintype J] (β : M → J)
    (l s : J → M → ℝ) :
    volume {f : S → ℝ | (∀ x : S, l (β x) x ≤ f x ∧ f x ≤ s (β x) x) ∧
        ∀ x y : S, x ≤ y → β x = β y → f x ≤ f y} =
      ENNReal.ofReal (∏ j, Zb (S ∩ β ⁻¹' {j}) (l j) (s j)) := by
  classical
  let B : J → Set M := fun j => S ∩ β ⁻¹' {j}
  have hB : ∀ j, (B j).Finite := fun j => S.toFinite.subset inter_subset_left
  have := fun j => (hB j).fintype
  let e : (Σ j, B j) ≃ S :=
    { toFun := fun p => ⟨p.2, p.2.2.1⟩
      invFun := fun x => ⟨β x, x, x.2, rfl⟩
      left_inv := by
        rintro ⟨j, x, h, rfl⟩; rfl
      right_inv := fun x => rfl }
  let Φ : (S → ℝ) ≃ᵐ ((p : Σ j, B j) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : S => ℝ) e).symm
  have hΦ : MeasurePreserving Φ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : S => ℝ) e).symm
  let Ψ : ((p : Σ j, B j) → ℝ) ≃ᵐ ((j : J) → B j → ℝ) :=
    MeasurableEquiv.piCurry (fun (j : J) (_ : B j) => ℝ)
  have hΨ : MeasurePreserving Ψ volume volume := measurePreserving_curry B
  have hset : {f : S → ℝ | (∀ x : S, l (β x) x ≤ f x ∧ f x ≤ s (β x) x) ∧
        ∀ x y : S, x ≤ y → β x = β y → f x ≤ f y} =
      (Ψ ∘ Φ) ⁻¹' (Set.pi univ fun j => between (B j) (l j) (s j)) := by
    ext f
    constructor
    · rintro ⟨h1, h2⟩ j -
      refine ⟨fun x => ?_, fun x y hxy => ?_⟩
      · have h3 := h1 ⟨x, x.2.1⟩
        have h4 : β x = j := x.2.2
        change l (β x) x ≤ _ ∧ _ ≤ s (β x) x at h3
        rw [h4] at h3
        exact h3
      · have h4 : β x = j := x.2.2
        have h5 : β y = j := y.2.2
        exact h2 ⟨x, x.2.1⟩ ⟨y, y.2.1⟩ hxy (h4.trans h5.symm)
    · intro hf
      have hf' : ∀ j, Ψ (Φ f) j ∈ between (B j) (l j) (s j) := fun j => hf j (mem_univ j)
      refine ⟨fun x => (hf' (β x)).1 ⟨x, x.2, rfl⟩, fun x y hxy h => ?_⟩
      exact (hf' (β y)).2 ⟨x, x.2, h⟩ ⟨y, y.2, rfl⟩ hxy
  rw [hset, (hΨ.comp hΦ).measure_preimage_emb
      (Ψ.measurableEmbedding.comp Φ.measurableEmbedding), volume_pi_pi,
      ENNReal.ofReal_prod_of_nonneg fun j _ => Zb_nonneg _ _ _]
  exact Finset.prod_congr rfl fun j _ => (ofReal_Zb _ _ _).symm

/-- **Forgetting the relations between classes.** -/
theorem Zb_le_prod_classes {S : Set M} (hS : S.Finite) {J : Type*} [Fintype J] (β : M → J)
    (l s : M → ℝ) : Zb S l s ≤ ∏ j, Zb (S ∩ β ⁻¹' {j}) l s := by
  have := hS.fintype
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun j _ => Zb_nonneg _ _ _), ofReal_Zb,
    ← volume_classes β (fun _ => l) (fun _ => s)]
  exact measure_mono fun f hf => ⟨hf.1, fun x y hxy _ => hf.2 x y hxy⟩

/-- **Compatible labels in the classes.** -/
theorem prod_classes_le_Zb {S : Set M} (hS : S.Finite) {J : Type*} [Fintype J] (β : M → J)
    {l s : M → ℝ} {l' s' : J → M → ℝ} (hl : ∀ x ∈ S, l x ≤ l' (β x) x)
    (hs : ∀ x ∈ S, s' (β x) x ≤ s x)
    (hβ : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → β x ≠ β y → s' (β x) x ≤ l' (β y) y) :
    ∏ j, Zb (S ∩ β ⁻¹' {j}) (l' j) (s' j) ≤ Zb S l s := by
  have := hS.fintype
  rw [← ENNReal.ofReal_le_ofReal_iff (Zb_nonneg _ _ _), ofReal_Zb, ← volume_classes β l' s']
  refine measure_mono fun f hf => ⟨fun x => ⟨(hl x x.2).trans (hf.1 x).1,
    (hf.1 x).2.trans (hs x x.2)⟩, fun x y hxy => ?_⟩
  by_cases h : β x = β y
  · exact hf.2 x y hxy h
  · exact ((hf.1 x).2.trans (hβ x x.2 y y.2 hxy h)).trans (hf.1 y).1

/-- Only the bounds at the points of the set matter. -/
lemma Zb_congr_bounds {S : Set M} {l s l' s' : M → ℝ} (hl : ∀ x ∈ S, l x = l' x)
    (hs : ∀ x ∈ S, s x = s' x) : Zb S l s = Zb S l' s' :=
  le_antisymm (Zb_mono (fun x hx => (hl x hx).ge) fun x hx => (hs x hx).le)
    (Zb_mono (fun x hx => (hl x hx).le) fun x hx => (hs x hx).ge)

lemma Zb_const {S : Set M} (hS : S.Finite) (a : ℝ) {w : ℝ} (hw : 0 < w) :
    Zb S (fun _ => a) (fun _ => a + w) = w ^ S.ncard * Z S := by
  have := hS.fintype
  have h : between S (fun _ => a) (fun _ => a + w) = labelings S a (a + w) := rfl
  rw [Zb_eq, h, volume_labelings S a hw,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hw.le _) (Z_pos hS).le)]

/-- Invariance under an isomorphism that preserves the bounds. -/
lemma Zb_congr {N : Type*} [PartialOrder N] {S : Set M} {T : Set N} (e : S ≃o T) {l s : M → ℝ}
    {l' s' : N → ℝ} (hl : ∀ x : S, l' (e x) = l x) (hs : ∀ x : S, s' (e x) = s x) :
    Zb S l s = Zb T l' s' := by
  by_cases h : S.Finite
  · have := h.fintype
    have hT : T.Finite := by
      have := Finite.of_equiv S e.toEquiv
      exact toFinite T
    have := hT.fintype
    rw [Zb_eq, Zb_eq]
    have h2 := volume_measurePreserving_piCongrLeft (fun _ : T => ℝ) e.toEquiv
    have h3 : (MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) e.toEquiv) ⁻¹' between T l' s' =
        between S l s := by
      have hv : ∀ (f : S → ℝ) (i : S),
          MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) e.toEquiv f (e i) = f i := fun f i =>
        Equiv.piCongrLeft_apply_apply (fun _ : T => ℝ) e.toEquiv f i
      ext f
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · have := h1 (e i)
          rwa [hv, hl, hs] at this
        · have := h2 (e i) (e j) (e.monotone hij)
          rwa [hv, hv] at this
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · obtain ⟨i, rfl⟩ := e.surjective i
          rw [hv, hl, hs]; exact h1 i
        · obtain ⟨i, rfl⟩ := e.surjective i
          obtain ⟨j, rfl⟩ := e.surjective j
          rw [hv, hv]; exact h2 i j (e.le_iff_le.1 hij)
    rw [← h3, h2.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  · have hT : ¬ T.Finite := fun hT => h (by
      have := hT.to_subtype
      have := Finite.of_equiv T e.symm.toEquiv
      exact toFinite S)
    simp [Zb, h, hT]

end Product

/-! ### Bounds that are multiples of `1/m` -/

/-- Bounds, as multiples of `1/m`. -/
structure Bounds (M : Type*) [PartialOrder M] (m : ℕ) where
  /-- lower bound -/
  lo : M → ℕ
  /-- upper bound -/
  hi : M → ℕ
  lo_mono : Monotone lo
  hi_mono : Monotone hi
  lt : ∀ x, lo x + 1 ≤ hi x
  le : ∀ x, hi x ≤ m

section LogZ

variable {M : Type*} [PartialOrder M] {m : ℕ}

/-- The volume between the bounds `b`. -/
noncomputable def Bounds.vol (b : Bounds M m) (S : Set M) : ℝ :=
  Zb S (fun x => b.lo x / m) (fun x => b.hi x / m)

/-- Its logarithm. -/
noncomputable def Bounds.logVol (b : Bounds M m) (S : Set M) : ℝ := Real.log (b.vol S)

namespace Bounds

variable (b : Bounds M m)

include b in
lemma m_pos (x : M) : 0 < m := by have := b.lt x; have := b.le x; omega

lemma vol_empty : b.vol ∅ = 1 := by
  rw [vol, Zb_eq]
  have : between (∅ : Set M) (fun x => (b.lo x : ℝ) / m) (fun x => (b.hi x : ℝ) / m) = univ :=
    eq_univ_of_forall fun f => ⟨fun i => i.2.elim, fun i => i.2.elim⟩
  rw [this, volume_pi, Measure.pi_univ]; simp

lemma vol_anti {S T : Set M} (hS : S.Finite) (h : T ⊆ S) : b.vol S ≤ b.vol T := by
  refine Zb_anti hS h (fun x => by positivity) fun x => ?_
  rw [div_le_one (by exact_mod_cast b.m_pos x)]
  exact_mod_cast b.le x

lemma vol_insert {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) :
    1 / m / (S.ncard + 1) * b.vol S ≤ b.vol (insert x S) :=
  Zb_le_insert hS hx (b.m_pos x) b.lo_mono b.hi_mono b.lt b.le

lemma vol_pos {S : Set M} (hS : S.Finite) : 0 < b.vol S := by
  induction S, hS using Set.Finite.induction_on with
  | empty => rw [vol_empty]; exact one_pos
  | @insert x S hx hS ih =>
    have := b.m_pos x
    exact (mul_pos (by positivity) ih).trans_le (b.vol_insert hS hx)

lemma vol_le_one {S : Set M} (hS : S.Finite) : b.vol S ≤ 1 := by
  rw [← b.vol_empty]; exact b.vol_anti hS (empty_subset _)

lemma logVol_nonpos {S : Set M} (hS : S.Finite) : b.logVol S ≤ 0 :=
  Real.log_nonpos (b.vol_pos hS).le (b.vol_le_one hS)

lemma logVol_anti {S T : Set M} (hS : S.Finite) (h : T ⊆ S) : b.logVol S ≤ b.logVol T :=
  Real.log_le_log (b.vol_pos hS) (b.vol_anti hS h)

lemma logVol_insert {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) :
    b.logVol S - Real.log (m * (S.ncard + 1)) ≤ b.logVol (insert x S) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast b.m_pos x
  have h := Real.log_le_log (mul_pos (by positivity) (b.vol_pos hS)) (b.vol_insert hS hx)
  rw [Real.log_mul (by positivity) (b.vol_pos hS).ne', div_div, Real.log_div one_ne_zero
    (by positivity), Real.log_one] at h
  change Real.log _ - _ ≤ Real.log _
  linarith

/-- Cost of the insertion of several points. -/
lemma logVol_union {S A : Set M} (hS : S.Finite) (hA : A.Finite) {R : ℝ}
    (hR : ((S ∪ A).ncard : ℝ) ≤ R) (hm : 1 ≤ m) :
    b.logVol S - A.ncard * Real.log (m * R) ≤ b.logVol (S ∪ A) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  induction A, hA using Set.Finite.induction_on with
  | empty => simp
  | @insert x A hx hA ih =>
    have hsub : S ∪ A ⊆ S ∪ insert x A := union_subset_union_right _ (subset_insert _ _)
    have hf : (S ∪ insert x A).Finite := hS.union (hA.insert x)
    have h1 := ih ((by exact_mod_cast ncard_le_ncard hsub hf : ((S ∪ A).ncard : ℝ) ≤
      (S ∪ insert x A).ncard).trans hR)
    rw [ncard_insert_of_notMem hx hA]
    have hR1 : (1 : ℝ) ≤ R := by
      refine le_trans ?_ hR
      have : 0 < (S ∪ insert x A).ncard := (ncard_pos hf).2 ⟨x, Or.inr (Or.inl rfl)⟩
      exact_mod_cast this
    have hlog : 0 ≤ Real.log (m * R) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hm' hR1)
    push_cast
    by_cases hxS : x ∈ S ∪ A
    · have : S ∪ insert x A = S ∪ A := by
        rw [union_insert, insert_eq_of_mem hxS]
      rw [this]; linarith
    · have h2 := b.logVol_insert (hS.union hA) hxS
      rw [← union_insert] at h2
      have h3 : ((S ∪ A).ncard : ℝ) + 1 ≤ R := by
        refine le_trans (le_of_eq ?_) hR
        rw [union_insert, ncard_insert_of_notMem hxS (hS.union hA)]; push_cast; ring
      have h4 : Real.log (m * ((S ∪ A).ncard + 1)) ≤ Real.log (m * R) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h3 (by linarith))
      linarith

end Bounds

end LogZ

section Measurability

/-- A function of finitely many bits and integers is measurable. -/
lemma measurable_of_pattern {α : Type*} [MeasurableSpace α] {n : ℕ} {q : α → Fin n × Fin n → Prop}
    {c : α → Fin n → ℕ × ℕ} (hq : Measurable q) (hc : Measurable c) {G : α → ℝ}
    (h : ∀ a a', q a = q a' → c a = c a' → G a = G a') : Measurable G := by
  classical
  let g : (Fin n × Fin n → Prop) × (Fin n → ℕ × ℕ) → ℝ := fun y =>
    if h : ∃ a, (q a, c a) = y then G h.choose else 0
  have hg : G = g ∘ fun a => (q a, c a) := by
    ext1 a
    have h' : ∃ a', (q a', c a') = (q a, c a) := ⟨a, rfl⟩
    change _ = dite _ _ _
    rw [dite_eq_left h']
    have h2 := Prod.ext_iff.1 h'.choose_spec
    exact h _ _ h2.1.symm h2.2.symm
  rw [hg]
  exact (measurable_of_countable g).comp (hq.prodMk hc)

variable {M N : Type*} [MeasurableSpace M] [PartialOrder M] {m : ℕ}

/-- Joint measurability in the points and in a parameter. -/
lemma measurable_Zb_range (hM : MeasurableSet {q : M × M | q.1 ≤ q.2}) [MeasurableSpace N]
    {lo hi : N → M → ℕ} (hl : Measurable fun q : N × M => lo q.1 q.2)
    (hs : Measurable fun q : N × M => hi q.1 q.2) (n : ℕ) :
    Measurable fun q : N × (Fin n → M) =>
      Real.log (Zb (range q.2) (fun x => lo q.1 x / m) (fun x => hi q.1 x / m)) := by
  refine measurable_of_pattern (q := fun q r => q.2 r.1 ≤ q.2 r.2)
    (c := fun q i => (lo q.1 (q.2 i), hi q.1 (q.2 i))) ?_ ?_ ?_
  · refine Measurable.of_eval fun r => ?_
    have h1 : Measurable fun q : N × (Fin n → M) => (q.2 r.1, q.2 r.2) :=
      ((measurable_pi_apply r.1).comp measurable_snd).prodMk
        ((measurable_pi_apply r.2).comp measurable_snd)
    exact measurableSet_setOfPred.1 (h1 hM)
  · refine Measurable.of_eval fun i => ?_
    have h1 : Measurable fun q : N × (Fin n → M) => (q.1, q.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (hl.comp h1).prodMk (hs.comp h1)
  · rintro ⟨w, v⟩ ⟨w', v'⟩ h hc
    have h1 : ∀ i j, v i ≤ v j ↔ v' i ≤ v' j := fun i j => iff_of_eq (congrFun h (i, j))
    have h2 : ∀ i j, v i = v j ↔ v' i = v' j := fun i j => by
      rw [le_antisymm_iff, le_antisymm_iff, h1, h1]
    have h3 : ∀ i, lo w (v i) = lo w' (v' i) := fun i => (Prod.ext_iff.1 (congrFun hc i)).1
    have h4 : ∀ i, hi w (v i) = hi w' (v' i) := fun i => (Prod.ext_iff.1 (congrFun hc i)).2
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
    refine congrArg Real.log (Zb_congr e (fun y => ?_) fun y => ?_)
    · change (lo w' (v' y.2.choose) : ℝ) / m = lo w y / m
      rw [← h3, y.2.choose_spec]
    · change (hi w' (v' y.2.choose) : ℝ) / m = hi w y / m
      rw [← h4, y.2.choose_spec]

lemma Bounds.lawF (b : Bounds M m) (hM : MeasurableSet {q : M × M | q.1 ≤ q.2})
    (hl : Measurable b.lo) (hs : Measurable b.hi) : LawF b.logVol := fun n =>
  (measurable_Zb_range (N := Unit) (lo := fun _ => b.lo) (hi := fun _ => b.hi) (m := m) hM
    (hl.comp measurable_snd) (hs.comp measurable_snd) n).comp (measurable_const (a := ()) |>.prodMk
    measurable_id)

/-- Concentration applies to `logVol`. -/
lemma Bounds.slowlyVarying (b : Bounds M m) (hM : MeasurableSet {q : M × M | q.1 ≤ q.2})
    (hl : Measurable b.lo) (hs : Measurable b.hi) : SlowlyVarying b.logVol m where
  law := b.lawF hM hl hs
  empty := by rw [Bounds.logVol, b.vol_empty, Real.log_one]
  step S x hS hx := by
    have h1 := b.logVol_insert hS hx
    have h2 := b.logVol_anti (hS.insert x) (subset_insert x S)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

end Measurability

end UniverseBirth
