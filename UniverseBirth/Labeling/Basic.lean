/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Statements
public import UniverseBirth.OrderPolytope.LinearExtensions

/-!
# Increasing labelings of a finite set of events

`Z S = e(S) / |S|!` for a finite subset `S` of an ordered set: the volume of the increasing maps
`S → [0,1]`. Labels in an interval of length `w` give `w ^ |S| Z S`, and the insertion of a point
divides `Z` by at most `|S| + 1`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Nat Pointwise

namespace UniverseBirth

variable {M : Type*} [PartialOrder M] {N : Type*} [PartialOrder N]

/-- Linear extensions of `S`. -/
def Ext (S : Set M) : Type _ := {g : S ≃ Fin S.ncard // ∀ i j : S, i < j → g i < g j}

/-- The number of linear extensions. -/
noncomputable def numExt (S : Set M) : ℕ := Nat.card (Ext S)

/-- The volume of the set of increasing labelings with values in `[0,1]`. -/
noncomputable def Z (S : Set M) : ℝ := numExt S / (S.ncard)!

/-- Increasing labelings with values in `[a, b]`. -/
def labelings (S : Set M) (a b : ℝ) : Set (S → ℝ) :=
  {f | (∀ i, a ≤ f i ∧ f i ≤ b) ∧ ∀ i j, i ≤ j → f i ≤ f j}

/-- `Z S` is a volume (Stanley). -/
lemma volume_labelings_one (S : Set M) [Fintype S] :
    volume (labelings S 0 1) = ENNReal.ofReal (Z S) := by
  classical
  have h := OrderPolytope.Stanley.stanley (β := S) (m := S.ncard) (by rw [← Nat.card_eq_fintype_card]; rfl)
  have h1 : labelings S 0 1 = OrderPolytope.Stanley.OP S := rfl
  have h2 : (numExt S : ℝ≥0∞) = ((S.ncard)! : ℝ≥0∞) * volume (OrderPolytope.Stanley.OP S) := h
  have h3 : ((S.ncard)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [h1, Z, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, h2, mul_comm, ENNReal.mul_div_cancel_right h3 (ENNReal.natCast_ne_top _)]

/-- Labels in an interval of length `w`. -/
lemma volume_labelings (S : Set M) [Fintype S] (a : ℝ) {w : ℝ} (hw : 0 < w) :
    volume (labelings S a (a + w)) = ENNReal.ofReal (w ^ S.ncard * Z S) := by
  have h1 : labelings S a (a + w) = (fun f => (fun _ => a) + f) '' (w • labelings S 0 1) := by
    ext f
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨f - fun _ => a, ⟨fun i => (f i - a) / w, ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩, ?_⟩,
        by ext i; simp⟩
      · exact div_nonneg (by linarith [(h1 i).1]) hw.le
      · rw [div_le_one hw]; linarith [(h1 i).2]
      · exact div_le_div_of_nonneg_right (by linarith [h2 i j hij]) hw.le
      · ext i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        field_simp
    · rintro ⟨_, ⟨g, ⟨h1, h2⟩, rfl⟩, rfl⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        constructor <;> nlinarith [(h1 i).1, (h1 i).2]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [h2 i j hij]
  rw [h1, image_add_left, measure_preimage_add, Measure.addHaar_smul, volume_labelings_one,
    Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Nat.card_eq_fintype_card]
  rfl

/-- `Z` depends on the order only. -/
lemma numExt_congr {S : Set M} {T : Set N} (e : S ≃o T) : numExt S = numExt T := by
  have h : S.ncard = T.ncard := Nat.card_congr e.toEquiv
  refine Nat.card_congr ⟨fun g => ⟨e.symm.toEquiv.trans (g.1.trans (finCongr h)), fun i j hij => ?_⟩,
    fun g => ⟨e.toEquiv.trans (g.1.trans (finCongr h.symm)), fun i j hij => ?_⟩,
    fun g => ?_, fun g => ?_⟩
  · have := g.2 _ _ (e.symm.lt_iff_lt.2 hij)
    simpa using this
  · have := g.2 _ _ (e.lt_iff_lt.2 hij)
    simpa using this
  · apply Subtype.ext; ext i; simp
  · apply Subtype.ext; ext i; simp

lemma Z_congr {S : Set M} {T : Set N} (e : S ≃o T) : Z S = Z T := by
  rw [Z, Z, numExt_congr e, show S.ncard = T.ncard from Nat.card_congr e.toEquiv]

/-- An extension is determined by the comparisons it makes. -/
lemma ext_unique {ι : Type*} {n : ℕ} {g g' : ι ≃ Fin n} (h : ∀ i j, g i < g j → g' i < g' j) :
    g = g' := by
  have h1 : StrictMono (g.symm.trans g') := fun a b hab => by
    have := h (g.symm a) (g.symm b) (by simpa using hab)
    simpa using this
  have h2 : (h1.orderIsoOfSurjective _ (g.symm.trans g').surjective) = OrderIso.refl (Fin n) :=
    Subsingleton.elim _ _
  ext i
  have h3 := congrArg (fun e : Fin n ≃o Fin n => e (g i)) h2
  simp only [StrictMono.coe_orderIsoOfSurjective, Equiv.trans_apply, Equiv.symm_apply_apply,
    OrderIso.refl_apply] at h3
  rw [h3]

instance (S : Set M) [Finite S] : Finite (Ext S) := by
  unfold Ext; infer_instance

/-- An injective increasing real function gives a linear extension with the same comparisons. -/
lemma exists_ext {S : Set M} (hS : S.Finite) (f : S → ℝ) (hf : Function.Injective f)
    (hm : ∀ i j, i < j → f i < f j) : ∃ g : Ext S, ∀ i j, g.1 i < g.1 j ↔ f i < f j := by
  classical
  have := hS.fintype
  obtain ⟨σ, hσ⟩ := OrderPolytope.Stanley.exists_rank (β := S) (m := S.ncard)
    (by rw [← Nat.card_eq_fintype_card]; rfl) f hf
  exact ⟨⟨σ, fun i j hij => (hσ i j).2 (hm i j hij)⟩, hσ⟩

lemma numExt_pos {S : Set M} (hS : S.Finite) : 0 < numExt S := by
  have := hS.fintype
  have : Finite S := hS
  -- a linear extension of the order of `S`
  let f : S → LinearExtension S := toLinearExtension
  have hf : Function.Injective f := fun _ _ h => h
  have : Finite (LinearExtension S) := ‹Finite S›
  have := Fintype.ofFinite (LinearExtension S)
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension S) (k := S.ncard)
    (by rw [← Nat.card_eq_fintype_card]; rfl)).symm
  obtain ⟨g, -⟩ := exists_ext hS (fun i => ((e (f i) : ℕ) : ℝ))
    (fun i j h => hf (e.injective (Fin.ext (Nat.cast_injective h)))) fun i j hij => by
      have h1 : f i < f j := lt_of_le_of_ne (toLinearExtension.monotone hij.le) fun h => hij.ne (hf h)
      have h2 : e (f i) < e (f j) := e.lt_iff_lt.2 h1
      exact_mod_cast h2
  exact Nat.card_pos_iff.2 ⟨⟨g⟩, inferInstance⟩

lemma Z_pos {S : Set M} (hS : S.Finite) : 0 < Z S :=
  div_pos (by exact_mod_cast numExt_pos hS) (by positivity)

/-- The insertion of a point does not decrease the number of linear extensions. -/
lemma numExt_le_insert {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) :
    numExt S ≤ numExt (insert x S) := by
  classical
  have := hS.fintype
  have hI : (insert x S).Finite := hS.insert x
  have : Finite ↥(insert x S) := hI
  -- `x` comes just after the last of the elements below it
  let kx : Ext S → ℕ := fun g => Finset.univ.sup fun y : S => if (y : M) < x then 2 * (g.1 y : ℕ) + 2 else 0
  let key : Ext S → ↥(insert x S) → ℝ := fun g y =>
    ((if h : (y : M) ∈ S then 2 * (g.1 ⟨y, h⟩ : ℕ) + 1 else kx g : ℕ) : ℝ)
  have hyx : ∀ y : ↥(insert x S), (y : M) ∉ S → (y : M) = x := fun y h => y.2.resolve_right h
  have heven : ∀ g, ∃ k, kx g = 2 * k := by
    intro g
    refine Finset.sup_induction (p := fun n => ∃ k, n = 2 * k) ⟨0, rfl⟩ ?_ ?_
    · rintro a ⟨k, hk⟩ b ⟨l, hl⟩
      rcases max_choice a b with h | h
      · exact ⟨k, h.trans hk⟩
      · exact ⟨l, h.trans hl⟩
    · intro y _
      split_ifs
      · exact ⟨(g.1 y : ℕ) + 1, by ring⟩
      · exact ⟨0, rfl⟩
  have hinj : ∀ g, Function.Injective (key g) := by
    intro g y z h
    simp only [key, Nat.cast_inj] at h
    obtain ⟨k, hk⟩ := heven g
    by_cases hy : (y : M) ∈ S <;> by_cases hz : (z : M) ∈ S
    · rw [dite_eq_left hy, dite_eq_left hz] at h
      have : g.1 ⟨y, hy⟩ = g.1 ⟨z, hz⟩ := Fin.ext (by omega)
      have h9 := congrArg Subtype.val (g.1.injective this)
      exact Subtype.ext h9
    · rw [dite_eq_left hy, dite_eq_right hz] at h; omega
    · rw [dite_eq_right hy, dite_eq_left hz] at h; omega
    · exact Subtype.ext ((hyx y hy).trans (hyx z hz).symm)
  have hmono : ∀ g, ∀ y z : ↥(insert x S), y < z → key g y < key g z := by
    intro g y z hyz
    have hyz' : (y : M) < z := hyz
    simp only [key, Nat.cast_lt]
    by_cases hy : (y : M) ∈ S <;> by_cases hz : (z : M) ∈ S
    · rw [dite_eq_left hy, dite_eq_left hz]
      have : g.1 ⟨y, hy⟩ < g.1 ⟨z, hz⟩ := g.2 _ _ hyz'
      have : (g.1 ⟨y, hy⟩ : ℕ) < g.1 ⟨z, hz⟩ := this
      omega
    · rw [dite_eq_left hy, dite_eq_right hz]
      rw [hyx z hz] at hyz'
      have := Finset.le_sup (f := fun y : S => if (y : M) < x then 2 * (g.1 y : ℕ) + 2 else 0)
        (Finset.mem_univ ⟨y, hy⟩)
      simp only [hyz', ite_true] at this
      change _ < kx g
      have h' : 2 * (g.1 ⟨y, hy⟩ : ℕ) + 2 ≤ kx g := this
      omega
    · rw [dite_eq_right hy, dite_eq_left hz]
      rw [hyx y hy] at hyz'
      refine (Finset.sup_lt_iff (Nat.succ_pos _)).2 fun u _ => ?_
      split_ifs with hu
      · have : g.1 u < g.1 ⟨z, hz⟩ := g.2 _ _ (hu.trans hyz')
        have : (g.1 u : ℕ) < g.1 ⟨z, hz⟩ := this
        omega
      · omega
    · exact absurd ((hyx y hy).trans (hyx z hz).symm) hyz'.ne
  choose G hG using fun g => exists_ext hI (key g) (hinj g) (hmono g)
  refine Nat.card_le_card_of_injective G fun g g' h => Subtype.ext (ext_unique fun i j hij => ?_)
  let i' : ↥(insert x S) := ⟨i, Or.inr i.2⟩
  let j' : ↥(insert x S) := ⟨j, Or.inr j.2⟩
  have hk : ∀ g, key g i' < key g j' ↔ g.1 i < g.1 j := by
    intro g
    have e1 : key g i' = ((2 * (g.1 i : ℕ) + 1 : ℕ) : ℝ) := by
      simp only [key]; rw [dite_eq_left (show (i' : M) ∈ S from i.2)]
    have e2 : key g j' = ((2 * (g.1 j : ℕ) + 1 : ℕ) : ℝ) := by
      simp only [key]; rw [dite_eq_left (show (j' : M) ∈ S from j.2)]
    rw [e1, e2, Nat.cast_lt, Fin.lt_def]
    omega
  rw [← hk, ← hG, ← h, hG, hk]
  exact hij

/-- The insertion of a point multiplies the number of linear extensions by at most `|S| + 1`. -/
lemma numExt_insert_le {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) :
    numExt (insert x S) ≤ (S.ncard + 1) * numExt S := by
  classical
  have hI : (insert x S).Finite := hS.insert x
  have : Finite ↥(insert x S) := hI
  have : Finite S := hS
  have hc : (insert x S).ncard = S.ncard + 1 := ncard_insert_of_notMem hx hS
  let inc : S → ↥(insert x S) := fun y => ⟨y, Or.inr y.2⟩
  have hinc : Function.Injective inc := fun y z h => by
    have h9 := congrArg Subtype.val h
    exact Subtype.ext h9
  choose R hR using fun g : Ext (insert x S) => exists_ext hS (fun y => ((g.1 (inc y) : ℕ) : ℝ))
    (fun y z h => hinc (g.1.injective (Fin.ext (Nat.cast_injective h))))
    (fun y z h => by exact_mod_cast g.2 (inc y) (inc z) h)
  let x' : ↥(insert x S) := ⟨x, Or.inl rfl⟩
  have hinj : Function.Injective fun g : Ext (insert x S) => (g.1 x', R g) := by
    intro g g' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    -- the sets of ranks used by `S` agree, so the restrictions agree
    let A : (g : Ext (insert x S)) → S → {k : Fin (insert x S).ncard // k ≠ g.1 x'} := fun g y =>
      ⟨g.1 (inc y), fun h => hx (by
        have := congrArg Subtype.val (g.1.injective h)
        exact (show (y : M) = x from this) ▸ y.2)⟩
    have hsur : ∀ g, Function.Surjective (A g) := by
      rintro g ⟨k, hk⟩
      obtain ⟨y, rfl⟩ := g.1.surjective k
      rcases y.2 with h | h
      · exact absurd (congrArg g.1 (Subtype.ext h : y = x')) hk
      · exact ⟨⟨y, h⟩, rfl⟩
    have hAi : ∀ g, Function.Injective (A g) := fun g y z h =>
      hinc (g.1.injective (congrArg Subtype.val h))
    let e := Equiv.ofBijective (A g) ⟨hAi g, hsur g⟩
    let e' := (Equiv.ofBijective (A g') ⟨hAi g', hsur g'⟩).trans
      (Equiv.subtypeEquivRight (q := fun k => k ≠ g.1 x') fun k => by rw [h1])
    have he : ∀ y z, e y < e z → e' y < e' z := by
      intro y z hyz
      have a1 : g.1 (inc y) < g.1 (inc z) := hyz
      have a2 := (hR g y z).2 (by exact_mod_cast a1)
      rw [h2] at a2
      have a3 : g'.1 (inc y) < g'.1 (inc z) := by exact_mod_cast (hR g' y z).1 a2
      exact a3
    have hee : e = e' := by
      have hm : StrictMono (e.symm.trans e') := fun a b hab => by
        have := he (e.symm a) (e.symm b) (by simpa using hab)
        simpa using this
      have h3 : (hm.orderIsoOfSurjective _ (e.symm.trans e').surjective) = OrderIso.refl _ :=
        Subsingleton.elim _ _
      ext1 i
      have h4 := congrArg (fun q => q (e i)) h3
      simp only [StrictMono.coe_orderIsoOfSurjective, Equiv.trans_apply, Equiv.symm_apply_apply,
        OrderIso.refl_apply] at h4
      exact h4.symm
    refine Subtype.ext (Equiv.ext fun y => ?_)
    rcases y.2 with h | h
    · rw [(Subtype.ext h : y = x')]; exact h1
    · exact congrArg Subtype.val (congrArg (fun q => q ⟨y, h⟩) hee)
  refine (Nat.card_le_card_of_injective _ hinj).trans ?_
  rw [Nat.card_prod, Nat.card_fin, hc]; rfl

/-- **Insertion**, lower bound. -/
lemma Z_le_insert {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) :
    Z S / (S.ncard + 1) ≤ Z (insert x S) := by
  rw [Z, Z, ncard_insert_of_notMem hx hS, div_div, Nat.factorial_succ]
  push_cast
  rw [mul_comm ((S.ncard)! : ℝ)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast numExt_le_insert hS hx) (by positivity)

/-- **Insertion**, upper bound. -/
lemma Z_insert_le {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) : Z (insert x S) ≤ Z S := by
  rw [Z, Z, ncard_insert_of_notMem hx hS, div_le_div_iff₀ (by positivity) (by positivity),
    Nat.factorial_succ]
  have := numExt_insert_le hS hx
  have : (numExt (insert x S) : ℝ) ≤ (S.ncard + 1) * numExt S := by exact_mod_cast this
  push_cast
  nlinarith [show (0 : ℝ) < (S.ncard)! by positivity]

/-- `Z` decreases when points are added. -/
lemma Z_anti {S T : Set M} (hT : T.Finite) (h : S ⊆ T) : Z T ≤ Z S := by
  have hS := hT.subset h
  obtain ⟨U, rfl⟩ : ∃ U, T = U ∪ S := ⟨T, (union_eq_self_of_subset_right h).symm⟩
  have hU : U.Finite := hT.subset subset_union_left
  clear h
  induction U, hU using Set.Finite.induction_on with
  | empty => rw [empty_union]
  | @insert a U _ hU ih =>
    rw [insert_union] at hT ⊢
    have hT' := hT.subset (subset_insert _ _)
    by_cases ha : a ∈ U ∪ S
    · rw [insert_eq_of_mem ha]; exact ih hT'
    · exact (Z_insert_le hT' ha).trans (ih hT')

lemma Z_le_one {S : Set M} (hS : S.Finite) : Z S ≤ 1 := by
  have h := Z_anti hS (empty_subset S)
  refine h.trans ?_
  have : numExt (∅ : Set M) ≤ 1 := by
    have : Subsingleton (Ext (∅ : Set M)) := ⟨fun a b => Subtype.ext (Equiv.ext fun i => i.2.elim)⟩
    exact Finite.card_le_one_iff_subsingleton.2 this
  rw [Z, ncard_empty, Nat.factorial_zero, Nat.cast_one, div_one]
  exact_mod_cast this

/-- `1 / n! ≤ Z ≤ 1`. -/
lemma abs_log_Z_le {S : Set M} (hS : S.Finite) : |Real.log (Z S)| ≤ (S.ncard : ℝ) ^ 2 := by
  have h1 := Z_pos hS
  rw [abs_of_nonpos (Real.log_nonpos h1.le (Z_le_one hS)), neg_le]
  have h2 : ((S.ncard)! : ℝ)⁻¹ ≤ Z S := by
    rw [Z, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast numExt_pos hS) (by positivity)
  refine le_trans ?_ (Real.log_le_log (by positivity) h2)
  rw [Real.log_inv, neg_le_neg_iff]
  rcases Nat.eq_zero_or_pos S.ncard with h | h
  · simp [h]
  have h3 : ((S.ncard)! : ℝ) ≤ (S.ncard : ℝ) ^ S.ncard := by exact_mod_cast Nat.factorial_le_pow _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : Real.log S.ncard ≤ S.ncard := (Real.log_le_sub_one_of_pos (by exact_mod_cast h)).trans
    (by linarith)
  nlinarith [show (0 : ℝ) ≤ S.ncard by positivity]

end UniverseBirth
