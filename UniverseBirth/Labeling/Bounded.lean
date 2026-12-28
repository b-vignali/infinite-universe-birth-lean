/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import UniverseBirth.Volume.IndependentBoxes

/-!
# Increasing labelings between two bounds

`Zb S l s` is the volume of the increasing labelings `f` of the finite set `S` with `l ≤ f ≤ s`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Nat Pointwise

namespace UniverseBirth

variable {M : Type*} [PartialOrder M]

omit [PartialOrder M] in
lemma box_subset {S : Set M} {J : Type*} (β : S → J) (j : J) :
    {x : M | ∃ h : x ∈ S, β ⟨x, h⟩ = j} ⊆ S := by
  rintro x ⟨h, -⟩; exact h

/-- A family of labelings, one for each box. -/
theorem volume_family {S : Set M} [Fintype S] {J : Type*} [Fintype J] (β : S → J) (a w : J → ℝ)
    (hw : ∀ j, 0 < w j) :
    volume {f : S → ℝ | (∀ x, a (β x) ≤ f x ∧ f x ≤ a (β x) + w (β x)) ∧
        ∀ x y : S, x ≤ y → β x = β y → f x ≤ f y} =
      ENNReal.ofReal (∏ j, w j ^ {x : M | ∃ h : x ∈ S, β ⟨x, h⟩ = j}.ncard *
        Z {x : M | ∃ h : x ∈ S, β ⟨x, h⟩ = j}) := by
  classical
  let B : J → Set M := fun j => {x : M | ∃ h : x ∈ S, β ⟨x, h⟩ = j}
  have hB : ∀ j, (B j).Finite := fun j => S.toFinite.subset fun x hx => hx.1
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
  have hval : ∀ (f : S → ℝ) (j : J) (x : B j), Ψ (Φ f) j x = f ⟨x, x.2.1⟩ := fun f j x => rfl
  have hset : {f : S → ℝ | (∀ x, a (β x) ≤ f x ∧ f x ≤ a (β x) + w (β x)) ∧
        ∀ x y : S, x ≤ y → β x = β y → f x ≤ f y} =
      (Ψ ∘ Φ) ⁻¹' (Set.pi univ fun j => labelings (B j) (a j) (a j + w j)) := by
    ext f
    constructor
    · rintro ⟨h1, h2⟩ j -
      refine ⟨fun x => ?_, fun x y hxy => ?_⟩
      · have h3 := h1 ⟨x, x.2.1⟩
        rw [x.2.2] at h3
        exact h3
      · exact h2 ⟨x, x.2.1⟩ ⟨y, y.2.1⟩ hxy (x.2.2.trans y.2.2.symm)
    · intro hf
      have hf' : ∀ j, Ψ (Φ f) j ∈ labelings (B j) (a j) (a j + w j) := fun j => hf j (mem_univ j)
      refine ⟨fun x => (hf' (β x)).1 ⟨x, x.2, rfl⟩, fun x y hxy h => ?_⟩
      exact (hf' (β y)).2 ⟨x, x.2, h⟩ ⟨y, y.2, rfl⟩ hxy
  rw [hset, (hΨ.comp hΦ).measure_preimage_emb
      (Ψ.measurableEmbedding.comp Φ.measurableEmbedding), volume_pi_pi,
      ENNReal.ofReal_prod_of_nonneg fun j _ =>
      mul_nonneg (pow_nonneg (hw j).le _) (Z_pos (hB j)).le]
  exact Finset.prod_congr rfl fun j _ => volume_labelings (B j) (a j) (hw j)

/-- Increasing labelings between `l` and `s`. -/
def between (S : Set M) (l s : M → ℝ) : Set (S → ℝ) :=
  {f | (∀ i : S, l i ≤ f i ∧ f i ≤ s i) ∧ ∀ i j, i ≤ j → f i ≤ f j}

/-- The volume of the set of increasing labelings between `l` and `s`. -/
noncomputable def Zb (S : Set M) (l s : M → ℝ) : ℝ :=
  open Classical in if h : S.Finite then
    haveI := h.fintype; (volume (between S l s)).toReal else 0

lemma Zb_eq (S : Set M) [i : Fintype S] (l s : M → ℝ) :
    Zb S l s = (volume (between S l s)).toReal := by
  have h : S.Finite := toFinite S
  rw [Zb, dite_eq_left h]
  have : h.fintype = i := Subsingleton.elim _ _
  rw [this]

lemma volume_between_lt_top (S : Set M) [Fintype S] (l s : M → ℝ) :
    volume (between S l s) < ∞ := by
  refine lt_of_le_of_lt (measure_mono (t := Set.pi univ fun i : S => Icc (l i) (s i))
    fun f hf i _ => hf.1 i) ?_
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun i _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

lemma ofReal_Zb (S : Set M) [Fintype S] (l s : M → ℝ) :
    ENNReal.ofReal (Zb S l s) = volume (between S l s) := by
  rw [Zb_eq, ENNReal.ofReal_toReal (volume_between_lt_top S l s).ne]

lemma Zb_nonneg (S : Set M) (l s : M → ℝ) : 0 ≤ Zb S l s := by
  unfold Zb; split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma measurableSet_between (S : Set M) [Fintype S] (l s : M → ℝ) :
    MeasurableSet (between S l s) := by
  have : between S l s = (⋂ i : S, {f | l i ≤ f i} ∩ {f | f i ≤ s i}) ∩
      ⋂ i : S, ⋂ j : S, ⋂ _ : i ≤ j, {f | f i ≤ f j} := by
    ext f; simp [between]
  rw [this]
  refine (MeasurableSet.iInter fun i => ?_).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
  · exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)
  · exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

/-- Labels restricted to a smaller interval. -/
lemma Zb_mono {S : Set M} {l s l' s' : M → ℝ} (hl : ∀ x ∈ S, l' x ≤ l x)
    (hs : ∀ x ∈ S, s x ≤ s' x) : Zb S l s ≤ Zb S l' s' := by
  by_cases h : S.Finite
  · have := h.fintype
    rw [Zb_eq, Zb_eq]
    refine ENNReal.toReal_mono (volume_between_lt_top _ _ _).ne (measure_mono ?_)
    exact fun f hf => ⟨fun i => ⟨(hl i i.2).trans (hf.1 i).1, (hf.1 i).2.trans (hs i i.2)⟩, hf.2⟩
  · simp [Zb, h]

/-- **Deletion** of points does not decrease the volume. -/
lemma Zb_anti {S T : Set M} (hS : S.Finite) (h : T ⊆ S) {l s : M → ℝ} (hl : ∀ x, 0 ≤ l x)
    (hs : ∀ x, s x ≤ 1) : Zb S l s ≤ Zb T l s := by
  classical
  have := hS.fintype
  have := (hS.subset h).fintype
  rw [Zb_eq, Zb_eq]
  refine ENNReal.toReal_mono (volume_between_lt_top _ _ _).ne ?_
  let p : S → Prop := fun i => (i : M) ∈ T
  let e : {i : S // p i} ≃ T :=
    { toFun := fun i => ⟨i, i.2⟩, invFun := fun i => ⟨⟨i, h i.2⟩, i.2⟩
      left_inv := fun i => rfl, right_inv := fun i => rfl }
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : S => ℝ) p
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : T => ℝ) e
  let A : Set ({i : S // p i} → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) e) ⁻¹' between T l s
  have hA : volume A = volume (between T l s) :=
    h2.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _) _
  have hsub : between S l s ⊆ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S => ℝ) p) ⁻¹'
      (A ×ˢ Set.pi univ fun _ => Icc (0 : ℝ) 1) := by
    intro f hf
    refine ⟨?_, fun i _ => ⟨(hl _).trans (hf.1 i).1, (hf.1 i).2.trans (hs _)⟩⟩
    have hv : ∀ i : T, MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) e
        (fun i : {i : S // p i} => f i) i = f ⟨i, h i.2⟩ := fun i => rfl
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · exact hf.1 ⟨i, h i.2⟩
    · exact hf.2 ⟨i, h i.2⟩ ⟨j, h j.2⟩ hij
  refine (measure_mono hsub).trans ?_
  rw [h1.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _), Measure.volume_eq_prod,
    Measure.prod_prod, hA, volume_pi_pi]
  simp

/-! ### Log-concavity -/

/-- The Brunn–Minkowski inequality in `ℝ^ι`, from TauCeti. -/
lemma brunn_minkowski {ι : Type*} [Fintype ι] {A B : Set (ι → ℝ)} (hB : MeasurableSet B)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    volume A ^ (1 - θ) * volume B ^ θ ≤ volume ((1 - θ) • A + θ • B) := by
  have hp := PiLp.volume_preserving_ofLp ι
  have hv : ∀ A : Set (ι → ℝ), volume ((WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) ⁻¹' A)
      = volume A := fun A =>
    hp.measure_preimage_emb (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding A
  have h2 := TauCeti.volume_rpow_mul_volume_rpow_le (E := EuclideanSpace ℝ ι)
    (A := WithLp.ofLp ⁻¹' A) (B := WithLp.ofLp ⁻¹' B)
    (hp.measurable hB).nullMeasurableSet h0 h1
  rw [hv, hv] at h2
  refine h2.trans (le_of_le_of_eq (measure_mono ?_) (hv _))
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨_, ⟨a.ofLp, ha, rfl⟩, _, ⟨b.ofLp, hb, rfl⟩, rfl⟩

/-- `log Zb` is a concave function of the bounds. -/
lemma concaveOn_log_Zb {S : Set M} (hS : S.Finite) :
    ConcaveOn ℝ {p : (M → ℝ) × (M → ℝ) | 0 < Zb S p.1 p.2} fun p => Real.log (Zb S p.1 p.2) := by
  have := hS.fintype
  have key : ∀ p : (M → ℝ) × (M → ℝ), 0 < Zb S p.1 p.2 → ∀ q : (M → ℝ) × (M → ℝ),
      0 < Zb S q.1 q.2 → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      Zb S p.1 p.2 ^ a * Zb S q.1 q.2 ^ b ≤ Zb S (a • p + b • q).1 (a • p + b • q).2 := by
    intro p hp q hq a b ha hb hab
    have h1 := brunn_minkowski (A := between S p.1 p.2) (measurableSet_between S q.1 q.2) hb
      (by linarith)
    rw [show 1 - b = a by linarith] at h1
    have h2 : a • between S p.1 p.2 + b • between S q.1 q.2 ⊆
        between S (a • p + b • q).1 (a • p + b • q).2 := by
      rintro _ ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
      · exact add_le_add (mul_le_mul_of_nonneg_left (hf.1 i).1 ha.le)
          (mul_le_mul_of_nonneg_left (hg.1 i).1 hb.le)
      · exact add_le_add (mul_le_mul_of_nonneg_left (hf.1 i).2 ha.le)
          (mul_le_mul_of_nonneg_left (hg.1 i).2 hb.le)
      · exact add_le_add (mul_le_mul_of_nonneg_left (hf.2 i j hij) ha.le)
          (mul_le_mul_of_nonneg_left (hg.2 i j hij) hb.le)
    have h3 := h1.trans (measure_mono h2)
    rw [← ofReal_Zb, ← ofReal_Zb, ← ofReal_Zb, ENNReal.ofReal_rpow_of_pos hp,
      ENNReal.ofReal_rpow_of_pos hq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (Zb_nonneg _ _ _)).1 h3
  have hpos : ∀ p : (M → ℝ) × (M → ℝ), 0 < Zb S p.1 p.2 → ∀ q : (M → ℝ) × (M → ℝ),
      0 < Zb S q.1 q.2 → ∀ a b : ℝ, 0 < Zb S p.1 p.2 ^ a * Zb S q.1 q.2 ^ b :=
    fun p hp q hq a b => mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _)
  refine concaveOn_iff_forall_pos.2 ⟨convex_iff_forall_pos.2 fun p hp q hq a b ha hb hab =>
    (hpos p hp q hq a b).trans_le (key p hp q hq a b ha hb hab), fun p hp q hq a b ha hb hab => ?_⟩
  have hp' : 0 < Zb S p.1 p.2 := hp
  have hq' : 0 < Zb S q.1 q.2 := hq
  have h1 := Real.log_le_log (hpos p hp q hq a b) (key p hp q hq a b ha hb hab)
  rw [Real.log_mul (Real.rpow_pos_of_pos hp' _).ne' (Real.rpow_pos_of_pos hq' _).ne',
    Real.log_rpow hp', Real.log_rpow hq'] at h1
  exact h1

/-- **Averages of bounds** (Brunn–Minkowski). -/
lemma sum_log_Zb_le {S : Set M} (hS : S.Finite) {ι : Type*} (t : Finset ι) {w : ι → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {l s : ι → M → ℝ}
    (hp : ∀ i ∈ t, 0 < Zb S (l i) (s i)) :
    ∑ i ∈ t, w i * Real.log (Zb S (l i) (s i)) ≤
      Real.log (Zb S (∑ i ∈ t, w i • l i) (∑ i ∈ t, w i • s i)) := by
  have h := (concaveOn_log_Zb hS).le_map_sum (t := t) (w := w) (p := fun i => (l i, s i)) h0 h1 hp
  simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_sum, Prod.snd_sum] at h
  exact h

/-! ### Insertion between bounds that are multiples of `1/m` -/

section Insertion

variable {m : ℕ}

/-- The labelings whose integer parts are given by `c`. -/
def cell (S : Set M) (c : S → Fin m) : Set (S → ℝ) :=
  {f | (∀ x, ((c x : ℕ) : ℝ) / m ≤ f x ∧ f x ≤ ((c x : ℕ) : ℝ) / m + 1 / m) ∧
    ∀ x y : S, x ≤ y → c x = c y → f x ≤ f y}

/-- The volume of a cell. -/
noncomputable def cellVol (S : Set M) (c : S → Fin m) : ℝ :=
  ∏ j, (1 / m : ℝ) ^ {x : M | ∃ h : x ∈ S, c ⟨x, h⟩ = j}.ncard * Z {x : M | ∃ h : x ∈ S, c ⟨x, h⟩ = j}

lemma volume_cell (hm : 0 < m) (S : Set M) [Fintype S] (c : S → Fin m) :
    volume (cell S c) = ENNReal.ofReal (cellVol S c) :=
  volume_family c (fun j => ((j : ℕ) : ℝ) / m) (fun _ => 1 / m) fun _ => by positivity

/-- The admissible integer parts. -/
def IsCode (S : Set M) (lc sc : M → ℕ) (c : S → Fin m) : Prop :=
  (∀ x y : S, x ≤ y → c x ≤ c y) ∧ ∀ x : S, lc x ≤ c x ∧ (c x : ℕ) + 1 ≤ sc x

/-- The integer part of the label of a new point. -/
noncomputable def newCode {S : Set M} [Fintype S] (lc : M → ℕ) (x : M) (c : S → Fin m) : ℕ :=
  open Classical in max (lc x) (Finset.univ.sup fun y : S => if (y : M) < x then (c y : ℕ) else 0)

lemma newCode_le {S : Set M} [Fintype S] {lc : M → ℕ} {x : M} {c : S → Fin m} {k : ℕ}
    (h1 : lc x ≤ k) (h2 : ∀ y : S, (y : M) < x → (c y : ℕ) ≤ k) : newCode lc x c ≤ k := by
  refine max_le h1 (Finset.sup_le fun y _ => ?_)
  split_ifs with h
  · exact h2 y h
  · exact Nat.zero_le _

lemma le_newCode {S : Set M} [Fintype S] {lc : M → ℕ} {x : M} {c : S → Fin m} (y : S)
    (h : (y : M) < x) : (c y : ℕ) ≤ newCode lc x c := by
  classical
  refine le_trans ?_ (le_max_right _ _)
  have := Finset.le_sup (f := fun y : S => if (y : M) < x then (c y : ℕ) else 0) (Finset.mem_univ y)
  simpa [h] using this

/-- **Insertion between bounds**, lower bound. -/
theorem Zb_le_insert {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) (hm : 0 < m)
    {lc sc : M → ℕ} (hl : Monotone lc) (hs : Monotone sc) (hls : ∀ y, lc y + 1 ≤ sc y)
    (hsm : ∀ y, sc y ≤ m) :
    1 / m / (S.ncard + 1) * Zb S (fun y => lc y / m) (fun y => sc y / m) ≤
      Zb (insert x S) (fun y => lc y / m) (fun y => sc y / m) := by
  classical
  have := hS.fintype
  have hI : (insert x S).Finite := hS.insert x
  have := hI.fintype
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let C : Finset (S → Fin m) := Finset.univ.filter fun c => IsCode S lc sc c
  -- the labelings of `S` are covered by the cells
  have h1 : volume (between S (fun y => (lc y : ℝ) / m) (fun y => (sc y : ℝ) / m)) ≤
      ∑ c ∈ C, ENNReal.ofReal (cellVol S c) := by
    have hcov : between S (fun y => (lc y : ℝ) / m) (fun y => (sc y : ℝ) / m) ⊆
        ⋃ c ∈ C, cell S c := by
      intro f hf
      have hlt : ∀ y : S, min ⌊m * f y⌋₊ (sc y - 1) < m := fun y =>
        (min_le_right _ _).trans_lt (by have := hls y; have := hsm y; omega)
      have hf0 : ∀ y : S, 0 ≤ (m : ℝ) * f y := fun y =>
        mul_nonneg hm'.le (le_trans (by positivity) (hf.1 y).1)
      refine mem_iUnion₂.2 ⟨fun y => ⟨min ⌊m * f y⌋₊ (sc y - 1), hlt y⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y z hyz => ?_, fun y => ⟨?_, ?_⟩⟩, fun y => ⟨?_, ?_⟩,
        fun y z hyz _ => hf.2 y z hyz⟩
      · exact min_le_min (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (hf.2 y z hyz) hm'.le))
          (Nat.sub_le_sub_right (hs hyz) 1)
      · refine le_min (Nat.le_floor ?_) (by have := hls y; omega)
        have := (hf.1 y).1
        rwa [div_le_iff₀ hm', mul_comm] at this
      · have := hls y
        have := min_le_right ⌊m * f y⌋₊ (sc y - 1)
        change min _ _ + 1 ≤ _
        omega
      · rw [div_le_iff₀ hm', mul_comm]
        refine le_trans ?_ (Nat.floor_le (hf0 y))
        exact_mod_cast min_le_left _ _
      · rw [← add_div, le_div_iff₀ hm', mul_comm]
        change _ ≤ ((min ⌊m * f y⌋₊ (sc y - 1) : ℕ) : ℝ) + 1
        rcases min_choice ⌊m * f y⌋₊ (sc y - 1) with h | h
        · rw [h]; exact (Nat.lt_floor_add_one _).le
        · rw [h]
          have h3 := (hf.1 y).2
          rw [le_div_iff₀ hm', mul_comm] at h3
          have h4 : ((sc y : ℕ) : ℝ) = ((sc y - 1 : ℕ) : ℝ) + 1 := by
            have := hls y
            exact_mod_cast (show sc y = sc y - 1 + 1 by omega)
          rwa [h4] at h3
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun c _ => volume_cell hm S c
  -- extension of the codes
  have hcm : ∀ c ∈ C, newCode lc x c + 1 ≤ sc x := by
    intro c hc
    have hc' := (Finset.mem_filter.1 hc).2
    have : newCode lc x c ≤ sc x - 1 := newCode_le (by have := hls x; omega) fun y hy => by
      have h2 := (hc'.2 y).2
      have h3 := hs hy.le
      omega
    have := hls x
    omega
  let ext : (S → Fin m) → (↥(insert x S) → Fin m) := fun c y =>
    if h : (y : M) ∈ S then c ⟨y, h⟩ else ⟨min (newCode lc x c) (m - 1), by omega⟩
  have hext1 : ∀ c, ∀ y : S, ext c ⟨y, Or.inr y.2⟩ = c y := fun c y => by
    simp only [ext]; rw [dite_eq_left y.2]
  have hext2 : ∀ c ∈ C, ∀ y : ↥(insert x S), (y : M) ∉ S → ((ext c y : Fin m) : ℕ) = newCode lc x c := by
    intro c hc y hy
    simp only [ext]; rw [dite_eq_right hy]
    have := hcm c hc; have := hsm x
    exact min_eq_left (by omega)
  have hyx : ∀ y : ↥(insert x S), (y : M) ∉ S → (y : M) = x := fun y h => y.2.resolve_right h
  have hinj : ∀ c c', ext c = ext c' → c = c' := fun c c' h => funext fun y => by
    rw [← hext1 c y, ← hext1 c' y, h]
  have hcode : ∀ c ∈ C, IsCode (insert x S) lc sc (ext c) := by
    intro c hc
    have hc' := (Finset.mem_filter.1 hc).2
    refine ⟨fun y z hyz => ?_, fun y => ?_⟩
    · have hyz' : (y : M) ≤ z := hyz
      rw [Fin.le_def]
      by_cases hy : (y : M) ∈ S <;> by_cases hz : (z : M) ∈ S
      · have e1 := hext1 c ⟨y, hy⟩; have e2 := hext1 c ⟨z, hz⟩
        change ext c y = _ at e1; change ext c z = _ at e2
        rw [e1, e2]; exact hc'.1 _ _ hyz'
      · have e1 := hext1 c ⟨y, hy⟩
        change ext c y = _ at e1
        rw [e1, hext2 c hc z hz]
        refine le_newCode _ (lt_of_le_of_ne ?_ ?_)
        · exact hyz'.trans_eq (hyx z hz)
        · intro h; exact hx (h ▸ hy)
      · have e2 := hext1 c ⟨z, hz⟩
        change ext c z = _ at e2
        rw [e2, hext2 c hc y hy]
        have hxz : x ≤ z := (hyx y hy).symm.trans_le hyz'
        exact newCode_le ((hl hxz).trans (hc'.2 ⟨z, hz⟩).1) fun u hu => hc'.1 _ _ (hu.le.trans hxz)
      · rw [hext2 c hc y hy, hext2 c hc z hz]
    · by_cases hy : (y : M) ∈ S
      · have e1 := hext1 c ⟨y, hy⟩
        change ext c y = _ at e1
        rw [e1]; exact hc'.2 ⟨y, hy⟩
      · rw [hext2 c hc y hy, hyx y hy]
        exact ⟨le_max_left _ _, hcm c hc⟩
  -- the cells of the larger set
  have h2 : ∑ c ∈ C, ENNReal.ofReal (cellVol (insert x S) (ext c)) ≤
      volume (between (insert x S) (fun y => (lc y : ℝ) / m) (fun y => (sc y : ℝ) / m)) := by
    have hsub : ⋃ c ∈ C, cell (insert x S) (ext c) ⊆
        between (insert x S) (fun y => (lc y : ℝ) / m) (fun y => (sc y : ℝ) / m) := by
      refine iUnion₂_subset fun c hc f hf => ⟨fun y => ⟨?_, ?_⟩, fun y z hyz => ?_⟩
      · refine le_trans (div_le_div_of_nonneg_right ?_ hm'.le) (hf.1 y).1
        exact_mod_cast ((hcode c hc).2 y).1
      · refine (hf.1 y).2.trans ?_
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hm'.le
        exact_mod_cast ((hcode c hc).2 y).2
      · rcases ((hcode c hc).1 y z hyz).eq_or_lt with h | h
        · exact hf.2 y z hyz h
        · refine (hf.1 y).2.trans (le_trans ?_ (hf.1 z).1)
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hm'.le
          exact_mod_cast h
    have hdis : (C : Set (S → Fin m)).Pairwise
        (Function.onFun (AEDisjoint volume) fun c => cell (insert x S) (ext c)) := by
      intro c _ c' _ hcc'
      have hne : ext c ≠ ext c' := fun h => hcc' (hinj _ _ h)
      obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
      let k : ℕ := max (ext c y) (ext c' y)
      refine measure_mono_null (t := {f : ↥(insert x S) → ℝ | f y = (k : ℝ) / m}) ?_
        (Measure.pi_hyperplane (fun _ => volume) y _)
      rintro f ⟨hf, hf'⟩
      have a1 := hf.1 y; have a2 := hf'.1 y
      rw [← add_div] at a1 a2
      have hne' : ((ext c y : Fin m) : ℕ) ≠ ext c' y := fun h => hy (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with h | h
      · have hk : k = ext c' y := max_eq_right h.le
        refine le_antisymm (a1.2.trans ?_) ?_
        · rw [hk]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) hm'.le
        · rw [hk]; exact a2.1
      · have hk : k = ext c y := max_eq_left h.le
        refine le_antisymm (a2.2.trans ?_) ?_
        · rw [hk]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) hm'.le
        · rw [hk]; exact a1.1
    have hmeas : ∀ c ∈ C, NullMeasurableSet (cell (insert x S) (ext c)) volume := by
      intro c _
      refine MeasurableSet.nullMeasurableSet ?_
      have : cell (insert x S) (ext c) = (⋂ y, {f | ((ext c y : ℕ) : ℝ) / m ≤ f y} ∩
          {f | f y ≤ ((ext c y : ℕ) : ℝ) / m + 1 / m}) ∩
          ⋂ y, ⋂ z, ⋂ _ : y ≤ z, ⋂ _ : ext c y = ext c z, {f | f y ≤ f z} := by
        ext f; simp only [cell, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [this]
      refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
      · exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (measurable_pi_apply i) measurable_const)
      · exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    rw [measure_biUnion_finset₀ hdis hmeas]
    exact Finset.sum_congr rfl fun c _ => (volume_cell hm _ _).symm
  -- comparison cell by cell
  have h3 : ∀ c ∈ C, 1 / m / (S.ncard + 1) * cellVol S c ≤ cellVol (insert x S) (ext c) := by
    intro c hc
    let k : Fin m := ext c ⟨x, Or.inl rfl⟩
    have hBj : ∀ j ≠ k, {y : M | ∃ h : y ∈ insert x S, ext c ⟨y, h⟩ = j} =
        {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = j} := by
      intro j hj
      ext y
      constructor
      · rintro ⟨h, hy⟩
        rcases h with rfl | h
        · exact absurd hy.symm hj
        · exact ⟨h, (hext1 c ⟨y, h⟩).symm.trans hy⟩
      · rintro ⟨h, hy⟩
        exact ⟨Or.inr h, (hext1 c ⟨y, h⟩).trans hy⟩
    have hBk : {y : M | ∃ h : y ∈ insert x S, ext c ⟨y, h⟩ = k} =
        insert x {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = k} := by
      ext y
      constructor
      · rintro ⟨h, hy⟩
        rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr ⟨h, (hext1 c ⟨y, h⟩).symm.trans hy⟩
      · rintro (rfl | ⟨h, hy⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr h, (hext1 c ⟨y, h⟩).trans hy⟩
    have hfin : ∀ j, {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = j}.Finite := fun j =>
      hS.subset (box_subset _ _)
    have hxk : x ∉ {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = k} := fun h => hx h.choose
    rw [cellVol, cellVol, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun j => (1 / m : ℝ) ^ {y : M | ∃ h : y ∈ insert x S,
        ext c ⟨y, h⟩ = j}.ncard * Z {y : M | ∃ h : y ∈ insert x S, ext c ⟨y, h⟩ = j})
        (Finset.mem_univ k), ← mul_assoc]
    have hP : ∏ j ∈ Finset.univ.erase k, (1 / m : ℝ) ^ {y : M | ∃ h : y ∈ insert x S,
        ext c ⟨y, h⟩ = j}.ncard * Z {y : M | ∃ h : y ∈ insert x S, ext c ⟨y, h⟩ = j} =
        ∏ j ∈ Finset.univ.erase k, (1 / m : ℝ) ^ {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = j}.ncard *
          Z {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = j} :=
      Finset.prod_congr rfl fun j hj => by rw [hBj j (Finset.ne_of_mem_erase hj)]
    rw [hP]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ =>
      mul_nonneg (by positivity) (Z_pos (hfin j)).le)
    rw [hBk, ncard_insert_of_notMem hxk (hfin k), pow_succ]
    have h4 := Z_le_insert (hfin k) hxk
    have h5 : (({y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = k}.ncard : ℕ) : ℝ) ≤ S.ncard := by
      exact_mod_cast ncard_le_ncard (box_subset _ _) hS
    have h6 : Z {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = k} / (S.ncard + 1) ≤
        Z (insert x {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = k}) :=
      (div_le_div_of_nonneg_left (Z_pos (hfin k)).le (by positivity) (by linarith)).trans h4
    calc _ = (1 / m : ℝ) ^ {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = k}.ncard * (1 / m) *
          (Z {y : M | ∃ h : y ∈ S, c ⟨y, h⟩ = k} / (S.ncard + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  have hq : (0 : ℝ) ≤ 1 / m / (S.ncard + 1) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (Zb_nonneg _ _ _), ENNReal.ofReal_mul hq, ofReal_Zb,
    ofReal_Zb]
  refine le_trans ?_ h2
  refine (mul_le_mul_right h1 _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c hc => by
    rw [← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_le_ofReal (h3 c hc)

end Insertion

end UniverseBirth
