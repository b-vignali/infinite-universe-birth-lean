/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.LimitMeasure

/-!
# Assembly of order-invariant measures

A countable union of infinite down-sets, in each of which every element is incomparable to finitely
many others, carries a faithful order-invariant measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace UniverseBirth

open Classical

variable {P : Type*} [PartialOrder P]

/-! ### Enumerations compatible with the order -/

/-- In a countable order with finite pasts there is an injective strictly increasing map to `ℕ`. -/
lemma exists_key [Countable P] (hf : ∀ x : P, (Iic x).Finite) :
    ∃ K : P → ℕ, Function.Injective K ∧ StrictMono K := by
  obtain ⟨e, he⟩ := exists_injective_nat P
  let S : P → Finset ℕ := fun x => (hf x).toFinset.image e
  have hS : ∀ x y, S x ⊆ S y ↔ x ≤ y := by
    intro x y
    constructor
    · intro h
      have : e x ∈ S y := h (Finset.mem_image_of_mem e ((hf x).mem_toFinset.2 self_mem_Iic))
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 this
      exact he hzx ▸ (hf y).mem_toFinset.1 hz
    · intro h
      exact Finset.image_subset_image fun z hz =>
        (hf y).mem_toFinset.2 (((hf x).mem_toFinset.1 hz : z ≤ x).trans h)
  refine ⟨fun x => ∑ i ∈ S x, 2 ^ i, ?_, ?_⟩
  · intro x y h
    have h' : S x = S y := Finset.geomSum_injective le_rfl h
    exact le_antisymm ((hS x y).1 h'.le) ((hS y x).1 h'.ge)
  · intro x y h
    refine Finset.sum_lt_sum_of_subset ((hS x y).2 h.le) (i := e y) ?_ ?_ (by positivity)
      fun _ _ _ => by positivity
    · exact Finset.mem_image_of_mem e ((hf y).mem_toFinset.2 self_mem_Iic)
    · intro hy
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hy
      exact h.not_ge (he hzy ▸ (hf x).mem_toFinset.1 hz)

/-- An infinite down-set is the increasing union of down-sets with `0, 1, 2, …` elements. -/
lemma exists_filtration [Countable P] (hf : ∀ x : P, (Iic x).Finite) {Y : Set P} (hY : Y.Infinite)
    (hl : IsLowerSet Y) : ∃ A : ℕ → Finset P, (∀ m, (A m).card = m) ∧ (∀ m, (A m : Set P) ⊆ Y) ∧
      (∀ m, IsLowerSet (A m : Set P)) ∧ ∀ y ∈ Y, ∃ m₀, ∀ m ≥ m₀, y ∈ A m := by
  obtain ⟨K, hK, hKm⟩ := exists_key hf
  let p : ℕ → Prop := fun n => n ∈ K '' Y
  have hp : (setOf p).Infinite := hY.image hK.injOn
  have hfin : ∀ m, {x ∈ Y | K x < Nat.nth p m}.Finite := fun m =>
    ((Set.finite_Iio (Nat.nth p m)).preimage hK.injOn).subset fun x hx => hx.2
  refine ⟨fun m => (hfin m).toFinset, fun m => ?_, fun m => ?_, fun m => ?_, fun y hy => ?_⟩
  · rw [← Finset.card_image_of_injective _ hK]
    refine Eq.trans ?_ (Nat.count_nth_of_infinite hp m)
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext n
    simp only [Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_range, p, mem_image]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, x, h1, rfl⟩
    · rintro ⟨h2, x, h1, rfl⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩
  · intro x hx; exact ((hfin m).mem_toFinset.1 hx).1
  · intro x y hyx hx
    obtain ⟨h1, h2⟩ := (hfin m).mem_toFinset.1 hx
    exact (hfin m).mem_toFinset.2 ⟨hl hyx h1, (hKm.monotone hyx).trans_lt h2⟩
  · refine ⟨K y + 1, fun m hm => (hfin m).mem_toFinset.2 ⟨hy, ?_⟩⟩
    exact (Nat.lt_of_succ_le hm).trans_le ((Nat.nth_strictMono hp).le_apply)

/-! ### No mass is lost -/

/-- `Z` contains finitely many elements with at most `k` predecessors. -/
def Thin (Z : Set P) : Prop := ∀ k : ℕ, {x ∈ Z | (Iic x).ncard ≤ k}.Finite

/-- An infinite down-set in which every element is incomparable to finitely many others is thin. -/
lemma thin_of_incomparable (hf : ∀ x : P, (Iic x).Finite) {Y : Set P} (hY : Y.Infinite)
    (hc : ∀ x ∈ Y, {y ∈ Y | ¬ y ≤ x ∧ ¬ x ≤ y}.Finite) : Thin Y := by
  intro k
  obtain ⟨S, hS, hSc⟩ := hY.exists_subset_card_eq (k + 1)
  have h1 : (⋃ x ∈ S, ({y ∈ Y | ¬ y ≤ x ∧ ¬ x ≤ y} ∪ Iic x)).Finite :=
    S.finite_toSet.biUnion fun x hx => (hc x (hS hx)).union (hf x)
  refine h1.subset fun y ⟨hy, hyk⟩ => ?_
  by_contra hcon
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hcon
  have h2 : (S : Set P) ⊆ Iic y := fun x hx => by
    obtain ⟨h3, h4⟩ := hcon x hx
    by_contra h5
    exact h3 ⟨hy, h4, h5⟩
  have := ncard_le_ncard h2 (hf y)
  rw [ncard_coe_finset, hSc] at this
  omega

lemma Thin.biUnion {ι : Type*} {Y : ι → Set P} (s : Finset ι) (h : ∀ i ∈ s, Thin (Y i)) :
    Thin (⋃ i ∈ s, Y i) := fun k => by
  refine (s.finite_toSet.biUnion fun i hi => h i hi k).subset ?_
  rintro x ⟨hx, hk⟩
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨i, hi, hx, hk⟩

/-- Criterion for tightness: up to a small proportion, `D n` is made of a down-set contained in a
fixed thin set. -/
lemma tight_of_thin {D : ℕ → Finset P} (hf : ∀ x : P, (Iic x).Finite)
    (hcard : Tendsto (fun n => (D n).card) atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Z : Set P, Thin Z ∧ ∀ᶠ n in atTop, ∃ A ⊆ D n, (A : Set P) ⊆ Z ∧
      IsLowerSet (A : Set P) ∧ (1 - ε) * (D n).card ≤ A.card) : Tight D := by
  intro k ε hε
  -- choose `δ` with `(1 - 2 δ)^k ≥ 1 - ε`
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 1 - ε ≤ (1 - 2 * δ) ^ k := by
    have : Tendsto (fun δ : ℝ => (1 - 2 * δ) ^ k) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Continuous fun δ : ℝ => (1 - 2 * δ) ^ k := by fun_prop
      have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / 4 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    obtain ⟨δ, h3, h4, h5⟩ := ((this.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))).and
      (h2.and self_mem_nhdsWithin)).exists
    exact ⟨δ, h5, h4, h3.le⟩
  obtain ⟨Z, hZ, hA⟩ := h δ hδ0
  refine ⟨Fintype.piFinset fun _ => (hZ k).toFinset, ?_⟩
  have hbig : ∀ᶠ n in atTop, (k : ℝ) / δ + 2 * k + 1 ≤ (D n).card :=
    (tendsto_natCast_atTop_atTop.comp hcard).eventually_ge_atTop _
  filter_upwards [hA, hbig] with n ⟨A, hAD, hAZ, hAl, hAc⟩ hn
  have hd0 : (0 : ℝ) < (D n).card := by
    have : (0 : ℝ) ≤ k / δ := by positivity
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hkd : (k : ℝ) ≤ δ * (D n).card := by
    have h1 : (k : ℝ) / δ ≤ (D n).card := by
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    rwa [div_le_iff₀ hδ0, mul_comm] at h1
  have hkA : k ≤ A.card := by
    have : (k : ℝ) ≤ A.card := by nlinarith
    exact_mod_cast this
  have hprod : (1 - 2 * δ) ^ k
      ≤ ∏ i ∈ Finset.range k, ((A.card : ℝ) - i) / (((D n).card : ℝ) - i) := by
    rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i hi => ?_
    have hik : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.1 hi).le
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have : (0 : ℝ) < (D n).card - i := by nlinarith
    rw [le_div_iff₀ this]
    nlinarith
  calc 1 - ε ≤ _ := hδ
    _ ≤ _ := hprod
    _ = (∏ i ∈ Finset.range k, ((A.card : ℝ) - i) / (((D n).card : ℝ) - i)) *
        ∑ u ∈ Fintype.piFinset (fun _ : Fin k => A), wordProb A u := by
      rw [sum_wordProb hkA, mul_one]
    _ ≤ ∑ u ∈ (Fintype.piFinset fun _ : Fin k => A).filter (fun u => wordProb A u ≠ 0),
        wordProb (D n) u := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun u hu => ?_
      split_ifs with h0
      · exact word_contraction_rel (relLower_of_isLowerSet hAD hAl) hkA u
          fun i => Fintype.mem_piFinset.1 hu i
      · simp only [ne_eq, not_not] at h0
        rw [h0, mul_zero]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => wordProb_nonneg _ _
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      obtain ⟨h1, h2⟩ := mem_of_wordProb_ne hu2
      refine Fintype.mem_piFinset.2 fun i => (hZ k).mem_toFinset.2
        ⟨hAZ (Fintype.mem_piFinset.1 hu1 i), ?_⟩
      have h3 : Iic (u i) ⊆ (Finset.univ.image u : Finset P) := fun y hy =>
        h2.2 (u i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) y
          (hAl hy (Fintype.mem_piFinset.1 hu1 i)) hy
      have := ncard_le_ncard h3 (Finset.finite_toSet _)
      rwa [ncard_coe_finset, card_of_mem_LinExt h1] at this

/-! ### Every element is born -/

section faithful
variable [Countable P] [MeasurableSpace P] [DiscreteMeasurableSpace P]

omit [PartialOrder P] in
lemma tsum_cylinder (μ : Measure (ℕ → P)) {k : ℕ} (u : Fin k → P) :
    ∑' z, μ {x | ∀ i : Fin (k + 1), x i = (Fin.snoc u z : Fin (k + 1) → P) i}
      = μ {x | ∀ i : Fin k, x i = u i} := by
  rw [← measure_iUnion]
  · congr 1
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last]
    exact ⟨fun ⟨z, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  · intro z z' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x a b
    have h1 := a (Fin.last k)
    have h2 := b (Fin.last k)
    simp only [Fin.snoc_last] at h1 h2
    exact hne (h1.symm.trans h2)
  · exact fun z => measurableSet_prefix _

/-- If `D n` contains a down-set of positive proportion inside `Y`, every element of `Y` that is
below all but finitely many elements of `Y` is born. -/
theorem born_of_proportion {D : ℕ → Finset P} (hcard : Tendsto (fun n => (D n).card) atTop atTop)
    {μ : Measure (ℕ → P)} (hμ : IsOrderInvariant μ) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hlim : ∀ k (w : Fin k → P), Tendsto (fun n => wordProb (D n) w) U
      (𝓝 (μ.real {x | ∀ i : Fin k, x i = w i})))
    {Y : Set P} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hB : ∀ᶠ n in atTop, ∃ B ⊆ D n, (B : Set P) ⊆ Y ∧ IsLowerSet (B : Set P) ∧
      c * (D n).card ≤ B.card)
    {p : P} (hp : {y ∈ Y | ¬ p ≤ y}.Finite) : ∀ᵐ x ∂μ, ∃ i, x i = p := by
  have := hμ.isProbabilityMeasure
  let F : ∀ k, (Fin k → P) → ℝ≥0∞ := fun k w => μ {x | ∀ i : Fin k, x i = w i}
  have hcinf : Tendsto (fun n => ((D n).card : ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp (hcard.mono_left hU)
  -- the next element avoids `Y` with probability at most `1 - c`
  have hout : ∀ k (u : Fin k → P), ∑' z, (if z ∈ Y then 0 else F (k + 1) (Fin.snoc u z))
      ≤ ENNReal.ofReal (1 - c) * F k u := by
    intro k u
    refine tsum_le_of_sums fun S => ?_
    have h0 : ∀ z, (if z ∈ Y then 0 else F (k + 1) (Fin.snoc u z))
        = if z ∉ Y then F (k + 1) (Fin.snoc u z) else 0 := fun z => by by_cases h : z ∈ Y <;> simp [h]
    simp only [h0]
    rw [← Finset.sum_filter]
    have h1 : ∑ z ∈ S with z ∉ Y, μ.real {x | ∀ i : Fin (k + 1), x i = (Fin.snoc u z : Fin (k+1) → P) i}
        ≤ (1 - c) * μ.real {x | ∀ i : Fin k, x i = u i} := by
      have h2 : Tendsto (fun n => (1 - c + (k : ℝ) / (D n).card) * wordProb (D n) u) U
          (𝓝 ((1 - c + 0) * μ.real {x | ∀ i : Fin k, x i = u i})) :=
        ((tendsto_const_nhds.div_atTop hcinf).const_add _).mul (hlim k u)
      rw [add_zero] at h2
      refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun z _ => hlim (k + 1) (Fin.snoc u z))
        h2 ?_
      filter_upwards [hU hB, hU (hcard.eventually_ge_atTop (k + 1))] with n ⟨B, h3, h4, h5, h6⟩ h7
      refine (sum_snoc_le (relLower_of_isLowerSet h3 h5) u h7 _ ?_).trans ?_
      · rw [Finset.disjoint_left]
        intro z hz hzB
        exact (Finset.mem_filter.1 hz).2 (h4 hzB)
      · refine mul_le_mul_of_nonneg_right ?_ (wordProb_nonneg _ _)
        have h8 : (0 : ℝ) < (D n).card := by exact_mod_cast (Nat.succ_pos k).trans_le h7
        have h9 : c ≤ (B.card : ℝ) / (D n).card := (le_div_iff₀ h8).2 h6
        rw [sub_div]; linarith
    have h3 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg,
      ENNReal.ofReal_mul (by linarith)] at h3
    have e : ∀ s, ENNReal.ofReal (μ.real s) = μ s := fun s => ofReal_measureReal
    simpa only [e] using h3
  -- the generating function of the number of births in `Y`
  let q : P → ℝ≥0∞ := fun z => if z ∈ Y then 2⁻¹ else 1
  let T : ℕ → ℝ≥0∞ := fun k => ∑' w : Fin k → P, F k w * ∏ i, q (w i)
  let ρ : ℝ≥0∞ := ENNReal.ofReal (1 - c / 2)
  have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hstep : ∀ k, T (k + 1) ≤ ρ * T k := by
    intro k
    simp only [T]
    rw [tsum_snoc, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u => ?_
    have h1 : ∀ z, F (k + 1) (Fin.snoc u z) * ∏ i, q ((Fin.snoc u z : Fin (k + 1) → P) i)
        = (∏ i, q (u i)) * (F (k + 1) (Fin.snoc u z) * q z) := fun z => by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    simp only [h1]
    rw [ENNReal.tsum_mul_left]
    have h2 : ∑' z, F (k + 1) (Fin.snoc u z) * q z ≤ ρ * F k u := by
      have h3 : ∀ z, F (k + 1) (Fin.snoc u z) * q z = 2⁻¹ * F (k + 1) (Fin.snoc u z)
          + 2⁻¹ * (if z ∈ Y then 0 else F (k + 1) (Fin.snoc u z)) := by
        intro z
        simp only [q]
        split_ifs
        · rw [mul_zero, add_zero, mul_comm]
        · rw [mul_one, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      simp only [h3]
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      have h4 : ∑' z, F (k + 1) (Fin.snoc u z) = F k u := tsum_cylinder μ u
      rw [h4]
      calc 2⁻¹ * F k u + 2⁻¹ * _ ≤ 2⁻¹ * F k u + 2⁻¹ * (ENNReal.ofReal (1 - c) * F k u) := by
            gcongr; exact hout k u
        _ = ρ * F k u := by
            rw [← mul_assoc, ← add_mul, hhalf, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by nlinarith)]
            congr 2; ring
    calc _ ≤ (∏ i, q (u i)) * (ρ * F k u) := by gcongr
      _ = _ := by ring
  have hT : ∀ k, T k ≤ ρ ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [T, pow_zero]
      rw [tsum_eq_single (default : Fin 0 → P) (fun v hv => absurd (Subsingleton.elim v _) hv)]
      simpa using prob_le_one
    | succ k ih =>
      refine (hstep k).trans ?_
      rw [pow_succ']; gcongr
  -- if `p` is not born, few births are in `Y`
  set N := hp.toFinset.card
  have hbad : ∀ k, μ {x | ¬ ∃ i, x i = p} ≤ 2 ^ N * ρ ^ k := by
    intro k
    have h1 : ({x | ¬ ∃ i, x i = p} : Set (ℕ → P)) ≤ᵐ[μ]
        ⋃ w ∈ {w : Fin k → P | 1 ≤ 2 ^ N * ∏ i, q (w i)}, {x | ∀ i : Fin k, x i = w i} := by
      filter_upwards [hμ.distinct, hμ.lower] with x hx1 hx2 hx3
      refine mem_iUnion₂.2 ⟨fun i => x i, ?_, fun _ => rfl⟩
      have h2 : (Finset.univ.filter fun i : Fin k => x i ∈ Y).card ≤ N := by
        refine Finset.card_le_card_of_injOn (fun i => x i) (fun i hi => ?_)
          fun i _ j _ hij => Fin.ext (hx1 hij)
        refine hp.mem_toFinset.2 ⟨(Finset.mem_filter.1 hi).2, fun hle => hx3 ?_⟩
        obtain ⟨j, -, hj⟩ := hx2 (i + 1) hle ⟨i, Nat.lt_succ_self _, rfl⟩
        exact ⟨j, hj⟩
      have h3 : ∏ i : Fin k, q (x i) = 2⁻¹ ^ (Finset.univ.filter fun i : Fin k => x i ∈ Y).card := by
        simp only [q]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      change 1 ≤ 2 ^ N * ∏ i : Fin k, q (x i)
      rw [h3]
      calc (1 : ℝ≥0∞) = 2 ^ N * 2⁻¹ ^ N := by
            rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        _ ≤ _ := by
            gcongr 2 ^ N * ?_
            exact pow_le_pow_right_of_le_one' (by simp) h2
    refine (measure_mono_ae h1).trans ((measure_biUnion_le _ (Set.to_countable _) _).trans ?_)
    calc _ ≤ ∑' w : {w : Fin k → P | 1 ≤ 2 ^ N * ∏ i, q (w i)},
          2 ^ N * (F k w * ∏ i, q ((w : Fin k → P) i)) := by
          refine tsum_le_tsum fun w => ?_
          calc F k w = F k w * 1 := (mul_one _).symm
            _ ≤ F k w * (2 ^ N * ∏ i, q ((w : Fin k → P) i)) := by gcongr; exact w.2
            _ = _ := by ring
      _ ≤ ∑' w : Fin k → P, 2 ^ N * (F k w * ∏ i, q (w i)) :=
          tsum_comp_le_tsum_of_injective (f := Subtype.val) Subtype.val_injective
            (fun w : Fin k → P => 2 ^ N * (F k w * ∏ i, q (w i)))
      _ = 2 ^ N * T k := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hT k
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  have h0 : Tendsto (fun k => (2 : ℝ≥0∞) ^ N * ρ ^ k) atTop (𝓝 (2 ^ N * 0)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ)
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  rw [mul_zero] at h0
  exact ae_iff.2 (le_antisymm (ge_of_tendsto' h0 hbad) zero_le)

end faithful

/-! ### The assembly -/

/-- Let `P` be the union of a finite or countable nonempty family of infinite
down-sets `Y i` such that every `x ∈ Y i` is incomparable to finitely many elements of `Y i`. Then
`P` carries a faithful order-invariant measure. As everywhere in the article, elements have
finitely many predecessors. -/
theorem assembly [MeasurableSpace P] [DiscreteMeasurableSpace P] (hf : ∀ x : P, (Iic x).Finite)
    {ι : Type*} [Countable ι] [Nonempty ι] (Y : ι → Set P) (hY : ∀ i, (Y i).Infinite)
    (hl : ∀ i, IsLowerSet (Y i)) (hcov : ⋃ i, Y i = univ)
    (hc : ∀ i, ∀ x ∈ Y i, {y ∈ Y i | ¬ y ≤ x ∧ ¬ x ≤ y}.Finite) [Countable P] :
    ∃ μ : Measure (ℕ → P), IsOrderInvariant μ ∧ IsFaithful μ := by
  obtain ⟨s, hs⟩ := exists_surjective_nat ι
  have : Infinite P := Set.infinite_univ_iff.1 ((hY (s 0)).mono (subset_univ _))
  choose A hA1 hA2 hA3 hA4 using fun j => exists_filtration hf (hY (s j)) (hl (s j))
  let D : ℕ → Finset P := fun n => (Finset.range n).biUnion fun j => A j (n / 2 ^ (j + 1))
  have hDl : ∀ n, IsLowerSet (D n : Set P) := by
    intro n x y hyx hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, hj, hA3 j _ hyx hx⟩)
  have hdiv : ∀ j : ℕ, Tendsto (fun n : ℕ => n / 2 ^ (j + 1)) atTop atTop := fun j =>
    Nat.tendsto_div_const_atTop (by positivity)
  have hex : ∀ x, ∀ᶠ n in atTop, x ∈ D n := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
    obtain ⟨j, rfl⟩ := hs i
    obtain ⟨m, hm⟩ := hA4 j x hi
    filter_upwards [(hdiv j).eventually_ge_atTop m, eventually_gt_atTop j] with n h1 h2
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 h2, hm _ h1⟩
  -- sizes
  have hfl : ∀ n j : ℕ, ((n / 2 ^ (j + 1) : ℕ) : ℝ) ≤ n * (1 / 2) ^ (j + 1) := fun n j => by
    refine Nat.cast_div_le.trans_eq ?_
    rw [one_div, inv_pow]; push_cast; rfl
  have htail : ∀ m n : ℕ, ∑ j ∈ Finset.Ico m n, ((n / 2 ^ (j + 1) : ℕ) : ℝ) ≤ n * (1 / 2) ^ m := by
    intro m n
    have h1 : ∀ N, m ≤ N → ∑ j ∈ Finset.Ico m N, ((1 : ℝ) / 2) ^ (j + 1)
        = (1 / 2) ^ m - (1 / 2) ^ N := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih => rw [Finset.sum_Ico_succ_top hN, ih]; ring
    refine (Finset.sum_le_sum fun j _ => hfl n j).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total m n with h | h
    · rw [h1 n h]
      have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      linarith
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]; positivity
  have hup : ∀ n, ((D n).card : ℝ) ≤ n := by
    intro n
    have h1 : ((D n).card : ℝ) ≤ ∑ j ∈ Finset.range n, ((n / 2 ^ (j + 1) : ℕ) : ℝ) := by
      have := Finset.card_biUnion_le (s := Finset.range n) (t := fun j => A j (n / 2 ^ (j + 1)))
      simp only [hA1] at this
      exact_mod_cast this
    refine h1.trans ?_
    have := htail 0 n
    rwa [pow_zero, mul_one, ← Finset.range_eq_Ico] at this
  have hlow : ∀ j n, j < n → 2 ^ (j + 2) ≤ n →
      (1 / 2 : ℝ) ^ (j + 2) * n ≤ (A j (n / 2 ^ (j + 1))).card := by
    intro j n _ h2
    rw [hA1]
    have h3 : (n : ℝ) < ((n / 2 ^ (j + 1) : ℕ) + 1) * 2 ^ (j + 1) := by
      have := Nat.lt_div_mul_add (a := n) (b := 2 ^ (j + 1)) (by positivity)
      have h4 : n < (n / 2 ^ (j + 1) + 1) * 2 ^ (j + 1) := by rw [add_mul, one_mul]; exact this
      exact_mod_cast h4
    have h5 : ((2 : ℝ)) ^ (j + 2) ≤ n := by exact_mod_cast h2
    have h6 : (1 / 2 : ℝ) ^ (j + 2) * 2 ^ (j + 2) = 1 := by rw [← mul_pow]; norm_num
    have h7 : (0 : ℝ) < (1 / 2) ^ (j + 2) := by positivity
    have h8 : (2 : ℝ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    set a : ℝ := ((n / 2 ^ (j + 1) : ℕ) : ℝ)
    have h9 : (1 / 2 : ℝ) ^ (j + 2) * n ≤ (1 / 2) ^ (j + 2) * ((a + 1) * 2 ^ (j + 1)) := by
      gcongr
    have h10 : (1 / 2 : ℝ) ^ (j + 2) * ((a + 1) * 2 ^ (j + 1)) = (a + 1) / 2 := by
      have : (1 / 2 : ℝ) ^ (j + 2) * 2 ^ (j + 1) = 1 / 2 := by rw [h8] at h6; linarith
      linear_combination (a + 1) * this
    have h11 : (1 : ℝ) ≤ a := by
      have : 1 ≤ n / 2 ^ (j + 1) := (Nat.one_le_div_iff (by positivity)).2
        ((Nat.pow_le_pow_right two_pos (by omega)).trans h2)
      exact Nat.one_le_cast.2 this
    linarith
  have hsub : ∀ j n, j < n → A j (n / 2 ^ (j + 1)) ⊆ D n := fun j n h =>
    Finset.subset_biUnion_of_mem (fun j => A j (n / 2 ^ (j + 1))) (Finset.mem_range.2 h)
  have hD4 : ∀ n : ℕ, 4 ≤ n → (n : ℝ) / 4 ≤ (D n).card := by
    intro n hn
    have h1 := hlow 0 n (by omega) (by simpa using hn)
    have h2 : ((A 0 (n / 2 ^ (0 + 1))).card : ℝ) ≤ (D n).card := by
      exact_mod_cast Finset.card_le_card (hsub 0 n (by omega))
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    norm_num; ring
  have hcard : Tendsto (fun n => (D n).card) atTop atTop := by
    refine tendsto_natCast_atTop_iff (R := ℝ).1 (tendsto_atTop_mono' _ ?_
      (tendsto_natCast_atTop_atTop.atTop_div_const (show (0 : ℝ) < 4 by norm_num)))
    filter_upwards [eventually_ge_atTop 4] with n hn using hD4 n hn
  -- tightness
  have htight : Tight D := by
    refine tight_of_thin hf hcard fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨⋃ j ∈ Finset.range m, Y (s j),
      Thin.biUnion _ fun j _ => thin_of_incomparable hf (hY _) (hc _), ?_⟩
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 4] with n h1 h2
    refine ⟨(Finset.range m).biUnion fun j => A j (n / 2 ^ (j + 1)), ?_, ?_, ?_, ?_⟩
    · exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h1)
    · intro x hx
      obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
      exact mem_iUnion₂.2 ⟨j, hj, hA2 j _ hx⟩
    · intro x y hyx hx
      obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, hj, hA3 j _ hyx hx⟩)
    · have h3 : D n ⊆ ((Finset.range m).biUnion fun j => A j (n / 2 ^ (j + 1))) ∪
          (Finset.Ico m n).biUnion fun j => A j (n / 2 ^ (j + 1)) := by
        rw [← Finset.union_biUnion]
        refine Finset.biUnion_subset_biUnion_of_subset_left _ fun j hj => ?_
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hj ⊢
        omega
      have h4 : ((D n).card : ℝ) ≤ ((Finset.range m).biUnion fun j => A j (n / 2 ^ (j + 1))).card
          + ∑ j ∈ Finset.Ico m n, ((n / 2 ^ (j + 1) : ℕ) : ℝ) := by
        have h5 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
        have h6 := Finset.card_biUnion_le (s := Finset.Ico m n)
          (t := fun j => A j (n / 2 ^ (j + 1)))
        simp only [hA1] at h6
        exact_mod_cast h5.trans (Nat.add_le_add_left h6 _)
      have h7 := htail m n
      have h8 := hD4 n h2
      have h9 : (n : ℝ) * (1 / 2) ^ m ≤ ε * (D n).card := by
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      linarith
  obtain ⟨μ, hμ, U, hU, hlim⟩ := exists_limit hDl hex htight
  refine ⟨μ, hμ, ae_all_iff.2 fun p => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ p)
  obtain ⟨j, rfl⟩ := hs i
  refine born_of_proportion hcard hμ hU hlim (Y := Y (s j)) (c := (1 / 2) ^ (j + 2)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) ?_ ?_
  · filter_upwards [eventually_gt_atTop j, eventually_ge_atTop (2 ^ (j + 2))] with n h1 h2
    refine ⟨_, hsub j n h1, hA2 j _, hA3 j _, le_trans ?_ (hlow j n h1 h2)⟩
    gcongr
    exact_mod_cast hup n
  · refine ((hc _ p hi).union (hf p)).subset fun y ⟨h1, h2⟩ => ?_
    by_cases h3 : y ≤ p
    · exact Or.inr h3
    · exact Or.inl ⟨h1, h3, h2⟩

end UniverseBirth
