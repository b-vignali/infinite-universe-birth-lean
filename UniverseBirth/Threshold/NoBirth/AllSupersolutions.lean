/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.CeilingsAtScale

/-!
# All the supersolutions at once

A finite net of the family `Fam` at each level of a fine grid gives, almost surely, a small probability of crossing
for one ceiling close to each member of the family.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

namespace Sink

variable {d : ℕ} {U : Reg d}

/-- The finite net at the scale `y`. -/
lemma net_fam (U : Reg d) (n r : ℕ) : ∃ a : ℕ, ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → Bg U n r y →
    ∃ 𝓖 : Finset (Mink d → ℝ), (∀ g ∈ 𝓖, g ∈ Fam U n y) ∧ (𝓖.card : ℝ) ≤ Real.exp (y ^ a) ∧
      ∀ f ∈ Fam U n y, ∃ g ∈ 𝓖, ∀ w ∈ BX U n y, |f w - g w| ≤ (y ^ (4 * kk d n r + 5))⁻¹ := by
  obtain ⟨a, J₀, -, h⟩ := JNet.finiteNet d (4 * kk d n r + 5)
  refine ⟨a, J₀, fun y hy hB => ?_⟩
  by_cases hne : (Fam U n y).Nonempty
  · exact h y hy (BX U n y) (fun w hw => bx_norm hB hne hw) (Fam U n y) (fun f hf => pb_fam hB hf)
  · refine ⟨∅, fun g hg => absurd hg (Finset.notMem_empty g), ?_, fun f hf => absurd ⟨f, hf⟩ hne⟩
    simp [(Real.exp_pos _).le]

theorem ae_fam {n r : ℕ} (hB : ∀ᶠ y : ℝ in atTop, Bg U n r y) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∀ᶠ y : ℝ in atTop, ∃ y', y ≤ y' ∧ y' ≤ y + (y ^ 6)⁻¹ ∧ y' ≤ ⌊y⌋₊ + 1 ∧
      ∀ f ∈ Fam U n y', ∃ g ∈ Fam U n y', (∀ w ∈ BX U n y', |f w - g w| ≤ (y' ^ (4 * kk d n r + 5))⁻¹) ∧
        badProb (X ω ∩ RG U n y' g) (fun z => g (sc U y' z)) (1 / y' ^ 4) ≤ Real.exp (-Real.exp (y' / 4)) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨a, y₀, hnet⟩ := net_fam U n r
  have hex : ∀ y : ℝ, ∃ 𝓖 : Finset (Mink d → ℝ), y₀ ≤ y → Bg U n r y → (∀ g ∈ 𝓖, g ∈ Fam U n y) ∧
      (𝓖.card : ℝ) ≤ Real.exp (y ^ a) ∧
      ∀ f ∈ Fam U n y, ∃ g ∈ 𝓖, ∀ w ∈ BX U n y, |f w - g w| ≤ (y ^ (4 * kk d n r + 5))⁻¹ := fun y => by
    by_cases h1 : y₀ ≤ y ∧ Bg U n r y
    · obtain ⟨𝓖, h⟩ := hnet y h1.1 h1.2
      exact ⟨𝓖, fun _ _ => h⟩
    · exact ⟨∅, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose 𝓖 h𝓖 using hex
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.1 hB
  let yg : ∀ k : ℕ, Fin ((2 * k) ^ 6 + 1) → ℝ := fun k i => (k : ℝ) + (i : ℕ) / ((2 * k) ^ 6 : ℕ)
  have hyg : ∀ (k : ℕ) i, (k : ℝ) ≤ yg k i := fun k i => le_add_of_nonneg_right (by positivity)
  have hyg' : ∀ (k : ℕ) i, yg k i ≤ k + 1 := fun k i => by
    have h1 : ((i : ℕ) : ℝ) / ((2 * k) ^ 6 : ℕ) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast Nat.lt_succ_iff.1 i.2
    change (k : ℝ) + (i : ℕ) / ((2 * k) ^ 6 : ℕ) ≤ _; linarith
  have key := Stat.ae_slab hX (ι := fun k => Σ i : Fin ((2 * k) ^ 6 + 1), {g // g ∈ 𝓖 (yg k i)})
    (p := 12 * kk d n r + 40) (q := 14 + (a + a + 1)) (by omega) ?_ (y := fun k i => yg k i.1)
    (R := fun k i => RG U n (yg k i.1) i.2.1) (W := fun k i z => i.2.1 (sc U (yg k i.1) z)) (fun k i => hyg k i.1) ?_
  · filter_upwards [key] with ω h1
    have h2 := (tendsto_nat_floor_atTop (α := ℝ)).eventually h1
    filter_upwards [h2, eventually_ge_atTop 1, eventually_ge_atTop y₀, eventually_ge_atTop y₁] with y h3 h4 h4' h4''
    have hn := Nat.floor_le (by linarith : 0 ≤ y)
    have hn' := Nat.lt_floor_add_one y
    have hn1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff _).2 h4
    obtain ⟨k, hnd⟩ : ∃ k, k = ⌊y⌋₊ := ⟨_, rfl⟩
    rw [← hnd] at h3 hn hn' hn1 ⊢
    have hK : (0 : ℝ) < ((2 * k) ^ 6 : ℕ) := by exact_mod_cast pow_pos (by omega) 6
    have h5 : 0 ≤ (y - k) * ((2 * k) ^ 6 : ℕ) := mul_nonneg (by linarith) hK.le
    have h6 : ⌈(y - k) * ((2 * k) ^ 6 : ℕ)⌉₊ ≤ (2 * k) ^ 6 := by
      refine Nat.ceil_le.2 (mul_le_of_le_one_left hK.le (by linarith))
    have h7 := Nat.le_ceil ((y - k) * ((2 * k) ^ 6 : ℕ))
    have h8 := Nat.ceil_lt_add_one h5
    obtain ⟨j, hj⟩ : ∃ j, j = ⌈(y - k) * ((2 * k) ^ 6 : ℕ)⌉₊ := ⟨_, rfl⟩
    rw [← hj] at h6 h7 h8
    have g1 : y ≤ yg k ⟨j, by omega⟩ := by
      have := (le_div_iff₀ hK).2 h7
      change y ≤ (k : ℝ) + (j : ℕ) / ((2 * k) ^ 6 : ℕ); linarith
    refine ⟨yg k ⟨j, by omega⟩, g1, ?_, hyg' _ _, fun f hf => ?_⟩
    · have h9 : (j : ℝ) / ((2 * k) ^ 6 : ℕ) ≤ (y - k) + (((2 * k) ^ 6 : ℕ) : ℝ)⁻¹ := by
        rw [div_le_iff₀ hK, add_mul, inv_mul_cancel₀ hK.ne']; exact h8.le
      have h10 : (((2 * k) ^ 6 : ℕ) : ℝ)⁻¹ ≤ (y ^ 6)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        push_cast
        refine pow_le_pow_left₀ (by linarith) ?_ 6
        have : (1 : ℝ) ≤ k := by exact_mod_cast hn1
        linarith
      change (k : ℝ) + (j : ℕ) / ((2 * k) ^ 6 : ℕ) ≤ _
      linarith
    · obtain ⟨q1, -, q3⟩ := h𝓖 _ (h4'.trans g1) (hy₁ _ (h4''.trans g1))
      obtain ⟨g, hg, hfg⟩ := q3 f hf
      exact ⟨g, q1 g hg, hfg, h3 ⟨⟨j, by omega⟩, ⟨g, hg⟩⟩⟩
  · filter_upwards [hreal (eventually_ge_atTop y₀), hreal (eventually_ge_atTop y₁), hreal (eventually_ge_atTop 2),
      hreal (eventually_exp_big (14 + (a + a + 1)) (show (0 : ℝ) < 1 by norm_num))] with k k1 k2 k3 k4
    rw [Fintype.card_sigma]
    push_cast
    have hk0 : (0 : ℝ) < k := by linarith
    have c1 : ∀ i ∈ (Finset.univ : Finset (Fin ((2 * k) ^ 6 + 1))),
        ((Fintype.card {g // g ∈ 𝓖 (yg k i)} : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) ^ (a + a)) := fun i _ => by
      obtain ⟨-, q2, -⟩ := h𝓖 _ (k1.trans (hyg k i)) (hy₁ _ (k2.trans (hyg k i)))
      rw [Fintype.card_coe]
      refine q2.trans (Real.exp_le_exp.2 ?_)
      calc yg k i ^ a ≤ ((k : ℝ) ^ 2) ^ a :=
            pow_le_pow_left₀ (hk0.le.trans (hyg k i)) ((hyg' k i).trans (by nlinarith)) a
        _ = _ := by rw [← pow_mul]; congr 1; ring
    refine (Finset.sum_le_sum c1).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have c2 : (2 * (k : ℝ)) ^ 6 + 1 ≤ Real.exp ((k : ℝ) ^ 13) := by
      have h1 : (2 * (k : ℝ)) ^ 6 ≤ ((k : ℝ) ^ 2) ^ 6 := pow_le_pow_left₀ (by linarith) (by nlinarith) 6
      have h2 : ((k : ℝ) ^ 2) ^ 6 = (k : ℝ) ^ 12 := by ring
      have h3 : (k : ℝ) ^ 12 ≤ (k : ℝ) ^ 13 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith [Real.add_one_le_exp ((k : ℝ) ^ 13)]
    refine (mul_le_mul_of_nonneg_right c2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (k : ℝ) ^ 13 ≤ (k : ℝ) ^ (14 + (a + a)) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : (k : ℝ) ^ (a + a) ≤ (k : ℝ) ^ (14 + (a + a)) := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (k : ℝ) ^ (14 + (a + a + 1)) = (k : ℝ) * (k : ℝ) ^ (14 + (a + a)) := by ring
    have h4 : 0 < (k : ℝ) ^ (14 + (a + a)) := by positivity
    rw [h3]; nlinarith
  · filter_upwards [hreal (eventually_ge_atTop y₀), hreal (eventually_ge_atTop y₁)] with k k1 k2 i
    have hB' := hy₁ _ (k2.trans (hyg k i.1))
    obtain ⟨q1, -, -⟩ := h𝓖 _ (k1.trans (hyg k i.1)) hB'
    exact slab_fam hB' (q1 _ i.2.2)

end Sink

end UniverseBirth
