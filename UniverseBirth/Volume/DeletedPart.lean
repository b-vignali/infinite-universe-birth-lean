/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.MeanGapConclusion

/-!
# The volume of the part that is not kept
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

/-- Almost every point is in an open box of the tiling. -/
lemma ae_mem_tiles {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    volume (⋃ k : Idx d, shiftBy (tile T ℓ k) '' (box T ℓ : Set (Mink d)))ᶜ = 0 := by
  have h1 : volume ((halfBox T ℓ : Set (Mink d)) \ box T ℓ) = 0 := by
    rw [measure_sdiff (box_subset_halfBox T ℓ) (measurableSet_box T ℓ).nullMeasurableSet
      (volume_box_lt_top T ℓ).ne, volume_halfBox, volume_box, tsub_self]
  have h2 : (⋃ k : Idx d, shiftBy (tile T ℓ k) '' (box T ℓ : Set (Mink d)))ᶜ ⊆
      ⋃ k : Idx d, (fun z => tile T ℓ k + z) ⁻¹' ((halfBox T ℓ : Set (Mink d)) \ box T ℓ) := by
    intro z hz
    obtain ⟨k, hk, -⟩ := existsUnique_tile hT hℓ z
    refine mem_iUnion.2 ⟨k, hk, fun h => hz (mem_iUnion.2 ⟨-k, _, h, ?_⟩)⟩
    rw [shiftBy_apply, map_neg, neg_add_cancel_left]
  refine measure_mono_null h2 (measure_iUnion_null fun k => ?_)
  rw [measure_preimage_add]; exact h1

lemma volume_innerBox {T ℓ : ℝ} (hT : 0 < T) (h : 2 * T ≤ ℓ) :
    volume (innerBox T ℓ : Set (Mink d)) = ENNReal.ofReal (T * (ℓ - 2 * T) ^ d) := by
  have e1 : (innerBox T ℓ : Set (Mink d)) =
      {z : Mink d | z.t ∈ Ioo 0 T ∧ ∀ i, z.x i ∈ Ioo (-(ℓ / 2) + T) (ℓ / 2 - T)} := rfl
  rw [e1, volume_prod_pi, Real.volume_Ioo]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [sub_zero, show ℓ / 2 - T - (-(ℓ / 2) + T) = ℓ - 2 * T by ring,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul hT.le]

lemma volume_shrunk {α ρ : ℝ} (h : 2 * ρ ≤ α) :
    volume (shrunk α ρ : Set (Mink d)) = ENNReal.ofReal ((α - 2 * ρ) ^ (d + 1)) := by
  have e1 : (shrunk α ρ : Set (Mink d)) =
      {z : Mink d | z.t ∈ Ioo ρ (α - ρ) ∧ ∀ i, z.x i ∈ Ioo (-(α / 2) + ρ) (α / 2 - ρ)} := rfl
  rw [e1, volume_prod_pi, Real.volume_Ioo]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show α - ρ - ρ = α - 2 * ρ by ring, show α / 2 - ρ - (-(α / 2) + ρ) = α - 2 * ρ by ring,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by linarith), pow_succ']

/-- Bernoulli's inequality in the form used for boxes. -/
lemma pow_sub_ge {a x : ℝ} (n : ℕ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) :
    a ^ n * (1 - n * (x / a)) ≤ (a - x) ^ n := by
  have h1 := one_add_mul_le_pow (a := -(x / a)) (by
    have : x / a ≤ 1 := (div_le_one ha).2 hxa
    linarith) n
  have h2 : (a - x) ^ n = a ^ n * (1 + -(x / a)) ^ n := by
    rw [← mul_pow]; congr 1; field_simp; ring
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

namespace Family

variable {J : Type*} {T ℓ : ℝ} (𝒻 : Family J d T ℓ)

/-- The volume of one cube outside the inner boxes. -/
lemma volume_core_sdiff (hT : 0 < T) (hℓ : 0 < ℓ) (hTℓ : 2 * T ≤ ℓ) (j : J) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : volume (⋃ k ∈ {k | (𝒻.tileBox j k ∩ 𝒻.Q j).Nonempty}, 𝒻.tileBox j k) ≤ ENNReal.ofReal V) :
    volume (𝒻.Q j \ ⋃ k, 𝒻.tileInner j k) ≤ ENNReal.ofReal (V * (d * (2 * T / ℓ))) := by
  have hκ : 0 < T * ℓ ^ d := by positivity
  have hϱ := 𝒻.ϱ_pos j
  set K := {k | (𝒻.tileBox j k ∩ 𝒻.Q j).Nonempty}
  have hc : ∀ s : Finset (Idx d), (∀ k ∈ s, k ∈ K) → (s.card : ℝ) * (T * ℓ ^ d) ≤ 𝒻.ϱ j * V :=
    fun s hs => 𝒻.card_mul_le hT hℓ j hV0 hV s fun k hk =>
      subset_biUnion_of_mem (u := fun k => 𝒻.tileBox j k) (hs k hk)
  have hfin : K.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (𝒻.ϱ j * V / (T * ℓ ^ d))
    obtain ⟨s, hs, hsn⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq n
    have := hc s fun k hk => hs hk
    rw [hsn, ← le_div_iff₀ hκ] at this
    linarith
  have hnull : volume (⋃ k, 𝒻.tileBox j k)ᶜ = 0 := by
    have e1 : (⋃ k, 𝒻.tileBox j k)ᶜ = frame (𝒻.ϱ j) (𝒻.p j) ''
        (⋃ k : Idx d, shiftBy (tile T ℓ k) '' (box T ℓ : Set (Mink d)))ᶜ := by
      rw [image_compl_eq ⟨(frame_measurableEmbedding hϱ _).injective, frame_surjective hϱ _⟩,
        image_iUnion]; rfl
    have h2 := volume_preimage_frame hϱ (𝒻.p j) (⋃ k, 𝒻.tileBox j k)ᶜ
    rw [e1, preimage_image_eq _ (frame_measurableEmbedding hϱ _).injective, ae_mem_tiles hT hℓ] at h2
    rw [e1]
    exact (mul_eq_zero.1 h2.symm).resolve_left (by simpa using hϱ)
  have hsub : 𝒻.Q j \ ⋃ k, 𝒻.tileInner j k ⊆
      (⋃ k, 𝒻.tileBox j k)ᶜ ∪ ⋃ k ∈ hfin.toFinset, (𝒻.tileBox j k \ 𝒻.tileInner j k) := by
    rintro z ⟨hz, hz'⟩
    by_cases h : z ∈ ⋃ k, 𝒻.tileBox j k
    · right
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      refine mem_iUnion₂.2 ⟨k, hfin.mem_toFinset.2 ⟨z, hk, hz⟩, hk, fun h' => hz' (mem_iUnion.2 ⟨k, h'⟩)⟩
    · exact Or.inl h
  have hinner : ∀ k, ENNReal.ofReal (𝒻.ϱ j) * volume (𝒻.tileInner j k) =
      ENNReal.ofReal (T * (ℓ - 2 * T) ^ d) := by
    intro k
    rw [← volume_innerBox hT hTℓ, ← volume_preimage_frame (𝒻.ϱ_pos j) (𝒻.p j), tileInner,
      preimage_image_eq _ (frame_measurableEmbedding (𝒻.ϱ_pos j) _).injective]
    have h := measure_preimage_add (volume : Measure (Mink d)) (tile T ℓ k)
      (shiftBy (tile T ℓ k) '' innerBox T ℓ)
    rw [← h]
    congr 1
    exact preimage_image_eq _ (shiftBy (tile T ℓ k)).injective
  have hbox : ∀ k, ENNReal.ofReal (𝒻.ϱ j) * volume (𝒻.tileBox j k) = ENNReal.ofReal (T * ℓ ^ d) := by
    intro k
    rw [volume_tileBox, volume_box, ← ENNReal.ofReal_pow hℓ.le, ← ENNReal.ofReal_mul hT.le]
  have hϱ0 : ENNReal.ofReal (𝒻.ϱ j) ≠ 0 := by simpa using hϱ
  have hone : ∀ k, volume (𝒻.tileBox j k \ 𝒻.tileInner j k) ≤
      ENNReal.ofReal (T * ℓ ^ d * (d * (2 * T / ℓ)) / 𝒻.ϱ j) := by
    intro k
    have hif : volume (𝒻.tileInner j k) ≠ ∞ := fun h => by
      have := hinner k; rw [h, ENNReal.mul_top hϱ0] at this; exact ENNReal.ofReal_ne_top this.symm
    rw [measure_sdiff (𝒻.tileInner_subset hT j k) (𝒻.measurableSet_tileInner j k).nullMeasurableSet hif,
      ENNReal.ofReal_div_of_pos hϱ, ENNReal.le_div_iff_mul_le (Or.inl hϱ0) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm, ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, hbox, hinner,
      ← ENNReal.ofReal_sub _ (by have : 0 ≤ ℓ - 2 * T := by linarith
                                 positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := pow_sub_ge d hℓ (by linarith : 0 ≤ 2 * T) hTℓ
    nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hnull, zero_add]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => hone k).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := hc hfin.toFinset fun k hk => hfin.mem_toFinset.1 hk
  have h4 : 0 ≤ (d : ℝ) * (2 * T / ℓ) := by positivity
  have h5 := mul_le_mul_of_nonneg_right h3 h4
  rw [mul_div_assoc', div_le_iff₀ hϱ]
  linarith

/-- **The volume of the cubes that is not kept.** -/
lemma volume_sdiff_kept [Fintype J] (hT : 0 < T) (hℓ : 0 < ℓ) (hTℓ : 2 * T ≤ ℓ) {α ρ : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hρα : 2 * ρ ≤ α) (c : J → Mink d)
    (hQ : ∀ j, 𝒻.Q j = coreAt α ρ (c j)) {r : ℝ}
    (hr : ∀ j, ∀ z ∈ box T ℓ, ‖frame (𝒻.ϱ j) (𝒻.p j) z‖ ≤ r) (hrρ : 2 * r ≤ ρ) :
    volume ((⋃ j, boxAt α (c j)) \ 𝒻.kept) ≤
      ENNReal.ofReal (Fintype.card J * α ^ (d + 1) * ((d + 1) * (2 * ρ / α) + d * (2 * T / ℓ))) := by
  have hp : 0 < α ^ (d + 1) := by positivity
  have h1 : ∀ j, volume (boxAt α (c j) \ 𝒻.kept) ≤
      ENNReal.ofReal (α ^ (d + 1) * ((d + 1) * (2 * ρ / α) + d * (2 * T / ℓ))) := by
    intro j
    have hsub : boxAt α (c j) \ 𝒻.kept ⊆ (boxAt α (c j) \ coreAt α ρ (c j)) ∪
        (𝒻.Q j \ ⋃ k, 𝒻.tileInner j k) := by
      rintro z ⟨hz, hz'⟩
      by_cases h : z ∈ coreAt α ρ (c j)
      · right
        rw [← hQ] at h
        exact ⟨h, fun h' => hz' (mem_iUnion.2 ⟨j, h, h'⟩)⟩
      · exact Or.inl ⟨hz, h⟩
    have h2 : volume (boxAt α (c j) \ coreAt α ρ (c j)) ≤
        ENNReal.ofReal (α ^ (d + 1) * ((d + 1) * (2 * ρ / α))) := by
      have hc : volume (coreAt α ρ (c j)) = ENNReal.ofReal ((α - 2 * ρ) ^ (d + 1)) := by
        rw [← volume_shrunk hρα]
        exact (measurePreserving_sub_right volume (c j)).measure_preimage
          (measurableSet_shrunk α ρ).nullMeasurableSet
      rw [measure_sdiff (coreAt_subset hρ _) (measurableSet_coreAt _ _ _).nullMeasurableSet (by
        rw [hc]; exact ENNReal.ofReal_ne_top), hc, volume_boxAt hα,
        ← ENNReal.ofReal_sub _ (by have : 0 ≤ α - 2 * ρ := by linarith
                                   positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := pow_sub_ge (d + 1) hα (by linarith : 0 ≤ 2 * ρ) hρα
      push_cast at this
      linarith
    have h3 := 𝒻.volume_core_sdiff hT hℓ hTℓ j hp.le (V := α ^ (d + 1)) (by
      rw [← volume_boxAt hα (c j)]
      refine measure_mono (iUnion₂_subset fun k hk => ?_)
      obtain ⟨y, hy, hyQ⟩ := hk
      rintro z hz
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hz
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hy
      rw [hQ] at hyQ
      have e1 : frame (𝒻.ϱ j) (𝒻.p j) (shiftBy (tile T ℓ k) u) - c j =
          (frame (𝒻.ϱ j) (𝒻.p j) (shiftBy (tile T ℓ k) v) - c j) +
            (frame (𝒻.ϱ j) (𝒻.p j) u - frame (𝒻.ϱ j) (𝒻.p j) v) := by
        rw [shiftBy_apply, shiftBy_apply, frame_add, frame_add]; abel
      change _ - _ ∈ box α α
      rw [e1]
      exact shrunk_add hyQ ((norm_sub_le _ _).trans
        ((add_le_add (hr j u hu) (hr j v hv)).trans (by linarith))))
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h2 h3).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  rw [iUnion_sdiff]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    Finset.card_univ, mul_assoc]

end Family

end UniverseBirth
