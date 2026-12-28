/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Translation
public import UniverseBirth.Labeling.LogVolume

/-!
# Tiling of Minkowski space by translates of a box
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace UniverseBirth

namespace Mink

variable {d : ℕ}

/-- The indices of the tiles. -/
abbrev Idx (d : ℕ) : Type := ℤ × (Fin d → ℤ)

/-- The translation of a tile of height `T` and side `ℓ`. -/
noncomputable def tile (T ℓ : ℝ) : Idx d →+ Mink d where
  toFun k := (k.1 * T, WithLp.toLp 2 fun i => (k.2 i : ℝ) * ℓ)
  map_zero' := by
    refine Mink.ext (by change ((0 : ℤ) : ℝ) * T = 0; simp) ?_
    ext i; change ((0 : ℤ) : ℝ) * ℓ = 0; simp
  map_add' j k := by
    refine Mink.ext ?_ ?_
    · change ((j.1 + k.1 : ℤ) : ℝ) * T = j.1 * T + k.1 * T
      push_cast; ring
    · ext i
      change ((j.2 i + k.2 i : ℤ) : ℝ) * ℓ = j.2 i * ℓ + k.2 i * ℓ
      push_cast; ring

lemma tile_t (T ℓ : ℝ) (k : Idx d) : (tile T ℓ k).t = k.1 * T := rfl
lemma tile_x (T ℓ : ℝ) (k : Idx d) (i : Fin d) : (tile T ℓ k).x i = k.2 i * ℓ := rfl

/-- The half-open box. -/
def halfBox (T ℓ : ℝ) : Set (Mink d) :=
  {z | z.t ∈ Ico 0 T ∧ ∀ i, z.x i ∈ Ico (-(ℓ / 2)) (ℓ / 2)}

/-- The open box. -/
def box (T ℓ : ℝ) : Set (Mink d) := {z | z.t ∈ Ioo 0 T ∧ ∀ i, z.x i ∈ Ioo (-(ℓ / 2)) (ℓ / 2)}

lemma continuous_x_apply (i : Fin d) : Continuous fun z : Mink d => z.x i :=
  (EuclideanSpace.proj i).continuous.comp continuous_x

lemma measurableSet_halfBox (T ℓ : ℝ) : MeasurableSet (halfBox T ℓ : Set (Mink d)) := by
  have : (halfBox T ℓ : Set (Mink d)) = (fun z : Mink d => z.t) ⁻¹' Ico 0 T ∩
      ⋂ i, (fun z : Mink d => z.x i) ⁻¹' Ico (-(ℓ / 2)) (ℓ / 2) := by
    ext z; simp [halfBox]
  rw [this]
  exact (continuous_t.measurable measurableSet_Ico).inter
    (MeasurableSet.iInter fun i => (continuous_x_apply i).measurable measurableSet_Ico)

lemma measurableSet_box (T ℓ : ℝ) : MeasurableSet (box T ℓ : Set (Mink d)) := by
  have : (box T ℓ : Set (Mink d)) = (fun z : Mink d => z.t) ⁻¹' Ioo 0 T ∩
      ⋂ i, (fun z : Mink d => z.x i) ⁻¹' Ioo (-(ℓ / 2)) (ℓ / 2) := by
    ext z; simp [box]
  rw [this]
  exact (continuous_t.measurable measurableSet_Ioo).inter
    (MeasurableSet.iInter fun i => (continuous_x_apply i).measurable measurableSet_Ioo)

lemma box_subset_halfBox (T ℓ : ℝ) : (box T ℓ : Set (Mink d)) ⊆ halfBox T ℓ := fun _ h =>
  ⟨Ioo_subset_Ico_self h.1, fun i => Ioo_subset_Ico_self (h.2 i)⟩

/-- The volume of a product set. -/
lemma volume_prod_pi (A : Set ℝ) (B : Fin d → Set ℝ) :
    volume {z : Mink d | z.t ∈ A ∧ ∀ i, z.x i ∈ B i} = volume A * ∏ i, volume (B i) := by
  have h1 : {z : Mink d | z.t ∈ A ∧ ∀ i, z.x i ∈ B i} =
      A ×ˢ ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' (univ.pi B)) := by
    ext z
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, fun i _ => h' i⟩
    · rintro ⟨h, h'⟩; exact ⟨h, fun i => h' i (mem_univ i)⟩
  have h2 : volume (A ×ˢ ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' (univ.pi B)) :
      Set (Mink d)) = volume A *
        volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' (univ.pi B)) :=
    Measure.prod_prod (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) _ _
  refine (congrArg volume h1).trans (h2.trans ?_)
  congr 1
  have hp := PiLp.volume_preserving_ofLp (Fin d)
  rw [hp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding,
    volume_pi_pi]

lemma volume_halfBox (T ℓ : ℝ) :
    volume (halfBox T ℓ : Set (Mink d)) = ENNReal.ofReal T * ENNReal.ofReal ℓ ^ d := by
  rw [halfBox, volume_prod_pi, Real.volume_Ico]
  simp

lemma volume_box (T ℓ : ℝ) :
    volume (box T ℓ : Set (Mink d)) = ENNReal.ofReal T * ENNReal.ofReal ℓ ^ d := by
  rw [box, volume_prod_pi, Real.volume_Ioo]
  simp

/-- Every point lies in exactly one tile. -/
lemma existsUnique_tile {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) (z : Mink d) :
    ∃! k : Idx d, tile T ℓ k + z ∈ halfBox T ℓ := by
  have key : ∀ k : Idx d, tile T ℓ k + z ∈ halfBox T ℓ ↔
      z.t + k.1 • T ∈ Ico 0 (0 + T) ∧ ∀ i, z.x i + k.2 i • ℓ ∈ Ico (-(ℓ / 2)) (-(ℓ / 2) + ℓ) := by
    intro k
    have e1 : (tile T ℓ k + z).t = z.t + k.1 • T := by rw [t_add, tile_t, zsmul_eq_mul]; ring
    have e2 : ∀ i, (tile T ℓ k + z).x i = z.x i + k.2 i • ℓ := fun i => by
      change (tile T ℓ k).x i + z.x i = _
      rw [tile_x, zsmul_eq_mul]; ring
    change (tile T ℓ k + z).t ∈ _ ∧ (∀ i, (tile T ℓ k + z).x i ∈ _) ↔ _
    rw [e1, zero_add, show -(ℓ / 2) + ℓ = ℓ / 2 by ring]
    simp only [e2]
  simp only [key]
  obtain ⟨n, hn, hn'⟩ := existsUnique_add_zsmul_mem_Ico hT z.t 0
  choose k hk hk' using fun i => existsUnique_add_zsmul_mem_Ico hℓ (z.x i) (-(ℓ / 2))
  exact ⟨(n, k), ⟨hn, hk⟩, fun q hq => Prod.ext (hn' _ hq.1) (funext fun i => hk' i _ (hq.2 i))⟩

lemma isAddFundamentalDomain {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    IsAddFundamentalDomain (tile T ℓ : Idx d →+ Mink d).range (halfBox T ℓ : Set (Mink d))
      volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_halfBox T ℓ).nullMeasurableSet fun z => ?_
  obtain ⟨k, hk, hk'⟩ := existsUnique_tile hT hℓ z
  refine ⟨⟨_, k, rfl⟩, hk, ?_⟩
  rintro ⟨_, j, rfl⟩ hj
  exact Subtype.ext (congrArg (tile T ℓ) (hk' j hj))

/-- **Average over the positions of the tiling.** -/
theorem lintegral_le_of_tiles {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {G : Mink d → ℝ≥0∞} {c : ℝ≥0∞}
    (hG : Measurable G) (h : ∀ a : Mink d, ∀ s : Finset (Idx d), ∑ k ∈ s, G (tile T ℓ k + a) ≤ c) :
    ∫⁻ z, G z ≤ volume (halfBox T ℓ : Set (Mink d)) * c := by
  have : Countable (tile T ℓ : Idx d →+ Mink d).range :=
    (AddMonoidHom.rangeRestrict_surjective (tile T ℓ : Idx d →+ Mink d)).countable
  rw [(isAddFundamentalDomain hT hℓ).lintegral_eq_tsum'' G]
  refine (lintegral_tsum (μ := volume.restrict (halfBox T ℓ))
    (f := fun (g : (tile T ℓ : Idx d →+ Mink d).range) (a : Mink d) => G ((g : Mink d) + a))
    fun g => ((hG.comp (measurable_const_add (g : Mink d)))).aemeasurable).symm.trans_le ?_
  calc ∫⁻ a in halfBox T ℓ, ∑' g : (tile T ℓ : Idx d →+ Mink d).range, G ((g : Mink d) + a)
      ≤ ∫⁻ _ in (halfBox T ℓ : Set (Mink d)), c := by
        refine lintegral_mono fun a => ?_
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        classical
        choose f hf using fun g : (tile T ℓ : Idx d →+ Mink d).range => g.2
        have hinj : InjOn f s := fun g _ g' _ hgg => Subtype.ext (by rw [← hf g, ← hf g', hgg])
        calc ∑ g ∈ s, G ((g : Mink d) + a) = ∑ g ∈ s, G (tile T ℓ (f g) + a) :=
              Finset.sum_congr rfl fun g _ => by rw [hf]
          _ = ∑ k ∈ s.image f, G (tile T ℓ k + a) := 
              (Finset.sum_image (f := fun k => G (tile T ℓ k + a)) hinj).symm
          _ ≤ c := h a _
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- Different tiles are disjoint. -/
lemma disjoint_tiles {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) (a : Mink d) {j k : Idx d} (hjk : j ≠ k) :
    Disjoint {z : Mink d | z - (tile T ℓ j + a) ∈ halfBox T ℓ}
      {z : Mink d | z - (tile T ℓ k + a) ∈ halfBox T ℓ} := by
  refine disjoint_left.2 fun z h1 h2 => hjk ?_
  obtain ⟨i, -, hi⟩ := existsUnique_tile hT hℓ (z - a)
  have e : ∀ k, z - (tile T ℓ k + a) = tile T ℓ (-k) + (z - a) := fun k => by
    rw [map_neg]; abel
  have h1' := hi (-j) (by change _ ∈ _; rw [← e]; exact h1)
  have h2' := hi (-k) (by change _ ∈ _; rw [← e]; exact h2)
  exact neg_injective (h1'.trans h2'.symm)

end Mink

end UniverseBirth
