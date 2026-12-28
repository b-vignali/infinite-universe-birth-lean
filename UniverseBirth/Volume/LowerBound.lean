/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.UpperBoundFrame

/-!
# Lower bound, by boxes at rest

A finite family of disjoint cubes `Q j`, each with an affine function `F j` with timelike gradient.
In the cube `Q j` the points are kept only in the inner parts of the boxes of a tiling at rest for
`F j`; then labels in different boxes are automatically ordered.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m : ℕ}

/-- The part of the box at distance `T` from the lateral faces. -/
def innerBox (T ℓ : ℝ) : Set (Mink d) :=
  {z | z.t ∈ Ioo 0 T ∧ ∀ i, z.x i ∈ Ioo (-(ℓ / 2) + T) (ℓ / 2 - T)}

lemma innerBox_subset {T ℓ : ℝ} (hT : 0 < T) : (innerBox T ℓ : Set (Mink d)) ⊆ box T ℓ := fun _ h =>
  ⟨h.1, fun i => ⟨by linarith [(h.2 i).1], by linarith [(h.2 i).2]⟩⟩

lemma abs_apply_le (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

/-- Two comparable points in inner boxes: same box, or increasing layers. -/
lemma tile_order {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {j k : Idx d} {z z' : Mink d}
    (hz : z - tile T ℓ j ∈ innerBox T ℓ) (hz' : z' - tile T ℓ k ∈ innerBox T ℓ) (h : z ≤ z') :
    j = k ∨ j.1 < k.1 := by
  have h1 : (z.t - j.1 * T) ∈ Ioo 0 T := hz.1
  have h2 : (z'.t - k.1 * T) ∈ Ioo 0 T := hz'.1
  have h3 : ‖z'.x - z.x‖ ≤ z'.t - z.t := h
  have h4 := norm_nonneg (z'.x - z.x)
  rcases lt_or_ge j.1 k.1 with hjk | hjk
  · exact Or.inr hjk
  · left
    have h5 : k.1 = j.1 := by
      by_contra hne
      have h6 : k.1 + 1 ≤ j.1 := by omega
      have h7 : ((k.1 : ℝ) + 1) * T ≤ j.1 * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h6) hT.le
      linarith [h1.1, h2.2]
    refine Prod.ext h5.symm (funext fun i => ?_)
    have h8 : (z.x i - j.2 i * ℓ) ∈ Ioo (-(ℓ / 2) + T) (ℓ / 2 - T) := hz.2 i
    have h9 : (z'.x i - k.2 i * ℓ) ∈ Ioo (-(ℓ / 2) + T) (ℓ / 2 - T) := hz'.2 i
    have h10 : |z'.x i - z.x i| ≤ ‖z'.x - z.x‖ := abs_apply_le (z'.x - z.x) i
    have h11 : |z'.x i - z.x i| < T := by
      rw [h5] at h2; linarith [h1.1, h2.2]
    have h12 := abs_lt.1 h11
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h6 : (j.2 i : ℝ) + 1 ≤ k.2 i := by exact_mod_cast hlt
      nlinarith [h8.2, h9.1]
    · have h6 : (k.2 i : ℝ) + 1 ≤ j.2 i := by exact_mod_cast hlt
      nlinarith [h8.1, h9.2]

/-- More points, smaller volume. -/
lemma logZw_anti {M : Type*} [PartialOrder M] {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {S T : Set M}
    (hT : T.Finite) (h : S ⊆ T) : logZw w T ≤ logZw w S := by
  have hS := hT.subset h
  refine Real.log_le_log (mul_pos (pow_pos hw _) (Z_pos hT)) ?_
  exact mul_le_mul (pow_le_pow_of_le_one hw.le hw1 (ncard_le_ncard h hT)) (Z_anti hT h)
    (Z_pos hT).le (pow_nonneg hw.le _)

/-- The data for the lower bound. -/
structure Family (J : Type*) (d : ℕ) (T ℓ : ℝ) where
  /-- the cubes -/
  Q : J → Set (Mink d)
  /-- the intensities -/
  ϱ : J → ℝ
  /-- the momenta of the frames -/
  p : J → EuclideanSpace ℝ (Fin d)
  /-- the affine functions -/
  F : J → Mink d → ℝ
  /-- their values at the origin -/
  a : J → ℝ
  /-- their increments in a box -/
  w : J → ℝ
  meas : ∀ j, MeasurableSet (Q j)
  disj : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)
  ϱ_pos : ∀ j, 0 < ϱ j
  w_pos : ∀ j, 0 < w j
  w_le : ∀ j, w j ≤ 1
  affine : ∀ j z, F j (frame (ϱ j) (p j) z) = a j + w j * (z.t / T)
  cross : ∀ i j, i ≠ j → ∀ z ∈ Q i, ∀ z' ∈ Q j, z ≤ z' → F i z + w i ≤ F j z' - w j

namespace Family

variable {J : Type*} {T ℓ : ℝ} (𝒻 : Family J d T ℓ)

/-- The box of index `k` in the cube `j`. -/
noncomputable def tileBox (j : J) (k : Idx d) : Set (Mink d) :=
  frame (𝒻.ϱ j) (𝒻.p j) '' (shiftBy (tile T ℓ k) '' box T ℓ)

/-- Its inner part. -/
noncomputable def tileInner (j : J) (k : Idx d) : Set (Mink d) :=
  frame (𝒻.ϱ j) (𝒻.p j) '' (shiftBy (tile T ℓ k) '' innerBox T ℓ)

/-- The points that are kept. -/
noncomputable def kept : Set (Mink d) := ⋃ j, 𝒻.Q j ∩ ⋃ k, 𝒻.tileInner j k

lemma tileInner_subset (hT : 0 < T) (j : J) (k : Idx d) : 𝒻.tileInner j k ⊆ 𝒻.tileBox j k :=
  image_mono (image_mono (innerBox_subset hT))

/-- The value of the affine function in a box. -/
lemma F_mem (hT : 0 < T) {j : J} {k : Idx d} {z : Mink d} (hz : z ∈ 𝒻.tileBox j k) :
    𝒻.a j + k.1 * 𝒻.w j ≤ 𝒻.F j z ∧ 𝒻.F j z ≤ 𝒻.a j + k.1 * 𝒻.w j + 𝒻.w j := by
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
  have hw := 𝒻.w_pos j
  have h1 : (shiftBy (tile T ℓ k) y).t = k.1 * T + y.t := rfl
  rw [𝒻.affine, h1, add_div, mul_div_cancel_right₀ _ hT.ne']
  have h2 : 0 ≤ y.t / T := div_nonneg hy.1.1.le hT.le
  have h3 : y.t / T ≤ 1 := (div_le_one hT).2 hy.1.2.le
  constructor <;> nlinarith

lemma inner_order (hT : 0 < T) (hℓ : 0 < ℓ) {j : J} {k k' : Idx d} {z z' : Mink d}
    (hz : z ∈ 𝒻.tileInner j k) (hz' : z' ∈ 𝒻.tileInner j k') (h : z ≤ z') : k = k' ∨ k.1 < k'.1 := by
  obtain ⟨y, ⟨u, hu, rfl⟩, rfl⟩ := hz
  obtain ⟨y', ⟨u', hu', rfl⟩, rfl⟩ := hz'
  rw [frame_le_iff (𝒻.ϱ_pos j)] at h
  refine tile_order hT hℓ ?_ ?_ h
  · change tile T ℓ k + u - tile T ℓ k ∈ _; rwa [add_sub_cancel_left]
  · change tile T ℓ k' + u' - tile T ℓ k' ∈ _; rwa [add_sub_cancel_left]

/-- **Compatibility of the boxes**: the volume is at least a product over the boxes. -/
theorem sum_le_logVol [Fintype J] (hT : 0 < T) (hℓ : 0 < ℓ) (b : Bounds (Mink d) m)
    (hlo : ∀ j, ∀ z ∈ 𝒻.Q j, (b.lo z : ℝ) / m ≤ 𝒻.F j z - 𝒻.w j)
    (hhi : ∀ j, ∀ z ∈ 𝒻.Q j, 𝒻.F j z + 𝒻.w j ≤ (b.hi z : ℝ) / m) (s : J → Finset (Idx d))
    (hs : ∀ j k, (𝒻.tileBox j k ∩ 𝒻.Q j).Nonempty → k ∈ s j) {S : Set (Mink d)} (hS : S.Finite)
    (hSk : S ⊆ 𝒻.kept) :
    ∑ j, ∑ k ∈ s j, logZw (𝒻.w j) (S ∩ (𝒻.Q j ∩ 𝒻.tileInner j k)) ≤ b.logVol S := by
  classical
  let K := Option (Σ j, s j)
  let β : Mink d → K := fun z =>
    if h : ∃ q : (Σ j, s j), z ∈ 𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2 then some h.choose else none
  have hβ : ∀ z ∈ S, ∃ q : (Σ j, s j), β z = some q ∧ z ∈ 𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2 := by
    intro z hz
    obtain ⟨j, hj, hk⟩ := mem_iUnion.1 (hSk hz)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hk
    have h : ∃ q : (Σ j, s j), z ∈ 𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2 :=
      ⟨⟨j, k, hs j k ⟨z, 𝒻.tileInner_subset hT j k hk, hj⟩⟩, hj, hk⟩
    exact ⟨h.choose, dite_eq_left h, h.choose_spec⟩
  have huniq : ∀ (q q' : Σ j, s j) (z : Mink d), z ∈ 𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2 →
      z ∈ 𝒻.Q q'.1 ∩ 𝒻.tileInner q'.1 q'.2 → q = q' := by
    rintro ⟨j, k, hk⟩ ⟨j', k', hk'⟩ z h1 h2
    have hj : j = j' := by
      by_contra hne
      exact disjoint_left.1 (𝒻.disj j j' hne) h1.1 h2.1
    subst hj
    have h3 := 𝒻.inner_order hT hℓ h1.2 h2.2 le_rfl
    have h4 := 𝒻.inner_order hT hℓ h2.2 h1.2 le_rfl
    have : k = k' := by
      rcases h3 with h | h
      · exact h
      · rcases h4 with h' | h'
        · exact h'.symm
        · exact absurd h (not_lt.2 h'.le)
    subst this; rfl
  let l' : K → Mink d → ℝ := fun c _ => c.elim 0 fun q => 𝒻.a q.1 + (q.2 : Idx d).1 * 𝒻.w q.1
  let s' : K → Mink d → ℝ := fun c _ =>
    c.elim 0 fun q => 𝒻.a q.1 + (q.2 : Idx d).1 * 𝒻.w q.1 + 𝒻.w q.1
  have h1 := prod_classes_le_Zb hS β (l := fun x => (b.lo x : ℝ) / m) (s := fun x => (b.hi x : ℝ) / m)
    (l' := l') (s' := s') (fun x hx => by
      obtain ⟨q, hq, hx'⟩ := hβ x hx
      rw [hq]
      have := 𝒻.F_mem hT (𝒻.tileInner_subset hT _ _ hx'.2)
      have := hlo q.1 x hx'.1
      change _ ≤ 𝒻.a q.1 + _
      linarith) (fun x hx => by
      obtain ⟨q, hq, hx'⟩ := hβ x hx
      rw [hq]
      have := 𝒻.F_mem hT (𝒻.tileInner_subset hT _ _ hx'.2)
      have := hhi q.1 x hx'.1
      change 𝒻.a q.1 + _ + _ ≤ _
      linarith) (fun x hx y hy hxy hne => by
      obtain ⟨q, hq, hx'⟩ := hβ x hx
      obtain ⟨q', hq', hy'⟩ := hβ y hy
      rw [hq, hq'] at hne ⊢
      change 𝒻.a q.1 + _ + 𝒻.w q.1 ≤ 𝒻.a q'.1 + _
      have e1 := 𝒻.F_mem hT (𝒻.tileInner_subset hT _ _ hx'.2)
      have e2 := 𝒻.F_mem hT (𝒻.tileInner_subset hT _ _ hy'.2)
      by_cases hj : q.1 = q'.1
      · obtain ⟨j, k, hk⟩ := q
        obtain ⟨j', k', hk'⟩ := q'
        obtain rfl : j = j' := hj
        rcases 𝒻.inner_order hT hℓ hx'.2 hy'.2 hxy with h | h
        · exact absurd (by congr) hne
        · have h5 : ((k.1 : ℝ) + 1) * 𝒻.w j ≤ k'.1 * 𝒻.w j :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h) (𝒻.w_pos j).le
          change 𝒻.a j + k.1 * 𝒻.w j + 𝒻.w j ≤ 𝒻.a j + k'.1 * 𝒻.w j
          linarith
      · have := 𝒻.cross _ _ hj x hx'.1 y hy'.1 hxy
        linarith)
  have hZ : ∀ q : (Σ j, s j), Zb (S ∩ β ⁻¹' {some q}) (l' (some q)) (s' (some q)) =
      𝒻.w q.1 ^ (S ∩ (𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2)).ncard *
        Z (S ∩ (𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2)) := by
    intro q
    have e : S ∩ β ⁻¹' {some q} = S ∩ (𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2) := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        obtain ⟨q', hq', h⟩ := hβ z hz
        have : some q' = some q := hq'.symm.trans hz'
        rw [Option.some.injEq] at this
        rw [← this]; exact ⟨hz, h⟩
      · rintro ⟨hz, h⟩
        obtain ⟨q', hq', h'⟩ := hβ z hz
        exact ⟨hz, hq'.trans (congrArg some (huniq _ _ z h' h))⟩
    rw [e]
    exact Zb_const (hS.subset inter_subset_left) _ (𝒻.w_pos _)
  have hZ0 : Zb (S ∩ β ⁻¹' {none}) (l' none) (s' none) = 1 := by
    have e : S ∩ β ⁻¹' {none} = ∅ := eq_empty_of_forall_notMem fun z ⟨hz, hz'⟩ => by
      obtain ⟨q', hq', -⟩ := hβ z hz
      have h2 : β z = none := hz'
      rw [hq'] at h2; exact Option.some_ne_none _ h2
    rw [e, Zb_eq]
    have : between (∅ : Set (Mink d)) (l' none) (s' none) = univ :=
      eq_univ_of_forall fun f => ⟨fun i => i.2.elim, fun i => i.2.elim⟩
    rw [this, volume_pi, Measure.pi_univ]; simp
  rw [Fintype.prod_option, hZ0, one_mul] at h1
  simp only [hZ] at h1
  have hpos : ∀ q : (Σ j, s j), 0 < 𝒻.w q.1 ^ (S ∩ (𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2)).ncard *
      Z (S ∩ (𝒻.Q q.1 ∩ 𝒻.tileInner q.1 q.2)) := fun q =>
    mul_pos (pow_pos (𝒻.w_pos _) _) (Z_pos (hS.subset inter_subset_left))
  have h2 := Real.log_le_log (Finset.prod_pos fun q _ => hpos q) h1
  rw [Real.log_prod fun q _ => (hpos q).ne', Fintype.sum_sigma] at h2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h2
  exact (Finset.sum_coe_sort (s j) fun k => logZw (𝒻.w j) (S ∩ (𝒻.Q j ∩ 𝒻.tileInner j k))).symm

lemma measurableSet_tileBox (j : J) (k : Idx d) : MeasurableSet (𝒻.tileBox j k) :=
  (frame_measurableEmbedding (𝒻.ϱ_pos j) _).measurableSet_image.2
    ((measurableEmbedding_addLeft (tile T ℓ k)).measurableSet_image.2 (measurableSet_box T ℓ))

lemma measurableSet_innerBox (T ℓ : ℝ) : MeasurableSet (innerBox T ℓ : Set (Mink d)) := by
  have : (innerBox T ℓ : Set (Mink d)) = (fun z : Mink d => z.t) ⁻¹' Ioo 0 T ∩
      ⋂ i, (fun z : Mink d => z.x i) ⁻¹' Ioo (-(ℓ / 2) + T) (ℓ / 2 - T) := by
    ext z; simp [innerBox]
  rw [this]
  exact (continuous_t.measurable measurableSet_Ioo).inter
    (MeasurableSet.iInter fun i => (continuous_x_apply i).measurable measurableSet_Ioo)

lemma measurableSet_tileInner (j : J) (k : Idx d) : MeasurableSet (𝒻.tileInner j k) :=
  (frame_measurableEmbedding (𝒻.ϱ_pos j) _).measurableSet_image.2
    ((measurableEmbedding_addLeft (tile T ℓ k)).measurableSet_image.2 (measurableSet_innerBox T ℓ))

lemma measurableSet_kept [Fintype J] : MeasurableSet 𝒻.kept :=
  MeasurableSet.iUnion fun j => (𝒻.meas j).inter
    (MeasurableSet.iUnion fun k => 𝒻.measurableSet_tileInner j k)

lemma volume_tileBox (j : J) (k : Idx d) :
    ENNReal.ofReal (𝒻.ϱ j) * volume (𝒻.tileBox j k) = volume (box T ℓ : Set (Mink d)) := by
  rw [← volume_preimage_frame (𝒻.ϱ_pos j) (𝒻.p j), tileBox,
    preimage_image_eq _ (frame_measurableEmbedding (𝒻.ϱ_pos j) _).injective]
  have h := measure_preimage_add (volume : Measure (Mink d)) (tile T ℓ k)
    (shiftBy (tile T ℓ k) '' box T ℓ)
  rw [← h]
  congr 1
  exact preimage_image_eq _ (shiftBy (tile T ℓ k)).injective

lemma disjoint_tileBox (hT : 0 < T) (hℓ : 0 < ℓ) (j : J) {k k' : Idx d} (h : k ≠ k') :
    Disjoint (𝒻.tileBox j k) (𝒻.tileBox j k') := by
  refine (disjoint_image_iff (frame_measurableEmbedding (𝒻.ϱ_pos j) _).injective).2 ?_
  refine (disjoint_tiles hT hℓ 0 h).mono ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    change tile T ℓ k + z - (tile T ℓ k + 0) ∈ halfBox T ℓ
    rw [add_zero, add_sub_cancel_left]; exact box_subset_halfBox T ℓ hz
  · rintro _ ⟨z, hz, rfl⟩
    change tile T ℓ k' + z - (tile T ℓ k' + 0) ∈ halfBox T ℓ
    rw [add_zero, add_sub_cancel_left]; exact box_subset_halfBox T ℓ hz

/-- The number of boxes in a region. -/
lemma card_mul_le (hT : 0 < T) (hℓ : 0 < ℓ) (j : J) {A : Set (Mink d)} {V : ℝ} (hV : 0 ≤ V)
    (hA : volume A ≤ ENNReal.ofReal V) (s : Finset (Idx d)) (hs : ∀ k ∈ s, 𝒻.tileBox j k ⊆ A) :
    (s.card : ℝ) * (T * ℓ ^ d) ≤ 𝒻.ϱ j * V := by
  have h1 : ∑ k ∈ s, volume (𝒻.tileBox j k) ≤ volume A := by
    rw [← measure_biUnion_finset (fun k _ k' _ h => 𝒻.disjoint_tileBox hT hℓ j h)
      fun k _ => 𝒻.measurableSet_tileBox j k]
    exact measure_mono (iUnion₂_subset hs)
  have h2 := mul_le_mul_right (h1.trans hA) (ENNReal.ofReal (𝒻.ϱ j))
  rw [Finset.mul_sum] at h2
  simp only [volume_tileBox] at h2
  have h3 : volume (box T ℓ : Set (Mink d)) = ENNReal.ofReal (T * ℓ ^ d) := by
    rw [volume_box, ENNReal.ofReal_mul hT.le, ENNReal.ofReal_pow hℓ.le]
  rw [Finset.sum_const, h3, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (𝒻.ϱ_pos j).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (𝒻.ϱ_pos j).le hV)] at h2
  exact h2

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω}
  {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr'] {μ : Measure (Mink d)}
  {X : Ω → Set (Mink d)} {P : Ω' → Set (Mink d)}

lemma lawF_logZw (w : ℝ) : LawF (logZw w : Set (Mink d) → ℝ) :=
  measurable_of_orderType Mink.measurableSet_le' fun _ _ ⟨e⟩ => logZw_congr w e

lemma integrable_logZw {w : ℝ} (hw : 0 < w) (hX : IsPoissonProcess μ Pr X) {A : Set (Mink d)}
    (hA : MeasurableSet A) (hf : μ A < ∞) : Integrable (fun ω => logZw w (X ω ∩ A)) Pr := by
  have h2 := (identDistrib_law' hX hX hA hf (fun _ _ _ => rfl) (lawF_logZw w)).aemeasurable_fst
  refine (((integrable_ncard hX hA hf).mul_const |Real.log w|).add
    (integrable_ncard_sq hX hA hf)).mono' h2.aestronglyMeasurable ?_
  filter_upwards [hX.ae_finite hA hf] with ω hω
  rw [logZw_eq hw hω]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_log_Z_le hω))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- One box, with fewer points than in the homogeneous case. -/
lemma mean_tile_ge (hT : 0 < T) (hℓ : 0 < ℓ) (hX : IsPoissonProcess μ Pr X)
    (hP : IsPoissonProcess volume Pr' P)
    (hμ : ∀ j, ∀ A ⊆ 𝒻.Q j, MeasurableSet A → μ A ≤ ENNReal.ofReal (𝒻.ϱ j) * volume A)
    (hQf : ∀ j, volume (𝒻.Q j) < ∞) (j : J) (k : Idx d) :
    Integrable (fun ω => logZw (𝒻.w j) (X ω ∩ (𝒻.Q j ∩ 𝒻.tileInner j k))) Pr ∧
    (T * ℓ ^ d) * Real.log (𝒻.w j) + ∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr' ≤
      ∫ ω, logZw (𝒻.w j) (X ω ∩ (𝒻.Q j ∩ 𝒻.tileInner j k)) ∂Pr := by
  have hϱ := 𝒻.ϱ_pos j
  have hF := lawF_logZw (d := d) (𝒻.w j)
  have : SigmaFinite (ENNReal.ofReal (𝒻.ϱ j) • (volume : Measure (Mink d))) :=
    inferInstanceAs (SigmaFinite (Real.toNNReal (𝒻.ϱ j) • (volume : Measure (Mink d))))
  have : NullSingletonClass (ENNReal.ofReal (𝒻.ϱ j) • (volume : Measure (Mink d))) :=
    ⟨fun x => by change _ * volume {x} = 0; rw [measure_singleton, mul_zero]⟩
  obtain ⟨Ω₀, _, Pr₀, _, Y, hY⟩ := exists_poisson (ENNReal.ofReal (𝒻.ϱ j) • (volume : Measure (Mink d)))
  set C := 𝒻.Q j ∩ 𝒻.tileInner j k
  have hCm : MeasurableSet C := (𝒻.meas j).inter (𝒻.measurableSet_tileInner j k)
  have hBm := 𝒻.measurableSet_tileBox j k
  have hCB : C ⊆ 𝒻.tileBox j k := inter_subset_right.trans (𝒻.tileInner_subset hT j k)
  have hCf : (ENNReal.ofReal (𝒻.ϱ j) • (volume : Measure (Mink d))) C < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono inter_subset_left) (hQf j))
  have hBf : (ENNReal.ofReal (𝒻.ϱ j) • (volume : Measure (Mink d))) (𝒻.tileBox j k) < ∞ := by
    change ENNReal.ofReal (𝒻.ϱ j) * volume (𝒻.tileBox j k) < ∞
    rw [volume_tileBox]; exact volume_box_lt_top T ℓ
  have hXf : μ C < ∞ := (hμ j C inter_subset_left hCm).trans_lt hCf
  have hi := integrable_logZw (𝒻.w_pos j) hX hCm hXf
  refine ⟨hi, ?_⟩
  have h1 := integral_anti hX hY hCm hCf (fun A hA hAm => hμ j A (hA.trans inter_subset_left) hAm) hF
    (fun S A hA _ h => logZw_anti (𝒻.w_pos j) (𝒻.w_le j) hA h) hi (integrable_logZw (𝒻.w_pos j) hY hCm hCf)
  refine le_trans ?_ h1
  have h2 : ∫ ω, logZw (𝒻.w j) (Y ω ∩ 𝒻.tileBox j k) ∂Pr₀ ≤ ∫ ω, logZw (𝒻.w j) (Y ω ∩ C) ∂Pr₀ := by
    refine integral_mono_ae (integrable_logZw (𝒻.w_pos j) hY hBm hBf) (integrable_logZw (𝒻.w_pos j) hY hCm hCf) ?_
    filter_upwards [hY.ae_finite hBm hBf] with ω hω
    exact logZw_anti (𝒻.w_pos j) (𝒻.w_le j) hω (inter_subset_inter_right _ hCB)
  refine le_trans (le_of_eq ?_) h2
  have hB' : MeasurableSet (shiftBy (tile T ℓ k) '' box T ℓ) :=
    (measurableEmbedding_addLeft (tile T ℓ k)).measurableSet_image.2 (measurableSet_box T ℓ)
  have hpre : shiftBy (tile T ℓ k) ⁻¹' (shiftBy (tile T ℓ k) '' box T ℓ) = box T ℓ :=
    preimage_image_eq _ (shiftBy (tile T ℓ k)).injective
  have hvol : volume (shiftBy (tile T ℓ k) '' box T ℓ) = volume (box T ℓ : Set (Mink d)) := by
    have h := measure_preimage_add (volume : Measure (Mink d)) (tile T ℓ k)
      (shiftBy (tile T ℓ k) '' box T ℓ)
    rw [← h]; exact congrArg volume hpre
  have h3 := (integral_logZw hP hϱ hY (𝒻.p j) hB' (by rw [hvol]; exact volume_box_lt_top T ℓ)
    (𝒻.w_pos j)).2
  have h4 : ∫ ω, Real.log (Z (P ω ∩ shiftBy (tile T ℓ k) '' box T ℓ)) ∂Pr' =
      ∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr' := by
    have h := identDistrib_law hP hP (measurableEmbedding_addLeft (tile T ℓ k)) hB'
      (by rw [hvol]; exact volume_box_lt_top T ℓ)
      (fun A _ _ => measure_preimage_add volume (tile T ℓ k) A)
      (F := fun S => Real.log (Z S)) (F' := fun S => Real.log (Z S))
      (show LawF (fun S : Set (Mink d) => Real.log (Z S)) from fun n =>
        measurable_of_orderType Mink.measurableSet_le'
          (F := fun S : Set (Mink d) => Real.log (Z S))
          (fun _ _ ⟨e⟩ => congrArg Real.log (Z_congr e)) n)
      (fun S _ => congrArg Real.log (Z_congr (⟨Equiv.Set.image _ S (shiftBy (tile T ℓ k)).injective, by
        intro y z; exact (shiftBy (tile T ℓ k)).le_iff_le⟩ : S ≃o ↥(shiftBy (tile T ℓ k) '' S)).symm))
    have h' := h.integral_eq
    have e : (fun z : Mink d => tile T ℓ k + z) ⁻¹' (shiftBy (tile T ℓ k) '' box T ℓ) = box T ℓ := hpre
    rw [e] at h'
    exact h'.symm
  rw [tileBox, h3, h4, hvol, volume_box, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hT.le, ENNReal.toReal_ofReal hℓ.le]

/-- **Lower bound for the mean.** -/
theorem lower_mean [Fintype J] (hT : 0 < T) (hℓ : 0 < ℓ) (b : Bounds (Mink d) m)
    (hl : Measurable b.lo) (hh : Measurable b.hi)
    (hlo : ∀ j, ∀ z ∈ 𝒻.Q j, (b.lo z : ℝ) / m ≤ 𝒻.F j z - 𝒻.w j)
    (hhi : ∀ j, ∀ z ∈ 𝒻.Q j, 𝒻.F j z + 𝒻.w j ≤ (b.hi z : ℝ) / m)
    (hX : IsPoissonProcess μ Pr X) (hP : IsPoissonProcess volume Pr' P)
    (hμ : ∀ j, ∀ A ⊆ 𝒻.Q j, MeasurableSet A → μ A ≤ ENNReal.ofReal (𝒻.ϱ j) * volume A)
    (hQf : ∀ j, volume (𝒻.Q j) < ∞) (V : J → ℝ) (hV0 : ∀ j, 0 ≤ V j)
    (hV : ∀ j, volume (⋃ k ∈ {k | (𝒻.tileBox j k ∩ 𝒻.Q j).Nonempty}, 𝒻.tileBox j k)
      ≤ ENNReal.ofReal (V j)) :
    ∑ j, 𝒻.ϱ j * V j * ((T * ℓ ^ d) * Real.log (𝒻.w j) + ∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr') ≤
      (T * ℓ ^ d) * ∫ ω, b.logVol (X ω ∩ 𝒻.kept) ∂Pr := by
  classical
  have hκ : 0 < T * ℓ ^ d := by positivity
  set E := ∫ ω, Real.log (Z (P ω ∩ box T ℓ)) ∂Pr'
  have hE : E ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hP.ae_finite (measurableSet_box T ℓ) (volume_box_lt_top T ℓ)] with ω hω
    exact Real.log_nonpos (Z_pos hω).le (Z_le_one hω)
  have he : ∀ j, (T * ℓ ^ d) * Real.log (𝒻.w j) + E ≤ 0 := fun j => by
    have := mul_nonpos_of_nonneg_of_nonpos hκ.le (Real.log_nonpos (𝒻.w_pos j).le (𝒻.w_le j))
    linarith
  have hc : ∀ j, ∀ s : Finset (Idx d), (∀ k ∈ s, (𝒻.tileBox j k ∩ 𝒻.Q j).Nonempty) →
      (s.card : ℝ) * (T * ℓ ^ d) ≤ 𝒻.ϱ j * V j := fun j s hs =>
    𝒻.card_mul_le hT hℓ j (hV0 j) (hV j) s fun k hk =>
      subset_biUnion_of_mem (u := fun k => 𝒻.tileBox j k) (hs k hk)
  have hfin : ∀ j, {k | (𝒻.tileBox j k ∩ 𝒻.Q j).Nonempty}.Finite := by
    intro j
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (𝒻.ϱ j * V j / (T * ℓ ^ d))
    obtain ⟨s, hs, hsn⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq n
    have := hc j s fun k hk => hs hk
    rw [hsn, ← le_div_iff₀ hκ] at this
    linarith
  let s : J → Finset (Idx d) := fun j => (hfin j).toFinset
  have hs : ∀ j k, (𝒻.tileBox j k ∩ 𝒻.Q j).Nonempty ↔ k ∈ s j := fun j k =>
    ((hfin j).mem_toFinset).symm
  have hQμ : ∀ j, μ (𝒻.Q j) < ∞ := fun j => (hμ j _ le_rfl (𝒻.meas j)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hQf j))
  have hkf : μ 𝒻.kept < ∞ := by
    refine lt_of_le_of_lt (measure_mono (iUnion_mono fun j => inter_subset_left)) ?_
    refine (measure_iUnion_fintype_le _ _).trans_lt ?_
    exact ENNReal.sum_lt_top.2 fun j _ => hQμ j
  have hkm := 𝒻.measurableSet_kept
  have hD := fun j k => 𝒻.mean_tile_ge hT hℓ hX hP hμ hQf j k
  have h1 : ∑ j, ∑ k ∈ s j, ∫ ω, logZw (𝒻.w j) (X ω ∩ (𝒻.Q j ∩ 𝒻.tileInner j k)) ∂Pr ≤
      ∫ ω, b.logVol (X ω ∩ 𝒻.kept) ∂Pr := by
    have h2 : ∑ j, ∑ k ∈ s j, ∫ ω, logZw (𝒻.w j) (X ω ∩ (𝒻.Q j ∩ 𝒻.tileInner j k)) ∂Pr =
        ∫ ω, ∑ j, ∑ k ∈ s j, logZw (𝒻.w j) (X ω ∩ (𝒻.Q j ∩ 𝒻.tileInner j k)) ∂Pr := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hD j k).1]
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun k _ => (hD j k).1).symm
    rw [h2]
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (hD j k).1) (b.integrable_logVol (b.lawF Mink.measurableSet_le' hl hh) hX hkm hkf) ?_
    filter_upwards [hX.ae_finite hkm hkf] with ω hω
    refine le_trans (le_of_eq ?_) (𝒻.sum_le_logVol hT hℓ b hlo hhi s (fun j k h => (hs j k).1 h) hω
      inter_subset_right)
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have h7 : 𝒻.Q j ∩ 𝒻.tileInner j k ⊆ 𝒻.kept :=
      (inter_subset_inter_right _ (subset_iUnion (fun k => 𝒻.tileInner j k) k)).trans
      (subset_iUnion (fun j => 𝒻.Q j ∩ ⋃ k, 𝒻.tileInner j k) j)
    rw [inter_assoc, inter_eq_right.2 h7]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hκ.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h3 : ((s j).card : ℝ) * ((T * ℓ ^ d) * Real.log (𝒻.w j) + E) ≤
      ∑ k ∈ s j, ∫ ω, logZw (𝒻.w j) (X ω ∩ (𝒻.Q j ∩ 𝒻.tileInner j k)) ∂Pr := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun k _ => (hD j k).2
  have h4 := hc j (s j) fun k hk => (hs j k).2 hk
  have h5 := mul_le_mul_of_nonneg_left h3 hκ.le
  have h6 := mul_le_mul_of_nonpos_right h4 (he j)
  nlinarith

end Family

end UniverseBirth
