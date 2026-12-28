/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.LevelChoice

/-!
# Comparison of the labelings of one code with all labelings
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

variable {M : Type*} [PartialOrder M] {m m' : ℕ}

/-- No constraint: labels in `[0,1]`. -/
def fullBounds (M : Type*) [PartialOrder M] : Bounds M 1 where
  lo _ := 0
  hi _ := 1
  lo_mono := monotone_const
  hi_mono := monotone_const
  lt _ := le_rfl
  le _ := le_rfl

lemma fullBounds_logVol {S : Set M} (hS : S.Finite) :
    (fullBounds M).logVol S = Real.log (Z S) := by
  have h := Zb_const hS 0 one_pos
  rw [one_pow, one_mul] at h
  rw [Bounds.logVol, Bounds.vol, ← h]
  simp [fullBounds]

/-- **Comparison.** The labels in the good region `G` are replaced, on its part `K`, by labels
between the bounds `b'`; the labels in `O` are kept; the other points are deleted, then put back. -/
theorem compare (b : Bounds M m) (b' : Bounds M m') {S G K O : Set M} (hS : S.Finite)
    (hGO : Disjoint G O) (hKG : K ⊆ G) (h1 : ∀ y ∈ K, (b.hi y : ℝ) / m ≤ b'.lo y / m')
    (h2 : ∀ x ∈ O, ∀ y ∈ K, y ≤ x → (b'.hi y : ℝ) / m' ≤ b.lo x / m) {R : ℝ}
    (hR : (S.ncard : ℝ) ≤ R) :
    b.logVol S - Real.log (Z S) ≤ b.logVol (S ∩ G) - b'.logVol (S ∩ K) +
      (S \ (O ∪ K)).ncard * Real.log R := by
  classical
  have hle : ∀ {n : ℕ} (c : Bounds M n) (x : M), (0 : ℝ) ≤ c.lo x / n ∧ (c.hi x : ℝ) / n ≤ 1 :=
    fun c x => ⟨by positivity, (div_le_one (by exact_mod_cast c.m_pos x)).2
      (by exact_mod_cast c.le x)⟩
  have hf : ∀ T, (S ∩ T).Finite := fun T => hS.subset inter_subset_left
  have hdK : ∀ x ∈ K, x ∉ O := fun x hx => disjoint_left.1 hGO (hKG hx)
  -- upper bound
  have a1 : b.vol S ≤ b.vol (S ∩ G) * b.vol (S ∩ O) := by
    refine (b.vol_anti hS (inter_subset_left (t := G ∪ O))).trans ?_
    have h := Zb_le_prod_classes (hf (G ∪ O)) (fun x => decide (x ∈ G))
      (fun x => (b.lo x : ℝ) / m) (fun x => (b.hi x : ℝ) / m)
    rw [Fintype.prod_bool] at h
    have e1 : S ∩ (G ∪ O) ∩ (fun x => decide (x ∈ G)) ⁻¹' {true} = S ∩ G := by
      ext x; simp; tauto
    have e2 : S ∩ (G ∪ O) ∩ (fun x => decide (x ∈ G)) ⁻¹' {false} = S ∩ O := by
      ext x
      have : x ∈ G → x ∉ O := fun h => disjoint_left.1 hGO h
      simp; tauto
    rw [e1, e2] at h
    exact h
  -- lower bound
  have a2 : b'.vol (S ∩ K) * b.vol (S ∩ O) ≤ (fullBounds M).vol (S ∩ (O ∪ K)) := by
    have h := prod_classes_le_Zb (hf (O ∪ K)) (fun x => decide (x ∈ K))
      (l := fun x => ((fullBounds M).lo x : ℝ) / (1 : ℕ)) (s := fun x => ((fullBounds M).hi x : ℝ) / (1 : ℕ))
      (l' := fun j x => cond j ((b'.lo x : ℝ) / m') ((b.lo x : ℝ) / m))
      (s' := fun j x => cond j ((b'.hi x : ℝ) / m') ((b.hi x : ℝ) / m)) (fun x _ => by
        by_cases hx : x ∈ K <;> simp [hx, fullBounds] <;> positivity) (fun x _ => by
        by_cases hx : x ∈ K
        · simpa [hx, fullBounds] using (hle b' x).2
        · simpa [hx, fullBounds] using (hle b x).2) (by
        rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy hne
        by_cases hxK : x ∈ K
        · by_cases hyK : y ∈ K
          · exact absurd (by simp [hxK, hyK]) hne
          · have hyO : y ∈ O := hy.resolve_right hyK
            simpa [hxK, hyK] using h2 y hyO x hxK hxy
        · by_cases hyK : y ∈ K
          · have h3 : (b.hi x : ℝ) / m ≤ b.hi y / m := by gcongr; exact b.hi_mono hxy
            simpa [hxK, hyK] using h3.trans (h1 y hyK)
          · exact absurd (by simp [hxK, hyK]) hne)
    rw [Fintype.prod_bool] at h
    have e1 : S ∩ (O ∪ K) ∩ (fun x => decide (x ∈ K)) ⁻¹' {true} = S ∩ K := by
      ext x; simp; tauto
    have e2 : S ∩ (O ∪ K) ∩ (fun x => decide (x ∈ K)) ⁻¹' {false} = S ∩ O := by
      ext x
      have := hdK x
      simp; tauto
    rw [e1, e2] at h
    exact h
  have p1 := b.vol_pos (hf G)
  have p2 := b.vol_pos (hf O)
  have p3 := b'.vol_pos (hf K)
  have l1 := Real.log_le_log (b.vol_pos hS) a1
  rw [Real.log_mul p1.ne' p2.ne'] at l1
  have l2 := Real.log_le_log (mul_pos p3 p2) a2
  rw [Real.log_mul p3.ne' p2.ne'] at l2
  have hu : S ∩ (O ∪ K) ∪ S \ (O ∪ K) = S := inter_union_sdiff _ _
  have l3 := (fullBounds M).logVol_union (hf (O ∪ K)) (hS.subset sdiff_subset : (S \ (O ∪ K)).Finite)
    (R := R) (by rw [hu]; exact hR) le_rfl
  rw [hu, fullBounds_logVol hS, Nat.cast_one, one_mul] at l3
  change Real.log _ - _ ≤ Real.log _ - Real.log _ + _
  change Real.log _ - _ ≤ _ at l3
  linarith

end UniverseBirth
