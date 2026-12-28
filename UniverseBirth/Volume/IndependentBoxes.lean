/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Labeling.Basic

/-!
# Independent boxes

If the points of a finite set lie in boxes, each box has its interval of labels, and the intervals
of comparable points in different boxes are ordered, then all labelings that are increasing in each
box with values in its interval are increasing. So `Z` is at least the product over the boxes.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace UniverseBirth

variable {M : Type*} [PartialOrder M]

lemma measurePreserving_curry {J : Type*} [Fintype J] (B : J → Set M) [∀ j, Fintype (B j)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (j : J) (_ : B j) => ℝ)) volume volume := by
  refine MeasurePreserving.symm
    (MeasurableEquiv.piCurry (fun (j : J) (_ : B j) => ℝ)).symm ⟨MeasurableEquiv.measurable _, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have h : (MeasurableEquiv.piCurry (fun (j : J) (_ : B j) => ℝ)).symm ⁻¹' (Set.pi univ s)
      = Set.pi univ fun j => Set.pi univ fun x : B j => s ⟨j, x⟩ := by
    ext g
    exact ⟨fun h j _ x _ => h ⟨j, x⟩ (mem_univ _), fun h p _ => h p.1 (mem_univ _) p.2 (mem_univ _)⟩
  rw [h, volume_pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun j _ => volume_pi_pi _

end UniverseBirth
