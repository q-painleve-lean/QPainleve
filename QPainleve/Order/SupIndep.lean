/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.ModularLattice

/-! # Intersections with a disjoint summand of a join -/

public section

variable {ι : Sort*} {L K : Type*} [CompleteLattice L] [CompleteLattice K]

/-- At one disjoint summand, a componentwise smaller family is recovered
by intersecting its supremum with that summand. -/
theorem Disjoint.iSup_inf_eq_of_le [IsModularLattice L] {A B : ι → L} {j : ι}
    (hd : Disjoint (B j) (⨆ i, ⨆ _ : i ≠ j, B i)) (h : ∀ i, A i ≤ B i) :
    (⨆ i, A i) ⊓ B j = A j := by
  rw [iSup_split_single A j, sup_inf_assoc_of_le _ (h j), inf_comm,
    (hd.mono_right (iSup₂_mono fun i _ ↦ h i)).eq_bot, sup_bot_eq]

namespace GaloisConnection

variable {f : L → K} {g : K → L} (h : GaloisConnection f g)
    {A : ι → L} {B : ι → K} {x : L}

include h

/-- A target summand disjoint from all the others recovers the image
of the corresponding source part, even if the remaining parts overlap. -/
theorem l_inf_of_disjoint [IsModularLattice K] (hx : (⨆ i, A i) = x)
    (hf : ∀ i, f (A i) ≤ B i) (j : ι) (hd : Disjoint (B j) (⨆ i, ⨆ _ : i ≠ j, B i)) :
    f (A j) = f x ⊓ B j := by
  simpa only [← h.l_iSup, hx] using (hd.iSup_inf_eq_of_le hf).symm

end GaloisConnection
