/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.SupIndep

/-! # Images of a join decomposition under a left adjoint -/

public section

variable {ι L K : Type*} [CompleteLattice L] [CompleteLattice K]

/-- At one disjoint summand, a componentwise smaller family is recovered
by intersecting its supremum with that summand. -/
theorem Disjoint.iSup_inf_eq_of_le [IsModularLattice L] {A B : ι → L} {j : ι}
    (hd : Disjoint (B j) (⨆ i, ⨆ _ : i ≠ j, B i)) (h : ∀ i, A i ≤ B i) :
    (⨆ i, A i) ⊓ B j = A j := by
  rw [iSup_split_single A j, sup_inf_assoc_of_le _ (h j), inf_comm,
    (hd.mono_right (iSup₂_mono fun i _ ↦ h i)).eq_bot, sup_bot_eq]

/-- Increasing just one member adjoins its new value to the old supremum. -/
theorem iSup_eq_sup_of_eq_off {A B : ι → L} (j : ι) (h : A j ≤ B j)
    (he : ∀ i, i ≠ j → B i = A i) : (⨆ i, B i) = (⨆ i, A i) ⊔ B j := by
  refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (iSup_mono ?_) (le_iSup B j))
  · by_cases hij : i = j
    · exact hij ▸ le_sup_right
    · exact (he i hij).le.trans ((le_iSup A i).trans le_sup_left)
  · intro i
    by_cases hij : i = j
    · exact hij ▸ h
    · exact (he i hij).ge

namespace GaloisConnection

variable {f : L → K} {g : K → L} (h : GaloisConnection f g)
    {A : ι → L} {B : ι → K} {x : L}

include h

/-- A left adjoint sends a join below a bound exactly when every
summand maps below its intersection with the corresponding target. -/
theorem l_le_iff_of_iSup_eq (hx : (⨆ i, A i) = x)
    (hf : ∀ i, f (A i) ≤ B i) {y : K} :
    f x ≤ y ↔ ∀ i, f (A i) ≤ y ⊓ B i := by
  rw [← hx, h.l_iSup, iSup_le_iff]
  exact forall_congr' fun i ↦ ⟨fun h ↦ le_inf h (hf i), fun h ↦ h.trans inf_le_left⟩

/-- A target summand disjoint from all the others recovers the image
of the corresponding source part, even if the remaining parts overlap. -/
theorem l_inf_of_disjoint [IsModularLattice K] (hx : (⨆ i, A i) = x)
    (hf : ∀ i, f (A i) ≤ B i) (j : ι) (hd : Disjoint (B j) (⨆ i, ⨆ _ : i ≠ j, B i)) :
    f (A j) = f x ⊓ B j := by
  simpa only [← h.l_iSup, hx] using (hd.iSup_inf_eq_of_le hf).symm

end GaloisConnection
