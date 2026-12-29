/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Order.SupIndep

/-! # Intersections with a disjoint summand of a join -/

public section

variable {ι : Sort*} {L K : Type*} [CompleteLattice L] [CompleteLattice K]

/-- At one disjoint summand, a componentwise smaller family is recovered
by intersecting its supremum with that summand. -/
theorem Disjoint.iSup_inf_eq_of_le [IsModularLattice L] {A B : ι → L} {j : ι}
    (hd : Disjoint (B j) (⨆ i, ⨆ _ : i ≠ j, B i)) (h : ∀ i, A i ≤ B i) :
    (⨆ i, A i) ⊓ B j = A j := by
  let pair (f : ι → L) (b : Bool) := if b then f j else ⨆ i, ⨆ _ : i ≠ j, f i
  have hb : iSupIndep (pair B) :=
    (iSupIndep_pair (show true ≠ false by decide) (by decide)).mpr hd
  have ha : ∀ b, pair A b ≤ pair B b := by
    rintro (_ | _)
    · exact iSup₂_mono fun i _ ↦ h i
    · exact h j
  rw [iSup_split_single A j]
  simpa only [iSup_bool_eq, pair, Bool.false_eq_true, ite_false, ite_true, sup_comm] using
    hb.iSup_inf_eq_of_le ha true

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
