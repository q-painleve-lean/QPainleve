/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Order.SupIndep

/-! # Images of intersections with independent summands -/

public section

/-- A left adjoint preserving the indicated summands preserves the
intersection of a decomposed element with each summand, provided the
target family is independent. The source family may be dependent. -/
theorem GaloisConnection.l_inf_of_iSupIndep {ι L K : Type*}
    [CompleteLattice L] [CompleteLattice K] [IsModularLattice K]
    {f : L → K} {g : K → L} (h : GaloisConnection f g)
    {A : ι → L} {B : ι → K} {x : L} (hi : iSupIndep B)
    (hx : (⨆ i, x ⊓ A i) = x) (hf : ∀ i, f (A i) ≤ B i) (j : ι) :
    f (x ⊓ A j) = f x ⊓ B j := by
  have he := congrArg f hx
  rw [h.l_iSup] at he
  rw [← he]
  exact (hi.iSup_inf_eq_of_le (f := fun i ↦ f (x ⊓ A i))
    (fun i ↦ (h.monotone_l inf_le_right).trans (hf i)) j).symm
