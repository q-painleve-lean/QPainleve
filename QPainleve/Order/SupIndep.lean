/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Order.SupIndep

/-! # Images of a decomposition by intersections -/

public section

namespace GaloisConnection

variable {ι L K : Type*} [CompleteLattice L] [CompleteLattice K]
    {f : L → K} {g : K → L} (h : GaloisConnection f g)
    {A : ι → L} {B : ι → K} {x : L}

include h

/-- A left adjoint sends a decomposed element below a bound if and only
if each part maps below the intersection of the bound with the corresponding
target part. The families may be dependent. -/
theorem l_le_iff_of_iSup_inf_eq (hx : (⨆ i, x ⊓ A i) = x)
    (hf : ∀ i, f (x ⊓ A i) ≤ B i) {y : K} :
    f x ≤ y ↔ ∀ i, f (x ⊓ A i) ≤ y ⊓ B i := by
  refine ⟨fun hy i ↦ le_inf ((h.monotone_l inf_le_left).trans hy) (hf i), fun hy ↦ ?_⟩
  rw [← hx, h.l_iSup]
  exact iSup_le fun i ↦ (hy i).trans inf_le_left

/-- If the target family is independent, a left adjoint carrying each
part of a decomposition into its target summand preserves the corresponding
intersection. No independence is needed in the source. -/
theorem l_inf_of_iSupIndep [IsModularLattice K] (hi : iSupIndep B)
    (hx : (⨆ i, x ⊓ A i) = x) (hf : ∀ i, f (x ⊓ A i) ≤ B i) (j : ι) :
    f (x ⊓ A j) = f x ⊓ B j := by
  simpa only [← h.l_iSup, hx] using (hi.iSup_inf_eq_of_le hf j).symm

end GaloisConnection
