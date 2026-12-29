/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.GaloisConnection.Basic

/-! # Bounds for images of joins under left adjoints -/

public section

namespace GaloisConnection

variable {ι : Sort*} {L K : Type*} [CompleteLattice L] [SemilatticeInf K]
    {f : L → K} {g : K → L} (h : GaloisConnection f g)
    {A : ι → L} {B : ι → K} {x : L}

include h

/-- A left adjoint sends a join below a bound exactly when every
summand maps below its intersection with the corresponding target. -/
theorem l_le_iff_of_iSup_eq (hx : (⨆ i, A i) = x)
    (hf : ∀ i, f (A i) ≤ B i) {y : K} :
    f x ≤ y ↔ ∀ i, f (A i) ≤ y ⊓ B i := by
  rw [← hx, h, iSup_le_iff]
  refine forall_congr' fun i ↦ (h (A i) y).symm.trans ?_
  exact ⟨fun h ↦ le_inf h (hf i), fun h ↦ h.trans inf_le_left⟩

end GaloisConnection
