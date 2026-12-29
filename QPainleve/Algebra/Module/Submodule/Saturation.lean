/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Saturation

/-! # Testing saturation on generators -/

public section

namespace Submodule

variable {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]

/-- Saturation can be checked on any generating set of denominators. -/
theorem isClosed_saturation_closure_iff {L : Submodule R W} {s : Set R} :
    (saturation (Submonoid.closure s)).IsClosed L ↔
      ∀ r ∈ s, ∀ y, r • y ∈ L → y ∈ L := by
  refine ⟨fun h r hr ↦ isClosed_saturation_iff.mp h _ (Submonoid.subset_closure hr), fun h ↦ ?_⟩
  rw [ClosureOperator.isClosed_iff]
  exact le_antisymm (fun _ hx ↦ saturation_induction (motive := (· ∈ L)) (fun _ ↦ id) h hx)
    ((saturation _).le_closure L)

/-- Saturation for a single parameter is closure under cancelling that parameter. -/
theorem isClosed_saturation_powers_iff {L : Submodule R W} {r : R} :
    (saturation (.powers r)).IsClosed L ↔ ∀ y, r • y ∈ L → y ∈ L := by
  simp only [Submonoid.powers_eq_closure, isClosed_saturation_closure_iff,
    Set.mem_singleton_iff, forall_eq]

end Submodule
