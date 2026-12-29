/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PicardGroup

/-! # Faithful scalar extensions of an invertible module -/

public section

namespace Module.Invertible

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Invertible R M]

/-- Every scalar action extending the action on a line comes from the
base ring. In particular a faithful action identifies the rings. -/
theorem bijective_algebraMap_of_faithfulSMul [FaithfulSMul A M] :
    Function.Bijective (algebraMap R A) := by
  constructor
  · have : FaithfulSMul R A := FaithfulSMul.tower_bot R A M
    exact FaithfulSMul.algebraMap_injective R A
  · intro a
    obtain ⟨r, hr⟩ := (toModuleEnd_bijective R M).surjective (DistribSMul.toLinearMap R M a)
    refine ⟨r, FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m ↦ ?_⟩
    rw [IsScalarTower.algebraMap_smul]
    exact LinearMap.congr_fun hr m

end Module.Invertible
