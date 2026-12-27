/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import QPainleve.RingTheory.LocalProperties.Fiber.Basic

/-!
# Detecting perfect pairings on the closed fiber
-/

public section

open IsLocalRing Module Function

namespace LinearMap

variable {R M N : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N] [Projective R N]

/-- Perfection/ over a local ring can be checked on the closed fiber. -/
theorem isPerfPair_iff_residueField (p : M →ₗ[R] N →ₗ[R] R) :
    p.IsPerfPair ↔ (p.baseChangePairing (ResidueField R)).IsPerfPair := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ .of_bijective p ?_⟩
  apply bijective_of_bijective_lTensor_residueField
  rw [← baseChange_eq_lTensor, ← bijective_baseChangePairing_iff]
  exact h.bijective_left

end LinearMap
