/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import QPainleve.RingTheory.LocalProperties.Fiber.Basic
public import QPainleve.LinearAlgebra.Dual.BaseChange

/-!
# Detecting perfect pairings on the closed fiber
-/

public section

open IsLocalRing Module Function TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R N]

/-- Perfection over a local ring can be checked on the closed fiber. -/
theorem isPerfPair_iff_residueField (p : M →ₗ[R] N →ₗ[R] R) :
    p.IsPerfPair ↔ (p.baseChangePairing (ResidueField R)).IsPerfPair := by
  have finite (h : Surjective (p.baseChangePairing (ResidueField R))) : Module.Finite R N := by
    have := Module.Finite.of_surjective _ h
    have := (Module.finite_dual_iff (ResidueField R)).mp this
    exact .of_finite_residueField_tensorProduct
  constructor
  · intro h
    have : Module.Finite R N := finite (by
      intro f
      obtain ⟨g, rfl⟩ := Dual.baseChange_surjective_of_surjective (M := N) (R := R)
        (S := ResidueField R) residue_surjective f
      obtain ⟨x, rfl⟩ := h.bijective_left.surjective g
      exact ⟨1 ⊗ₜ[R] x, by ext y; simp [Algebra.smul_def]⟩)
    infer_instance
  intro h
  have := finite h.bijective_left.surjective
  refine .of_bijective p ?_
  apply bijective_of_bijective_lTensor_residueField
  rw [← baseChange_eq_lTensor, ← bijective_baseChangePairing_iff]
  exact h.bijective_left

end LinearMap
