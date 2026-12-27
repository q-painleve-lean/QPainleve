/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.LocalRing.SplitExact

/-!
# Detecting perfect pairings on the closed fiber
-/

public section

open IsLocalRing Module Function

namespace LinearMap

variable {R M N : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N] [Projective R N]

/-- A map from a finite module to a finite projective module over a local
ring is bijective if it is bijective on the closed fiber. -/
theorem bijective_of_bijective_lTensor_residueField (f : M →ₗ[R] N)
    (h : Bijective (f.lTensor (ResidueField R))) : Bijective f := by
  constructor
  · have he : Exact (0 : R →ₗ[R] M) f :=
      exact_of_exact_lTensor_residueField (by simp) (by
        rw [lTensor_zero, exact_iff, range_zero, ker_eq_bot]
        exact h.1)
    rwa [exact_iff, range_zero, ker_eq_bot] at he
  · have he : Exact f (0 : N →ₗ[R] R) :=
      exact_of_exact_lTensor_residueField (by simp) (by
        rw [lTensor_zero, exact_iff, ker_zero, eq_comm, range_eq_top]
        exact h.2)
    rwa [exact_iff, ker_zero, eq_comm, range_eq_top] at he

/-- Perfection over a local ring can be checked on the closed fiber. -/
theorem isPerfPair_iff_residueField (p : M →ₗ[R] N →ₗ[R] R) :
    p.IsPerfPair ↔ (p.baseChangePairing (ResidueField R)).IsPerfPair := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ .of_bijective p ?_⟩
  apply bijective_of_bijective_lTensor_residueField
  rw [← baseChange_eq_lTensor, ← bijective_baseChangePairing_iff]
  exact h.bijective_left

end LinearMap
