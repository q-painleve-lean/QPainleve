/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Transfer

/-!
# Finite projectivity under transfer of duals
-/

public section

open Module

namespace LinearMap

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [Module.Finite R M] [Projective R M]

/-- The algebra dual is finite projective over the ground ring even when
the module is not projective over the algebra. -/
theorem finite_projective_dual_of_perfectTrace
    (h : ∃ t : A →ₗ[R] R, ((mul R A).compr₂ t).IsPerfPair) :
    Module.Finite R (Dual A M) ∧ Projective R (Dual A M) := by
  obtain ⟨φ, hφ⟩ := h
  let e := (dualTransferEquiv (M := M) φ).symm
  exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩

end LinearMap
