/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic

/-! # Torsion of quotients by inverse images -/

public section

open Submodule

namespace LinearMap

/-- Contraction preserves torsion of the quotient for the original submonoid. -/
theorem isTorsion'_quotient_comap {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {Q : Submodule S N} {T : Submonoid R} (f : M →ₗ[R] N)
    (ht : Module.IsTorsion' (N ⧸ Q) (Algebra.algebraMapSubmonoid S T)) :
    Module.IsTorsion' (M ⧸ (Q.restrictScalars R).comap f) T := by
  refine (isTorsion'_quotient_iff _ _).mpr fun x ↦ ?_
  obtain ⟨_, ⟨z, hz, rfl⟩, hn⟩ := (isTorsion'_quotient_iff _ _).mp ht (f x)
  refine ⟨z, hz, ?_⟩
  change f (z • x) ∈ Q
  rwa [map_smul, ← IsScalarTower.algebraMap_smul S]

end LinearMap
