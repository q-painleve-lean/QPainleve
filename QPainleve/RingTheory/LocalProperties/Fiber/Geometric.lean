/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LocalProperties.Fiber.Submodule
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Equality of nested submodules on geometric fibres -/

public section

open TensorProduct Function

universe u

namespace Submodule

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Given an inclusion into a finite submodule which stays embedded in closed
fibres, equality can be tested over algebraically closed extensions of their residue fields.
The inclusion over the base is needed even when both submodules split. -/
theorem eq_of_le_of_baseChange_eq_geometric {U V : Submodule R M} [Module.Finite R V]
    (h : U ≤ V)
    (hi : ∀ (m : Ideal R) [m.IsMaximal], Injective (V.subtype.lTensor m.ResidueField))
    (he : ∀ (m : Ideal R) [m.IsMaximal] (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra R K] [Algebra m.ResidueField K] [IsScalarTower R m.ResidueField K],
      U.baseChange K = V.baseChange K) :
    U = V := by
  refine eq_of_le_of_baseChange_eq_residueField h hi fun m _ ↦ ?_
  let K := AlgebraicClosure m.ResidueField
  apply baseChange_injective (A := K)
  apply map_injective_of_injective
    (AlgebraTensorModule.cancelBaseChange R m.ResidueField K K M).injective
  rw [map_cancelBaseChange_baseChange_baseChange,
    map_cancelBaseChange_baseChange_baseChange, he m K]

end Submodule
