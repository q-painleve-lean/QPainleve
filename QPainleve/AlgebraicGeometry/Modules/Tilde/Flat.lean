/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tilde.Stalk
import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat

/-! # Flatness of associated sheaves on affine schemes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry

universe u

variable {R : CommRingCat.{u}}

/-- The sheaf associated to a flat module is flat, without any finiteness hypothesis. -/
theorem ModuleCat.preservesFiniteLimits_tensorLeft_tilde_of_flat
    (M : ModuleCat.{u} R) [Module.Flat R M] :
    PreservesFiniteLimits (tensorLeft ((tilde.functor R).obj M)) := by
  apply (SheafOfModules.preservesFiniteLimits_tensorLeft_iff_flat_stalk
    (R := (Spec R).sheaf) _).mpr
  intro x
  let : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  have h := Module.Flat.baseChange R ((Spec R).presheaf.stalk x) M
  exact (Module.Flat.equiv_iff
    (((tilde.extendScalarsIsoStalkFunctor x).app M).toLinearEquiv)).mp h
