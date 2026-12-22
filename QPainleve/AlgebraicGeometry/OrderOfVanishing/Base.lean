/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Constants in the function field of an affine scheme

The image of a base scalar in the function field of an affine scheme is represented by the
corresponding constant global section.
-/

public section

namespace AlgebraicGeometry.Scheme

open CategoryTheory

universe u

variable {k : Type u} [CommRing k]

/-- A base scalar in the function field of an affine scheme is the rational germ of the
corresponding constant global section. -/
theorem Spec.algebraMap_functionField_base (R : Type u) [CommRing R] [IsDomain R]
    [Algebra k R] (c : k) :
    algebraMap k (Spec (.of R)).functionField c =
      ((ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).germToFunctionField ⊤) (algebraMap k R c) :=
  (IsScalarTower.algebraMap_apply k R _ c).trans
    (TauCeti.germToFunctionField_ΓSpecIso_inv R _).symm

end AlgebraicGeometry.Scheme
