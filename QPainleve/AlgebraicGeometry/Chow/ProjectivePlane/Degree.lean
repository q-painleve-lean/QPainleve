/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import QPainleve.AlgebraicGeometry.Chow.ProjectivePlane.Basic
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Flat
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.FiniteFlat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Finite maps of surfaces to the projective plane

A finite map from a normal projective surface to the projective plane is flat
by miracle flatness. Tau Ceti's degree criterion for finite flat maps then says that
the map is an isomorphism exactly when the pulled-back hyperplane class has square one.
Here the criterion is stated for polynomial coordinates on the plane.

The degree-one construction occurs in Ravi Vakil, *Complex Algebraic Surfaces*,
Class 17, §2.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.SymmetricAlgebra

universe u

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)
variable {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  {ι : Type u}

local notation "𝒬" => MvPolynomial.homogeneousSubmodule ι k
local notation "Q" => Proj 𝒬
local notation "H₀" => LineBundleClass.mk
  (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒬 1) inferInstance : InvertibleSheaf Q)

/-- A finite morphism from a normal projective surface to the projective plane is
an isomorphism exactly when the pullback of the hyperplane class has square one. -/
theorem isIso_iff_hyperplane_pullback_square_eq_one (f : X ⟶ Q)
    [f.IsOver S] [IsFinite f] (hX : 2 ≤ topologicalKrullDim X) (ε : ι ≃ Fin 3) :
    IsIso f ↔ classIntersectionNumber k X (pullback f H₀) (pullback f H₀) = 1 := by
  let c := (Pi.basisFun k (Fin 3)).reindex ε.symm
  let E := c.polynomialProjIso
  have : E.hom.IsOver S := ⟨c.polynomialProjIso_hom_over⟩
  have : Flat f := f.flat_of_isFinite_to_projectivePlane hX ε
  rw [← isIso_comp_right_iff f E.hom,
    isIso_iff_classIntersectionNumber_pullback_twistingSheaf_one_self_eq_one (by simp) (f ≫ E.hom),
    ← pullback_comp]
  exact iff_of_eq (congrArg (fun a ↦ classIntersectionNumber k X (pullback f a) (pullback f a) = 1)
    (c.pullback_mk_symmetricAlgebraTwistingBundle 1 _ rfl))

end AlgebraicGeometry.Scheme.Hom
