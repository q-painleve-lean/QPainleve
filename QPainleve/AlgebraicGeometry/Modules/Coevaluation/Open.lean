/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.OpenEquivalence
public import QPainleve.AlgebraicGeometry.Modules.Coevaluation.Boundary

/-! # Boundary presentation on the open complement -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

open CategoryTheory.ObjectProperty

variable {A : ObjectProperty (DerivedCategory X.Modules)} [A.IsStableUnderShift ℤ]
    (U : X.Opens) [HasDerivedCategory.{w'} U.toScheme.Modules]
    (hA : A ≤ isPerfect X)
    (ha : perfectAway (U : Set X)ᶜ ≤ A.ι.leftAdjointObjIsDefined)

/-- Identify a boundary triangle with its interior complex. The inverse first
extends by zero and then takes the orthogonal decomposition. -/
@[expose] def boundaryTrianglesOpenEquivalence :
    (boundaryTriangles (U : Set X)ᶜ A).FullSubcategory ≌
      (perfectWithClosedSupport U).FullSubcategory :=
  (boundaryTrianglesEquivalence _ hA ha).trans (perfectExtendByZeroEquivalence U).symm

@[simp] theorem boundaryTrianglesOpenEquivalence_functor :
    (boundaryTrianglesOpenEquivalence U hA ha).functor =
      boundaryTrianglesMiddle (U : Set X)ᶜ hA ⋙ perfectRestrict U := by rfl

@[simp] theorem boundaryTrianglesOpenEquivalence_inverse :
    (boundaryTrianglesOpenEquivalence U hA ha).inverse =
      perfectExtendByZero U ⋙ (boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).inverse := by rfl

/-- The middle vertices of the inverse recover the extensions by zero,
naturally over the whole category of interior complexes. -/
def boundaryTrianglesOpenEquivalenceInverseMiddleIso :
    (boundaryTrianglesOpenEquivalence U hA ha).inverse ⋙
      (boundaryTriangles (U : Set X)ᶜ A).ι ⋙ Triangle.π₂ ≅
      (perfectWithClosedSupport U).ι ⋙ derivedExtendByZero U :=
  Functor.isoWhiskerLeft (perfectExtendByZero U)
    (Functor.isoWhiskerRight (boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso
      (perfectAway (U : Set X)ᶜ).ι)

@[simp] theorem boundaryTrianglesOpenEquivalenceInverseMiddleIso_hom_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (boundaryTrianglesOpenEquivalenceInverseMiddleIso U hA ha).hom.app K =
      ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso.hom.app
        ((perfectExtendByZero U).obj K)).hom := by rfl

@[simp] theorem boundaryTrianglesOpenEquivalenceInverseMiddleIso_inv_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (boundaryTrianglesOpenEquivalenceInverseMiddleIso U hA ha).inv.app K =
      ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso.inv.app
        ((perfectExtendByZero U).obj K)).hom := by rfl

end AlgebraicGeometry.Scheme.Modules
