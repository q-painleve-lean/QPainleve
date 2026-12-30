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

/-- The middle vertices of the inverse recover the extensions by zero,
naturally over the whole category of interior complexes. -/
def boundaryTrianglesOpenEquivalenceInverseMiddleIso :
    (boundaryTrianglesOpenEquivalence U hA ha).inverse ⋙
      (boundaryTriangles (U : Set X)ᶜ A).ι ⋙ Triangle.π₂ ≅
      (perfectWithClosedSupport U).ι ⋙ derivedExtendByZero U :=
  let e := Functor.isoWhiskerLeft (perfectExtendByZero U)
    ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).invFunIdAssoc
      (perfectAway (U : Set X)ᶜ).ι)
  (eqToIso (by
    simp [boundaryTrianglesOpenEquivalence, Functor.assoc])) ≪≫ e ≪≫
    eqToIso (perfectExtendByZero_comp_ι U)

@[simp] theorem boundaryTrianglesOpenEquivalenceInverseMiddleIso_hom_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (boundaryTrianglesOpenEquivalenceInverseMiddleIso U hA ha).hom.app K =
      eqToHom (by simp [boundaryTrianglesOpenEquivalence]) ≫
        ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso.hom.app
          ((perfectExtendByZero U).obj K)).hom ≫
        eqToHom (by simp) := by
  simp only [boundaryTrianglesOpenEquivalenceInverseMiddleIso, Iso.trans_hom,
    NatTrans.comp_app, eqToIso.hom, eqToHom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Equivalence.invFunIdAssoc_hom_app]
  rfl

@[simp] theorem boundaryTrianglesOpenEquivalenceInverseMiddleIso_inv_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (boundaryTrianglesOpenEquivalenceInverseMiddleIso U hA ha).inv.app K =
      eqToHom (by simp) ≫
        ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso.inv.app
          ((perfectExtendByZero U).obj K)).hom ≫
        eqToHom (by simp [boundaryTrianglesOpenEquivalence]) := by
  simp only [boundaryTrianglesOpenEquivalenceInverseMiddleIso, Iso.trans_inv,
    NatTrans.comp_app, eqToIso.inv, eqToHom_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Equivalence.invFunIdAssoc_inv_app, Category.assoc]
  rfl

end AlgebraicGeometry.Scheme.Modules
