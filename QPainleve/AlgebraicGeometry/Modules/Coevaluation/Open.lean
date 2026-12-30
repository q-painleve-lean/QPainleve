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
def boundaryTrianglesOpenEquivalence :
    (boundaryTriangles (U : Set X)ᶜ A).FullSubcategory ≌
      (perfectWithClosedSupport U).FullSubcategory :=
  (boundaryTrianglesEquivalence _ hA ha).trans (perfectExtendByZeroEquivalence U).symm

@[simp] theorem boundaryTrianglesOpenEquivalence_functor :
    (boundaryTrianglesOpenEquivalence U hA ha).functor =
      boundaryTrianglesMiddle (U : Set X)ᶜ hA ⋙ perfectRestrict U := by
  simp [boundaryTrianglesOpenEquivalence]

@[simp] theorem boundaryTrianglesOpenEquivalence_inverse :
    (boundaryTrianglesOpenEquivalence U hA ha).inverse =
      perfectExtendByZero U ⋙ (boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).inverse := by
  simp [boundaryTrianglesOpenEquivalence]

@[simp] theorem boundaryTrianglesOpenEquivalence_unitIso_hom_app
    (T : (boundaryTriangles (U : Set X)ᶜ A).FullSubcategory) :
    (boundaryTrianglesOpenEquivalence U hA ha).unitIso.hom.app T =
      (boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).unitIso.hom.app T ≫
      (boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).inverse.map
        ((perfectExtendByZeroEquivalence U).counitIso.inv.app
          ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).functor.obj T)) ≫
      eqToHom (by simp) := by
  simp [boundaryTrianglesOpenEquivalence]

@[simp] theorem boundaryTrianglesOpenEquivalence_unitIso_inv_app
    (T : (boundaryTriangles (U : Set X)ᶜ A).FullSubcategory) :
    (boundaryTrianglesOpenEquivalence U hA ha).unitIso.inv.app T =
      eqToHom (by simp) ≫
      (boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).inverse.map
        ((perfectExtendByZeroEquivalence U).counitIso.hom.app
          ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).functor.obj T)) ≫
      (boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).unitIso.inv.app T := by
  erw [eqToHom_refl, Category.id_comp]
  simp [boundaryTrianglesOpenEquivalence]

@[simp] theorem boundaryTrianglesOpenEquivalence_counitIso_hom_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (boundaryTrianglesOpenEquivalence U hA ha).counitIso.hom.app K =
      eqToHom (by simp) ≫
      (perfectExtendByZeroEquivalence U).inverse.map
        ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso.hom.app
          ((perfectExtendByZeroEquivalence U).functor.obj K)) ≫
      (perfectExtendByZeroEquivalence U).unitIso.inv.app K := by
  erw [eqToHom_refl, Category.id_comp]
  simp [boundaryTrianglesOpenEquivalence]

@[simp] theorem boundaryTrianglesOpenEquivalence_counitIso_inv_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (boundaryTrianglesOpenEquivalence U hA ha).counitIso.inv.app K =
      (perfectExtendByZeroEquivalence U).unitIso.hom.app K ≫
      (perfectExtendByZeroEquivalence U).inverse.map
        ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso.inv.app
          ((perfectExtendByZeroEquivalence U).functor.obj K)) ≫
      eqToHom (by simp) := by
  simp [boundaryTrianglesOpenEquivalence]

/-- The middle vertices of the inverse recover the extensions by zero,
naturally over the whole category of interior complexes. -/
def boundaryTrianglesOpenEquivalenceInverseMiddleIso :
    (boundaryTrianglesOpenEquivalence U hA ha).inverse ⋙
      (boundaryTriangles (U : Set X)ᶜ A).ι ⋙ Triangle.π₂ ≅
      (perfectWithClosedSupport U).ι ⋙ derivedExtendByZero U :=
  let e := Functor.isoWhiskerLeft (perfectExtendByZero U)
    (Functor.isoWhiskerRight (boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso
      (perfectAway (U : Set X)ᶜ).ι)
  (eqToIso (by
    rw [boundaryTrianglesOpenEquivalence_inverse, boundaryTrianglesEquivalence_functor,
      ← boundaryTrianglesMiddle_comp_ι]
    rfl)) ≪≫ e ≪≫ eqToIso (by
      rw [← perfectExtendByZero_comp_ι]
      rfl)

@[simp] theorem boundaryTrianglesOpenEquivalenceInverseMiddleIso_hom_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (boundaryTrianglesOpenEquivalenceInverseMiddleIso U hA ha).hom.app K =
      eqToHom (by simp) ≫
        ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso.hom.app
          ((perfectExtendByZero U).obj K)).hom ≫ eqToHom (by simp) := by
  simp only [boundaryTrianglesOpenEquivalenceInverseMiddleIso, Iso.trans_hom,
    NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  rfl

@[simp] theorem boundaryTrianglesOpenEquivalenceInverseMiddleIso_inv_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (boundaryTrianglesOpenEquivalenceInverseMiddleIso U hA ha).inv.app K =
      eqToHom (by simp) ≫
        ((boundaryTrianglesEquivalence (U : Set X)ᶜ hA ha).counitIso.inv.app
          ((perfectExtendByZero U).obj K)).hom ≫ eqToHom (by simp) := by
  simp only [boundaryTrianglesOpenEquivalenceInverseMiddleIso, Iso.trans_inv,
    NatTrans.comp_app, eqToIso.inv, eqToHom_app, Category.assoc]
  rfl

end AlgebraicGeometry.Scheme.Modules
