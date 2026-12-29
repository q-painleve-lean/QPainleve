/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Flat base change for the cohomology of derived modules -/

public section

open CategoryTheory Limits DerivedCategory

universe u w w'

open TauCeti

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

variable (f : R →+* S) [PreservesFiniteLimits (ModuleCat.extendScalars.{u} f)]

/-- For flat base change the derived and degreewise functors agree by uniqueness
of the left adjoint to restriction of scalars. -/
noncomputable def derivedExtendScalarsIsoMapDerivedCategory :
    derivedExtendScalars f ≅ (ModuleCat.extendScalars f).mapDerivedCategory :=
  (derivedExtendScalarsAdj f).leftAdjointUniq
    (ModuleCat.extendRestrictScalarsAdj f).mapDerivedCategory

/-- The comparison identifies the two units of scalar extension. -/
@[reassoc (attr := simp)] theorem unit_derivedExtendScalarsIsoMapDerivedCategory_hom_app
    (K : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsAdj f).unit.app K ≫
      (ModuleCat.restrictScalars f).mapDerivedCategory.map
        (f.derivedExtendScalarsIsoMapDerivedCategory.hom.app K) =
      (ModuleCat.extendRestrictScalarsAdj f).mapDerivedCategory.unit.app K :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ K

/-- Flat base change commutes with cohomology, naturally in the derived object. -/
noncomputable def derivedExtendScalarsCompHomologyFunctorIso (i : ℤ) :
    derivedExtendScalars f ⋙ homologyFunctor (ModuleCat S) i ≅
      homologyFunctor (ModuleCat R) i ⋙ ModuleCat.extendScalars f :=
  Functor.isoWhiskerRight (derivedExtendScalarsIsoMapDerivedCategory f) _ ≪≫
    (ModuleCat.extendScalars f).mapDerivedCategoryCompHomologyFunctorIso i

@[simp] theorem derivedExtendScalarsCompHomologyFunctorIso_hom_app (i : ℤ)
    (K : DerivedCategory (ModuleCat.{u} R)) :
    (f.derivedExtendScalarsCompHomologyFunctorIso i).hom.app K =
      (homologyFunctor (ModuleCat S) i).map
        (f.derivedExtendScalarsIsoMapDerivedCategory.hom.app K) ≫
        ((ModuleCat.extendScalars f).mapDerivedCategoryCompHomologyFunctorIso i).hom.app K := by
  rfl

@[simp] theorem derivedExtendScalarsCompHomologyFunctorIso_inv_app (i : ℤ)
    (K : DerivedCategory (ModuleCat.{u} R)) :
    (f.derivedExtendScalarsCompHomologyFunctorIso i).inv.app K =
      ((ModuleCat.extendScalars f).mapDerivedCategoryCompHomologyFunctorIso i).inv.app K ≫
        (homologyFunctor (ModuleCat S) i).map
          (f.derivedExtendScalarsIsoMapDerivedCategory.inv.app K) := by
  rfl

end RingHom
