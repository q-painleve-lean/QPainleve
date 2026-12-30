/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck

/-! # Transporting perfect generation between derived categories -/

public section

open CategoryTheory CategoryTheory.ObjectProperty DerivedCategory
open AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

private theorem isTriangulated_inverseImage_derivedRestrict {X Y : Scheme.{u}}
    [dx : HasDerivedCategory.{v} X.Modules] [dy : HasDerivedCategory.{u} Y.Modules]
    (f : X ⟶ Y) [IsOpenImmersion f] (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsTriangulated] [P.IsStableUnderRetracts] :
    (P.inverseImage f.derivedRestrict).IsTriangulated := by infer_instance

/-- To prove that a thick class contains the perfect complexes, one may work
in the small-Hom derived category, retaining membership of single sheaves. -/
theorem isPerfect_le_of_changeModel {X : Scheme.{u}} [d : HasDerivedCategory.{v} X.Modules]
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (h : ∀ [HasDerivedCategory.{u} X.Modules] (W : ObjectProperty (DerivedCategory X.Modules))
      [W.IsTriangulated] [W.IsStableUnderRetracts],
      (∀ M : X.Modules, P ((@singleFunctor X.Modules _ _ d 0).obj M) →
        W ((singleFunctor _ 0).obj M)) → isPerfect X ≤ W) :
    isPerfect X ≤ P := by
  let d' := IsGrothendieckAbelian.hasDerivedCategory X.Modules
  let E := @derivedRestrictEquivalence X X d' d (Iso.refl X)
  have hw := @h d' (P.inverseImage E.inverse)
    (isTriangulated_inverseImage_derivedRestrict (dx := d) (dy := d') (𝟙 X) P) _ (by
    intro M hM
    let e := (@Functor.mapDerivedCategorySingleFunctor X.Modules _ _ d' X.Modules _ _ d
      (restrictFunctor (𝟙 X)) _ _ _ 0).app M ≪≫
      (@singleFunctor X.Modules _ _ d 0).mapIso (restrictFunctorId.app M)
    exact P.prop_of_iso e.symm hM)
  intro K hK
  exact P.prop_of_iso (E.unitIso.app K).symm
    (hw _ (@isPerfect_derivedRestrict X X d d' (𝟙 X) _ K hK))

end AlgebraicGeometry.Scheme.Modules
