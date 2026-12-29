/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! # Restriction of flat pullback on the unbounded derived category -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w' w₁ w₂

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (p : Y ⟶ X) [Flat p] (U : X.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    [HasDerivedCategory.{w₁} U.toScheme.Modules] [HasDerivedCategory.{w₂} V.toScheme.Modules]

/-- Restricting a flat pullback to a smaller open of the source computes
the pullback of the restriction. -/
def derivedRestrictPullbackIso :
    (pullback p).mapDerivedCategory ⋙ V.ι.derivedRestrict ≅
      U.ι.derivedRestrict ⋙ (pullback (p.resLE U V e)).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (restrictPullbackIso p U V e) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

@[reassoc, simp]
theorem derivedRestrictPullbackIso_hom_app (K : DerivedCategory X.Modules) :
    (derivedRestrictPullbackIso p U V e).hom.app K =
      (Functor.mapDerivedCategoryCompIso (pullback p)
        (Scheme.Modules.restrictFunctor V.ι)).hom.app K ≫
      (NatTrans.mapDerivedCategory (restrictPullbackIso p U V e).hom).app K ≫
      (Functor.mapDerivedCategoryCompIso (Scheme.Modules.restrictFunctor U.ι)
        (pullback (p.resLE U V e))).inv.app K := by
  simp [derivedRestrictPullbackIso]

@[reassoc, simp]
theorem derivedRestrictPullbackIso_inv_app (K : DerivedCategory X.Modules) :
    (derivedRestrictPullbackIso p U V e).inv.app K =
      (Functor.mapDerivedCategoryCompIso (Scheme.Modules.restrictFunctor U.ι)
        (pullback (p.resLE U V e))).hom.app K ≫
      (NatTrans.mapDerivedCategory (restrictPullbackIso p U V e).inv).app K ≫
      (Functor.mapDerivedCategoryCompIso (pullback p)
        (Scheme.Modules.restrictFunctor V.ι)).inv.app K := by
  simp [derivedRestrictPullbackIso]

end AlgebraicGeometry.Scheme.Hom
