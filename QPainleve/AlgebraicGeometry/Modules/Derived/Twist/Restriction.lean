/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Basic
public import QPainleve.AlgebraicGeometry.Modules.Restriction.Tensor

/-! # Restriction of a derived twist -/

public noncomputable section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {L : InvertibleSheaf X} {M : InvertibleSheaf Y} (e : L.obj.restrict j ≅ M.obj)

/-- Restricting the twist by a line bundle is twisting by its restriction,
presented by any isomorphic line bundle on the open. -/
def derivedTensorRightRestrictIso :
    derivedTensorRight L ⋙ j.derivedRestrict ≅ j.derivedRestrict ⋙ derivedTensorRight M :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (tensorRightRestrictIsoOfIso j e) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

@[reassoc, simp]
lemma derivedTensorRightRestrictIso_hom_app (K : DerivedCategory X.Modules) :
    (derivedTensorRightRestrictIso j (L := L) (M := M) e).hom.app K =
      (Functor.mapDerivedCategoryCompIso (tensorRight L.obj) (restrictFunctor j)).hom.app K ≫
        (NatTrans.mapDerivedCategory (tensorRightRestrictIsoOfIso j e).hom).app K ≫
        (Functor.mapDerivedCategoryCompIso (restrictFunctor j) (tensorRight M.obj)).inv.app K := by
  simp [derivedTensorRightRestrictIso]

@[reassoc, simp]
lemma derivedTensorRightRestrictIso_inv_app (K : DerivedCategory X.Modules) :
    (derivedTensorRightRestrictIso j (L := L) (M := M) e).inv.app K =
      (Functor.mapDerivedCategoryCompIso (restrictFunctor j) (tensorRight M.obj)).hom.app K ≫
        (NatTrans.mapDerivedCategory (tensorRightRestrictIsoOfIso j e).inv).app K ≫
        (Functor.mapDerivedCategoryCompIso (tensorRight L.obj) (restrictFunctor j)).inv.app K := by
  simp [derivedTensorRightRestrictIso]

end AlgebraicGeometry.Scheme.Modules
