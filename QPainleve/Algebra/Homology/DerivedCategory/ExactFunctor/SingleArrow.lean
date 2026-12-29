/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # The cohomology arrow of a comparison on a single object -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe w w'

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The arrow on cohomology induced by a single map identifies with the map itself. -/
@[expose, simps! hom_left hom_right inv_left inv_right]
noncomputable def DerivedCategory.homologySingleArrowIso {X Y : C} (f : X ⟶ Y) (d : ℤ) :
    Arrow.mk ((homologyFunctor C d).map ((singleFunctor C d).map f)) ≅ Arrow.mk f :=
  let e := singleFunctorCompHomologyFunctorIso C d
  Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm

namespace CategoryTheory.NatTrans

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w'} D]
    {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The arrow on degree-`n` homology induced by a derived comparison at an object placed
in degree `n` is isomorphic to the original component. -/
@[expose, simps! hom_left hom_right inv_left inv_right]
noncomputable def homologyMapDerivedCategorySingleIso (τ : F ⟶ G) (X : C) (n : ℤ) :
    Arrow.mk ((homologyFunctor D n).map
      (τ.mapDerivedCategory.app ((singleFunctor C n).obj X))) ≅ Arrow.mk (τ.app X) := by
  let Y := (singleFunctor C n).obj X
  let e := (singleFunctorCompHomologyFunctorIso C n).app X
  refine Arrow.isoMk (((F.mapDerivedCategoryCompHomologyFunctorIso n).app Y) ≪≫ F.mapIso e)
    (((G.mapDerivedCategoryCompHomologyFunctorIso n).app Y) ≪≫ G.mapIso e) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (τ.naturality e.hom)).trans
    ((τ.homologyFunctor_map_mapDerivedCategory_app_assoc Y n (G.map e.hom)).symm))

end CategoryTheory.NatTrans
