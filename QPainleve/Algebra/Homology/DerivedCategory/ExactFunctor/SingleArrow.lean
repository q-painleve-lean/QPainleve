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

namespace CategoryTheory.NatTrans

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w'} D]
    {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The arrow on degree-`n` homology induced by a derived comparison at an object placed
in degree `n` is isomorphic to the original component. -/
noncomputable def homologyMapDerivedCategorySingleIso (τ : F ⟶ G) (X : C) (n : ℤ) :
    Arrow.mk ((homologyFunctor D n).map
      (τ.mapDerivedCategory.app ((singleFunctor C n).obj X))) ≅ Arrow.mk (τ.app X) := by
  let Y := (singleFunctor C n).obj X
  let e := (singleFunctorCompHomologyFunctorIso C n).app X
  refine Arrow.isoMk (((F.mapDerivedCategoryCompHomologyFunctorIso n).app Y) ≪≫ F.mapIso e)
    (((G.mapDerivedCategoryCompHomologyFunctorIso n).app Y) ≪≫ G.mapIso e) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (τ.naturality e.hom)).trans
    ((τ.homologyFunctor_map_mapDerivedCategory_app_assoc Y n (G.map e.hom)).symm))

variable (τ : F ⟶ G) (X : C) (n : ℤ)

@[simp] theorem homologyMapDerivedCategorySingleIso_hom_left :
    (τ.homologyMapDerivedCategorySingleIso X n).hom.left =
      (F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app ((singleFunctor C n).obj X) ≫
        F.map ((singleFunctorCompHomologyFunctorIso C n).hom.app X) := (rfl)

@[simp] theorem homologyMapDerivedCategorySingleIso_hom_right :
    (τ.homologyMapDerivedCategorySingleIso X n).hom.right =
      (G.mapDerivedCategoryCompHomologyFunctorIso n).hom.app ((singleFunctor C n).obj X) ≫
        G.map ((singleFunctorCompHomologyFunctorIso C n).hom.app X) := (rfl)

@[simp] theorem homologyMapDerivedCategorySingleIso_inv_left :
    (τ.homologyMapDerivedCategorySingleIso X n).inv.left =
      F.map ((singleFunctorCompHomologyFunctorIso C n).inv.app X) ≫
        (F.mapDerivedCategoryCompHomologyFunctorIso n).inv.app ((singleFunctor C n).obj X) := (rfl)

@[simp] theorem homologyMapDerivedCategorySingleIso_inv_right :
    (τ.homologyMapDerivedCategorySingleIso X n).inv.right =
      G.map ((singleFunctorCompHomologyFunctorIso C n).inv.app X) ≫
        (G.mapDerivedCategoryCompHomologyFunctorIso n).inv.app ((singleFunctor C n).obj X) := (rfl)

end CategoryTheory.NatTrans
