/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import QPainleve.Algebra.Homology.DerivedCategory.Single.Fiber
public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Single.Fiber

/-! # Linear kernels as homology of single-degree fibres -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe u w w'

namespace DerivedCategory

variable {R : Type*} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {A B : ModuleCat.{u} R} (u : A ⟶ B) (d : ℤ)
    {U : DerivedCategory (ModuleCat.{u} R)} {f : U ⟶ (singleFunctor _ d).obj A}
    {δ : (singleFunctor _ d).obj B ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f ((singleFunctor _ d).map u) δ ∈ distTriang _)

/-- Cohomology in degree `d` identifies canonically with the linear kernel. -/
def homologyFiberSingleFunctorMapIsoKer :
    (homologyFunctor _ d).obj U ≅ ModuleCat.of R (LinearMap.ker u.hom) :=
  homologyFiberSingleFunctorMapIsoKernel u d hT ≪≫ ModuleCat.kernelIsoKer u

/-- Composing the comparison with the linear inclusion gives the map from the fibre. -/
@[reassoc (attr := simp)]
theorem homologyFiberSingleFunctorMapIsoKer_hom_subtype :
    (homologyFiberSingleFunctorMapIsoKer u d hT).hom ≫ ModuleCat.ofHom u.hom.ker.subtype =
      (homologyFunctor _ d).map f ≫ (singleFunctorCompHomologyFunctorIso _ d).hom.app A := by
  simp [homologyFiberSingleFunctorMapIsoKer]

end DerivedCategory

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {R : Type*} [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (X : C) (d : ℤ)

variable {U : DerivedCategory (ModuleCat.{u} R)}
    {f : U ⟶ F.mapDerivedCategory.obj ((singleFunctor C d).obj X)}
    {δ : G.mapDerivedCategory.obj ((singleFunctor C d).obj X) ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f (τ.mapDerivedCategory.app ((singleFunctor C d).obj X)) δ ∈ distTriang _)

/-- The homology of the comparison fibre at the input degree is the
kernel of the comparison evaluated at the input object. -/
def homologyFiberMapDerivedCategoryAppIsoKer :
    (homologyFunctor _ d).obj U ≅ ModuleCat.of R (LinearMap.ker (τ.app X).hom) :=
  homologyFiberSingleFunctorMapIsoKer (τ.app X) d
    (τ.distinguished_singleFunctor_map_app_of_mapDerivedCategory_app X d hT)

@[reassoc (attr := simp)]
theorem homologyFiberMapDerivedCategoryAppIsoKer_hom_subtype :
    (τ.homologyFiberMapDerivedCategoryAppIsoKer X d hT).hom ≫
      ModuleCat.ofHom (τ.app X).hom.ker.subtype =
      (homologyFunctor _ d).map f ≫
      (homologyFunctor _ d).map ((F.mapDerivedCategorySingleFunctor d).hom.app X) ≫
      (singleFunctorCompHomologyFunctorIso _ d).hom.app (F.obj X) := by
  simp [homologyFiberMapDerivedCategoryAppIsoKer]

end CategoryTheory.NatTrans
