/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Single.Degree
public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Single.Fiber

/-! # Kernels of derived comparisons in a single degree -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open TauCeti
universe u w w'

namespace CategoryTheory.NatTrans

section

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

end

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {R : Type u} [CommRing R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (X : C) (d : ℤ)

variable {U : DerivedCategory (ModuleCat.{u} R)}
    {f : U ⟶ F.mapDerivedCategory.obj ((singleFunctor C d).obj X)}
    {δ : G.mapDerivedCategory.obj ((singleFunctor C d).obj X) ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f (τ.mapDerivedCategory.app ((singleFunctor C d).obj X)) δ ∈ distTriang _)

include hT in
/-- The comparison fibre is a single finite projective module of rank `r`
if and only if the comparison is surjective with such a kernel. -/
theorem singleDegreeProperty_fiber_mapDerivedCategory_app_iff (r : ℕ) :
    singleDegreeProperty R d r U ↔ Function.Surjective (τ.app X).hom ∧
      (CommAlgCat.finiteProjectiveOfRank R r).prop
        (LocallyDiscrete.mk (Opposite.op (Opposite.op (CommAlgCat.of R R))))
        (ModuleCat.of R (LinearMap.ker (τ.app X).hom)) :=
  singleDegreeProperty_fiber_singleFunctor_map_iff (τ.app X) d
    (τ.distinguished_singleFunctor_map_app_of_mapDerivedCategory_app X d hT) r

end CategoryTheory.NatTrans
