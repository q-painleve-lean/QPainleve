/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Index
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Perfect.Arrow
import TauCeti.CategoryTheory.Triangulated.Triangle.Iso

/-! # The derived fibre of a linear map in one degree -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open TauCeti.DerivedDeRham LinearMap

universe u w w'

namespace DerivedCategory

variable {R : Type*} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

variable {X Y : ModuleCat.{u} R} (f : X ⟶ Y) (d : ℤ)

variable {U : DerivedCategory (ModuleCat.{u} R)} {g : U ⟶ (singleFunctor _ d).obj X}
    {δ : (singleFunctor _ d).obj Y ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk g ((singleFunctor _ d).map f) δ ∈ distTriang _)

include hT in
theorem homologyEulerChar_fiber_singleFunctor_map :
    homologyEulerChar U = (d.negOnePow : ℤ) * f.hom.index := by
  refine (homologyEulerChar_obj₁_eq_negOnePow_mul_index hT d
    (fun _ hi ↦ isZero_homologyFunctor_obj_singleFunctor_obj X hi)
    (fun _ hi ↦ isZero_homologyFunctor_obj_singleFunctor_obj Y hi)).trans ?_
  exact congrArg _ (ModuleCat.index_eq_of_arrow_iso
    (Arrow.isoOfNatIso (singleFunctorCompHomologyFunctorIso _ d) (Arrow.mk f)))

/-- The perfectness test for an arrow concentrated in one degree. -/
theorem trW_isPerfect_singleFunctor_map_iff [IsSemisimpleRing R] :
    ObjectProperty.trW (IsPerfect R) ((singleFunctor _ d).map f) ↔
      (ModuleCat.isFG R).isoModSerre f := by
  rw [trW_isPerfect_iff_of_isIso_off _ d (fun _ hi ↦
      (isZero_homologyFunctor_obj_singleFunctor_obj X hi).isIso
        (isZero_homologyFunctor_obj_singleFunctor_obj Y hi) _)]
  exact (ModuleCat.isFG R).isoModSerre.arrow_mk_iso_iff
    (Arrow.isoOfNatIso (singleFunctorCompHomologyFunctorIso _ d) (Arrow.mk f))

include hT in
theorem isPerfect_fiber_singleFunctor_map_iff [IsSemisimpleRing R] :
    IsPerfect R U ↔ Module.Finite R (ker f.hom) ∧ Module.Finite R (Y ⧸ range f.hom) := by
  refine (ObjectProperty.trW_iff_of_distinguished' (IsPerfect R) _ hT).symm.trans ?_
  exact (trW_isPerfect_singleFunctor_map_iff f d).trans (ModuleCat.isoModSerre_isFG_iff f)

end DerivedCategory

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {R : Type*} [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (X : C) (d : ℤ)

local notation "A" => Functor.obj (singleFunctor C d) X

/-- Apply the index formula to the derived comparison itself, without
choosing representatives for the fibre or identifications at its ends. -/
theorem homologyEulerChar_fiber_mapDerivedCategory_app
    {U : DerivedCategory (ModuleCat.{u} R)} {f : U ⟶ F.mapDerivedCategory.obj (A)}
    {δ : G.mapDerivedCategory.obj (A) ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f (τ.mapDerivedCategory.app (A)) δ ∈ distTriang _) :
    homologyEulerChar U = (d.negOnePow : ℤ) * (τ.app X).hom.index := by
  apply homologyEulerChar_fiber_singleFunctor_map (τ.app X) d
    (g := f ≫ (F.mapDerivedCategorySingleFunctor d).hom.app X)
    (δ := (G.mapDerivedCategorySingleFunctor d).inv.app X ≫ δ)
  simpa [mapDerivedCategory_app_singleFunctor_obj] using
    distinguished_mk_of_iso hT (Iso.refl _) ((F.mapDerivedCategorySingleFunctor d).app X)
      ((G.mapDerivedCategorySingleFunctor d).app X)

/-- At a single object the comparison cone is perfect precisely when
the ordinary comparison has finitely generated kernel and cokernel. -/
theorem trW_isPerfect_mapDerivedCategory_app_singleFunctor_iff [IsSemisimpleRing R] :
    ObjectProperty.trW (IsPerfect R) (τ.mapDerivedCategory.app (A)) ↔
      (ModuleCat.isFG R).isoModSerre (τ.app X) := by
  refine ((ObjectProperty.trW (IsPerfect R)).arrow_mk_iso_iff (Arrow.isoMk
    ((F.mapDerivedCategorySingleFunctor d).app X) ((G.mapDerivedCategorySingleFunctor d).app X)
    ?_)).trans (trW_isPerfect_singleFunctor_map_iff (τ.app X) d)
  simp [mapDerivedCategory_app_singleFunctor_obj]

end CategoryTheory.NatTrans
