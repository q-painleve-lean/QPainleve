/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Index
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PerfectArrow

/-! # The derived fibre of a linear map in one degree -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open TauCeti.DerivedDeRham LinearMap

universe u w w'

namespace DerivedCategory

variable {R : Type*} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

local notation "H" => homologyFunctor (ModuleCat R)

/-- If only one cohomology arrow may fail to be an isomorphism, its
kernel and cokernel decide perfectness of the fibre. -/
theorem trW_isPerfect_iff_of_isIso_off [IsSemisimpleRing R]
    {V W : DerivedCategory (ModuleCat.{u} R)} (f : V ⟶ W) (d : ℤ)
    (he : ∀ i, i ≠ d → IsIso ((H i).map f)) :
    ObjectProperty.trW (IsPerfect R) f ↔ (ModuleCat.isFG R).isoModSerre ((H d).map f) := by
  rw [trW_isPerfect_iff]
  refine ⟨fun h ↦ h.1 d, fun h ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · by_cases hi : i = d
    · exact hi.symm ▸ h
    · have := he i hi
      exact MorphismProperty.of_isIso _ _
  · filter_upwards [(Set.finite_singleton d).eventually_cofinite_notMem] with i hi
    exact he i hi

variable {X Y : ModuleCat.{u} R} (f : X ⟶ Y) (d : ℤ)

variable {U : DerivedCategory (ModuleCat.{u} R)} {g : U ⟶ (singleFunctor _ d).obj X}
    {δ : (singleFunctor _ d).obj Y ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk g ((singleFunctor _ d).map f) δ ∈ distTriang _)

include hT

theorem homologyEulerChar_fiber_singleFunctor_map [Nontrivial R] :
    homologyEulerChar U = (d.negOnePow : ℤ) * f.hom.index := by
  refine (homologyEulerChar_obj₁_eq_index hT d
    (fun _ hi ↦ isZero_homologyFunctor_obj_singleFunctor_obj X hi)
    (fun _ hi ↦ isZero_homologyFunctor_obj_singleFunctor_obj Y hi)).trans ?_
  exact congrArg _ (ModuleCat.index_eq_of_arrow_iso
    (Arrow.isoOfNatIso (singleFunctorCompHomologyFunctorIso _ d) (Arrow.mk f)))

theorem isPerfect_fiber_singleFunctor_map_iff [IsSemisimpleRing R] :
    IsPerfect R U ↔ Module.Finite R (ker f.hom) ∧ Module.Finite R (Y ⧸ range f.hom) := by
  refine (ObjectProperty.trW_iff_of_distinguished' (IsPerfect R) _ hT).symm.trans ?_
  rw [Triangle.mk_mor₂, trW_isPerfect_iff_of_isIso_off _ d (fun _ hi ↦
      (isZero_homologyFunctor_obj_singleFunctor_obj X hi).isIso
        (isZero_homologyFunctor_obj_singleFunctor_obj Y hi) _)]
  exact ((ModuleCat.isFG R).isoModSerre.arrow_mk_iso_iff
    (Arrow.isoOfNatIso (singleFunctorCompHomologyFunctorIso _ d) (Arrow.mk f))).trans
    (ModuleCat.isoModSerre_isFG_iff f)

end DerivedCategory

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {R : Type*} [Ring R] [IsSemisimpleRing R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (X : C) (d : ℤ)

local notation "A" => Functor.obj (singleFunctor C d) X

/-- At a single object the comparison cone is perfect precisely when
the ordinary comparison has finitely generated kernel and cokernel. -/
theorem trW_isPerfect_mapDerivedCategory_app_singleFunctor_iff :
    ObjectProperty.trW (IsPerfect R) (τ.mapDerivedCategory.app (A)) ↔
      (ModuleCat.isFG R).isoModSerre (τ.app X) := by
  refine (trW_isPerfect_iff_of_isIso_off _ d ?_).trans
    ((ModuleCat.isFG R).isoModSerre.arrow_mk_iso_iff (τ.homologyMapDerivedCategorySingleIso X d))
  intro i hi
  have h := isZero_homologyFunctor_obj_singleFunctor_obj X hi
  exact (F.isZero_homologyFunctor_obj_mapDerivedCategory_obj h).isIso
    (G.isZero_homologyFunctor_obj_mapDerivedCategory_obj h) _

end CategoryTheory.NatTrans
