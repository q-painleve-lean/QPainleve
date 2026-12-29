/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.Fiber
public import QPainleve.Algebra.Category.ModuleCat.Index
public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.SingleArrow
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-! # The Euler characteristic of the fibre of an exact comparison -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe u w w'

namespace DerivedCategory

section

variable {R : Type*} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {T : Triangle (DerivedCategory (ModuleCat.{u} R))} (hT : T ∈ distTriang _) (d : ℤ)

local notation "H" => homologyFunctor (ModuleCat R)

include hT in
/-- The difference of the two cohomology ranks of the fibre is the linear index.
This uses the totalized ranks on both sides, without finiteness assumptions. -/
theorem finrank_homology_obj₁_sub_eq_index
    (h₂ : IsZero ((H (d + 1)).obj T.obj₂)) (h₃ : IsZero ((H (d - 1)).obj T.obj₃)) :
    (Module.finrank R ((H d).obj T.obj₁) : ℤ) - Module.finrank R ((H (d + 1)).obj T.obj₁) =
      ((H d).map T.mor₂).hom.index := by
  let f := (H d).map T.mor₂
  let e := homologyObj₁IsoKernel hT d h₃ ≪≫ ModuleCat.kernelIsoKer f
  have hc := homologyObj₁IsoCokernel hT (d + 1) h₂
  rw [add_sub_cancel_right] at hc
  let e' := hc ≪≫ ModuleCat.cokernelIsoRangeQuotient f
  rw [e.toLinearEquiv.finrank_eq, e'.toLinearEquiv.finrank_eq, LinearMap.index_eq_finrank_sub]

end

variable {R : Type*} [Ring R] [Nontrivial R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

local notation "H" => homologyFunctor (ModuleCat R)

/-- For an arrow in one cohomological degree, its fibre computes the
linear index, with the sign of that degree. -/
theorem homologyEulerChar_obj₁_eq_index
    {T : Triangle (DerivedCategory (ModuleCat.{u} R))} (hT : T ∈ distTriang _) (d : ℤ)
    (h₂ : ∀ i, i ≠ d → IsZero ((H i).obj T.obj₂))
    (h₃ : ∀ i, i ≠ d → IsZero ((H i).obj T.obj₃)) :
    homologyEulerChar T.obj₁ = (d.negOnePow : ℤ) * ((H d).map T.mor₂).hom.index := by
  rw [homologyEulerChar_of_two_degrees _ d (fun i hi hi' ↦
    T.isZero_homology_obj₁ (H 0) hT i (h₃ (i - 1) (by omega)) (h₂ i hi)),
    finrank_homology_obj₁_sub_eq_index hT d (h₂ _ (by omega)) (h₃ _ (by omega))]

end DerivedCategory

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {R : Type*} [Ring R] [Nontrivial R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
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
  refine (homologyEulerChar_obj₁_eq_index hT d ?_ ?_).trans ?_
  · exact fun _ hi ↦ F.isZero_homologyFunctor_obj_mapDerivedCategory_obj
      (isZero_homologyFunctor_obj_singleFunctor_obj X hi)
  · exact fun _ hi ↦ G.isZero_homologyFunctor_obj_mapDerivedCategory_obj
      (isZero_homologyFunctor_obj_singleFunctor_obj X hi)
  · obtain ⟨e⟩ := τ.nonempty_homologyMapDerivedCategorySingleIso X d
    exact congrArg _ (ModuleCat.index_eq_of_arrow_iso e)

end CategoryTheory.NatTrans
