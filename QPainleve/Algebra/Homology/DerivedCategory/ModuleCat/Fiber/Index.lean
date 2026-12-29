/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler
public import QPainleve.Algebra.Category.ModuleCat.Index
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
  have : Epi (((H 0).shift (d - 1)).map T.mor₂) := epi_of_target_iso_zero _ h₃.isoZero
  have : Mono (((H 0).shift (d + 1)).map T.mor₂) := mono_of_source_iso_zero _ h₂.isoZero
  let e : (H d).obj T.obj₁ ≅ kernel f := T.homologyIsoKernel (H 0) hT d
  have hc : (H (d + 1)).obj T.obj₁ ≅ cokernel ((H (d + 1 - 1)).map T.mor₂) :=
    T.homologyIsoCokernel (H 0) hT (d + 1)
  rw [add_sub_cancel_right] at hc
  let ek := e ≪≫ ModuleCat.kernelIsoKer f
  let e' := hc ≪≫ ModuleCat.cokernelIsoRangeQuotient f
  rw [ek.toLinearEquiv.finrank_eq, e'.toLinearEquiv.finrank_eq, LinearMap.index_eq_finrank_sub]

end

variable {R : Type*} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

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
