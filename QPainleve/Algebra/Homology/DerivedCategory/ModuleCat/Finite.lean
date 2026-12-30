/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Finite generation of cohomology in triangles of modules -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v w

open DerivedCategory

namespace CategoryTheory.Pretriangulated.Triangle

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

local notation "H" => homologyFunctor (ModuleCat R)

/-- Finiteness of cohomology of the third term of a triangle in degree `i`.
Vanishing one degree higher makes the next first-arrow map surjective.
The finite presentation of its target then controls its kernel over any ring. -/
theorem finite_homology_obj₃_of_isZero (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (ht : T ∈ distTriang _) (i : ℤ) (hi : IsZero ((H (i + 1)).obj T.obj₃))
    (h₁ : Module.Finite R ((H (i + 1)).obj T.obj₁))
    (h₂ : Module.Finite R ((H i).obj T.obj₂))
    (hp : Module.FinitePresentation R ((H (i + 1)).obj T.obj₂)) :
    Module.Finite R ((H i).obj T.obj₃) := by
  have he := (HomologySequence.epi_homologyMap_mor₁_iff T ht (i + 1)).mpr
    (hi.eq_of_tgt _ _)
  let δ := (HomologySequence.δ T i (i + 1)).hom
  have hf : Module.Finite R δ.range := by
    have e := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (HomologySequence.exact₁ T ht i (i + 1))
    rw [Module.Finite.iff_fg, show δ.range = _ from e]
    exact Module.FinitePresentation.fg_ker _
      ((ModuleCat.epi_iff_surjective ((H (i + 1)).map T.mor₁)).mp he)
  refine Module.Finite.of_exact (f := ((H i).map T.mor₂).hom) ?_ δ.surjective_rangeRestrict
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    (HomologySequence.exact₃ T ht i (i + 1))).symm

end CategoryTheory.Pretriangulated.Triangle
