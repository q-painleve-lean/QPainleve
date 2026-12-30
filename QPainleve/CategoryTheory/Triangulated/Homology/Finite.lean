/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Finite generation in the long exact cohomology sequence of a triangle -/

public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.Pretriangulated.Triangle

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  {R : Type u} [Ring R] (T : Triangle D) (F : D ⥤ ModuleCat.{v} R) [F.IsHomological]
  [F.ShiftSequence ℤ] (hT : T ∈ distTriang D)

include hT

/-- Finiteness of cohomology of the third term of a triangle in degree `i`.
Surjectivity of the first map in degree `i + 1` and finite presentation of
its target ensure finite generation of its kernel over any ring. -/
theorem finite_homology_obj₃_of_epi (i : ℤ) (he : Epi ((F.shift (i + 1)).map T.mor₁))
    (h₁ : Module.Finite R ((F.shift (i + 1)).obj T.obj₁))
    (h₂ : Module.Finite R ((F.shift i).obj T.obj₂))
    (hp : Module.FinitePresentation R ((F.shift (i + 1)).obj T.obj₂)) :
    Module.Finite R ((F.shift i).obj T.obj₃) := by
  let δ := (F.homologySequenceδ T i (i + 1) rfl).hom
  have hf : Module.Finite R δ.range := by
    have e := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (F.homologySequence_exact₁ T hT i (i + 1) rfl)
    rw [Module.Finite.iff_fg, show δ.range = _ from e]
    exact Module.FinitePresentation.fg_ker _
      ((ModuleCat.epi_iff_surjective ((F.shift (i + 1)).map T.mor₁)).mp he)
  refine Module.Finite.of_exact (f := ((F.shift i).map T.mor₂).hom) ?_ δ.surjective_rangeRestrict
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    (F.homologySequence_exact₃ T hT i (i + 1) rfl)).symm

end CategoryTheory.Pretriangulated.Triangle
