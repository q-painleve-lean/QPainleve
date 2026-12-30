/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.FinitePresentation
import QPainleve.CategoryTheory.Triangulated.Homology.SerreClass
import TauCeti.Algebra.Category.FGModuleCat.Exact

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
  refine (ModuleCat.isFG_iff _).mp ((ModuleCat.isFG R).prop_X₂_of_shortExact
    (T.cofiberHomologySequence_shortExact F hT i) ?_ ?_)
  · exact (ModuleCat.isFG R).prop_of_epi (cokernel.π ((F.shift i).map T.mor₁))
      ((ModuleCat.isFG_iff _).mpr h₂)
  · let f := (F.shift (i + 1)).map T.mor₁
    refine ((ModuleCat.isFG R).prop_iff_of_iso (ModuleCat.kernelIsoKer f)).mpr
      ((ModuleCat.isFG_iff _).mpr ?_)
    exact Module.Finite.iff_fg.mpr
      (Module.FinitePresentation.fg_ker f.hom ((ModuleCat.epi_iff_surjective f).mp he))

end CategoryTheory.Pretriangulated.Triangle
