/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-! # Colimits preserved by cohomology -/

public section

open CategoryTheory Limits

universe w

namespace DerivedCategory

variable {C J : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C] [Category* J]
  {D : J ⥤ CochainComplex C ℤ} {c : Cocone D}

/-- If cohomology in degree `i` preserves the colimit of a diagram of complexes,
the same cocone is colimiting after localization followed by derived cohomology. -/
noncomputable def homologyColimit (hc : IsColimit c) (i : ℤ)
    [PreservesColimit D (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i)] :
    IsColimit ((Q ⋙ homologyFunctor C i).mapCocone c) := by
  have : PreservesColimit D (Q ⋙ homologyFunctor C i) :=
    preservesColimit_of_natIso D (homologyFunctorFactors C i).symm
  exact isColimitOfPreserves _ hc

end DerivedCategory
