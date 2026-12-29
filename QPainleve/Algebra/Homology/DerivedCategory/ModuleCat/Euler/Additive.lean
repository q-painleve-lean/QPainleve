/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
import QPainleve.Algebra.Category.ModuleCat.SerreClass
import QPainleve.Algebra.Category.ModuleCat.Finrank
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Perfect.Bounded

/-! # Additivity of the Euler characteristic of perfect complexes -/

public section

open CategoryTheory Pretriangulated TauCeti.DerivedDeRham

universe u w

namespace DerivedCategory

/-- Euler characteristic is additive on distinguished triangles of perfect complexes
over a division ring. Perfectness of the two outer terms suffices. -/
theorem homologyEulerChar_eq_add_of_distTriang {k : Type*} [DivisionRing k]
    [HasDerivedCategory.{w} (ModuleCat.{u} k)]
    {T : Triangle (DerivedCategory (ModuleCat.{u} k))} (hT : T ∈ distTriang _)
    (h₁ : IsPerfect k T.obj₁) (h₃ : IsPerfect k T.obj₃) :
    homologyEulerChar T.obj₂ = homologyEulerChar T.obj₁ + homologyEulerChar T.obj₃ := by
  have h₂ := ObjectProperty.ext_of_isTriangulatedClosed₂ (IsPerfect k) T hT h₁ h₃
  simp only [homologyEulerChar_eq_homologyEulerSum]
  refine homologyEulerSum_eq_add_of_distTriang (ModuleCat.isAdditiveOn_finrank k) hT
    ((homologyIn_iff _).mpr h₁.moduleFinite_homology)
    ((homologyIn_iff _).mpr h₂.moduleFinite_homology)
    ((homologyIn_iff _).mpr h₃.moduleFinite_homology) h₁.bounded h₃.bounded

end DerivedCategory
