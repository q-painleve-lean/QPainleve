/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Finrank
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
import QPainleve.Algebra.Category.ModuleCat.SerreClass
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Perfect.Bounded

/-! # Additivity of the Euler characteristic of perfect complexes -/

public section

open CategoryTheory Pretriangulated TauCeti.DerivedDeRham

universe u w

namespace DerivedCategory

variable {R : Type*} [Ring R] [IsNoetherianRing R] [HasRankNullity.{u} R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {T : Triangle (DerivedCategory (ModuleCat.{u} R))}

/-- Euler characteristic is additive on triangles of bounded complexes with finitely
generated cohomology. Only the two outer terms need to be checked. -/
theorem homologyEulerChar_eq_add_of_distTriang_of_homologyIn_isFG (hT : T ∈ distTriang _)
    (h₁ : homologyIn (ModuleCat.isFG R) T.obj₁) (h₃ : homologyIn (ModuleCat.isFG R) T.obj₃)
    (b₁ : TStructure.t.bounded T.obj₁) (b₃ : TStructure.t.bounded T.obj₃) :
    homologyEulerChar T.obj₂ = homologyEulerChar T.obj₁ + homologyEulerChar T.obj₃ := by
  simp only [homologyEulerChar_eq_homologyEulerSum]
  exact homologyEulerSum_eq_add_of_distTriang (ModuleCat.isAdditiveOn_finrank R) hT h₁
    ((homologyIn (ModuleCat.isFG R)).ext_of_isTriangulatedClosed₂ T hT h₁ h₃) h₃ b₁ b₃

/-- Euler characteristic is additive on distinguished triangles of perfect complexes
over a Noetherian ring with rank-nullity. Perfectness of the two outer terms suffices. -/
theorem homologyEulerChar_eq_add_of_distTriang (hT : T ∈ distTriang _)
    (h₁ : IsPerfect R T.obj₁) (h₃ : IsPerfect R T.obj₃) :
    homologyEulerChar T.obj₂ = homologyEulerChar T.obj₁ + homologyEulerChar T.obj₃ :=
  homologyEulerChar_eq_add_of_distTriang_of_homologyIn_isFG hT
    ((homologyIn_iff _).mpr h₁.moduleFinite_homology)
    ((homologyIn_iff _).mpr h₃.moduleFinite_homology) h₁.bounded h₃.bounded

end DerivedCategory
