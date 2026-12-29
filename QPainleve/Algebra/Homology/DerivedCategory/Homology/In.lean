/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Heart
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.CategoryTheory.Triangulated.TStructure.Induced

/-! # The heart of a triangulated cohomology condition -/

public section

open CategoryTheory DerivedCategory.TStructure

universe w

namespace DerivedCategory

/-- Restricting the canonical t-structure to a triangulated cohomology
condition realizes the ordinary full subcategory as the heart. -/
noncomputable instance instHeartHomologyIn
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    [(homologyIn.{w} P).IsTriangulated] :
    ((homologyIn.{w} P).tStructure t).Heart P.FullSubcategory :=
  (homologyIn P).tStructureHeart t _ fun A ↦ homologyIn_singleFunctor_obj_iff A 0

end DerivedCategory
