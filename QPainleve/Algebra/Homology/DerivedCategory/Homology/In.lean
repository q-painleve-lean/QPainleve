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

/-- A zero object satisfying the cohomology condition gives a zero object
of the underlying abelian category satisfying the original property. -/
theorem CategoryTheory.ObjectProperty.containsZero_of_homologyIn
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty C) [(DerivedCategory.homologyIn.{w} P).ContainsZero] :
    P.ContainsZero := by
  obtain ⟨Z, hZ, hPZ⟩ := (DerivedCategory.homologyIn.{w} P).exists_prop_of_containsZero
  exact ⟨_, (DerivedCategory.homologyFunctor C 0).map_isZero hZ,
    (DerivedCategory.homologyIn_iff _).mp hPZ 0⟩

namespace DerivedCategory

/-- Triangulatedness alone supplies the zero object needed to restrict
the canonical t-structure to a cohomology condition closed under isomorphisms. -/
instance (priority := low) hasInducedTStructure_homologyIn_of_isTriangulated
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [(homologyIn.{w} P).IsTriangulated] :
    (homologyIn.{w} P).HasInducedTStructure t :=
  have := P.containsZero_of_homologyIn.{w}
  hasInducedTStructure_homologyIn P

/-- Restricting the canonical t-structure to a triangulated cohomology
condition realizes the ordinary full subcategory as the heart. -/
noncomputable instance instHeartHomologyIn
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [(homologyIn.{w} P).IsTriangulated] :
    ((homologyIn.{w} P).tStructure t).Heart P.FullSubcategory :=
  have := P.containsZero_of_homologyIn.{w}
  (homologyIn P).tStructureHeart t _ fun A ↦ homologyIn_singleFunctor_obj_iff A 0

end DerivedCategory
