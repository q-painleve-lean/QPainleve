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

/-- Restricting the canonical t-structure to a triangulated cohomology
condition realizes the ordinary full subcategory as the heart. -/
noncomputable instance instHeartHomologyIn
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [(homologyIn.{w} P).IsTriangulated] :
    letI := P.containsZero_of_homologyIn.{w}
    ((homologyIn.{w} P).tStructure t).Heart P.FullSubcategory := by
  letI := P.containsZero_of_homologyIn.{w}
  exact (homologyIn P).tStructureHeart t _ fun A ↦ homologyIn_singleFunctor_obj_iff A 0

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Cohomology conditions distribute over intersections of object properties. -/
theorem _root_.CategoryTheory.ObjectProperty.homologyIn_inf (P Q : ObjectProperty C) :
    homologyIn (P ⊓ Q) = homologyIn P ⊓ homologyIn Q := by
  ext X
  simp only [homologyIn_iff, ObjectProperty.prop_inf_iff, forall_and]

instance (P Q : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [(homologyIn.{w} P).IsTriangulated]
    [(homologyIn Q).IsTriangulated] : (homologyIn (P ⊓ Q)).IsTriangulated := by
  rw [ObjectProperty.homologyIn_inf]
  infer_instance

end DerivedCategory
