/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.In
public import QPainleve.CategoryTheory.Functor.ReflectsIso.Jointly
public import QPainleve.CategoryTheory.Triangulated.TStructure.VertexRestriction

/-!
# Vertex truncations of derived diagrams

We work in the derived category of an abelian functor category, so that
the diagrams retain their higher extension data. Evaluation functors on this
category are t-exact and jointly conservative. Boundedness at the vertices
cuts out a triangulated subcategory with an induced t-structure even for an
infinite diagram. For a finite set of vertices this is the bounded derived
category.

Intersecting with the isomorphism conditions on exact comparisons preserves
the induced t-structure and realizes the ordinary comparison diagrams as its
heart. Monomorphisms and exactness there are tested at all vertices.
-/

public section

open CategoryTheory Limits ZeroObject Triangulated DerivedCategory DerivedCategory.TStructure

universe w w'

namespace DerivedCategory

variable {J A : Type*} [Category* J] [Category* A] [Abelian A]
  [HasDerivedCategory.{w} (J ⥤ A)]

/-- The subcategory of derived diagrams bounded at every vertex, with no
uniformity condition on the bounds. -/
def vertexBounded (J A : Type*) [Category* J] [Category* A] [Abelian A]
    [HasDerivedCategory.{w} (J ⥤ A)] :
    ObjectProperty (DerivedCategory (J ⥤ A)) :=
  fun X ↦ ∀ j : J, (∃ m : ℤ, ∀ i < m, IsZero (((homologyFunctor _ i).obj X).obj j)) ∧
    ∃ n : ℤ, ∀ i > n, IsZero (((homologyFunctor _ i).obj X).obj j)

/-- Membership amounts to separate bounds for each vertex, independently of
the chosen model of the derived category of the target. -/
theorem vertexBounded_iff [HasDerivedCategory.{w'} A] (X : DerivedCategory (J ⥤ A)) :
    vertexBounded J A X ↔ ∀ j, t.bounded (((evaluation J A).obj j).mapDerivedCategory.obj X) := by
  unfold vertexBounded
  refine forall_congr' fun j ↦ ?_
  have h (i : ℤ) := (((evaluation J A).obj j).mapDerivedCategoryCompHomologyFunctorIso i).app X
  simp only [TStructure.mem_bounded_iff, DerivedCategory.isGE_iff, DerivedCategory.isLE_iff]
  exact and_congr (exists_congr fun _ ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦
    (h i).isZero_iff.symm) (exists_congr fun _ ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦
      (h i).isZero_iff.symm)

theorem vertexBounded_eq_iInf [HasDerivedCategory.{w'} A] :
    vertexBounded J A =
      ⨅ j, t.bounded.inverseImage ((evaluation J A).obj j).mapDerivedCategory := by
  ext X
  simp only [vertexBounded_iff, iInf_apply, iInf_Prop_eq, ObjectProperty.prop_inverseImage_iff]

instance : (vertexBounded J A).IsClosedUnderIsomorphisms := by
  let := HasDerivedCategory.standard A
  rw [vertexBounded_eq_iInf]
  infer_instance

instance : (vertexBounded J A).IsTriangulated := by
  let := HasDerivedCategory.standard A
  rw [vertexBounded_eq_iInf]
  infer_instance

instance : (vertexBounded J A).HasInducedTStructure t := by
  let := HasDerivedCategory.standard A
  have := fun j : J ↦ t.bounded.hasInducedTStructure_inverseImage
    ((evaluation J A).obj j).mapDerivedCategory t t
  simp only [vertexBounded_eq_iInf]
  infer_instance

/-- With finitely many vertices separate bounds imply uniform bounds. -/
theorem vertexBounded_eq_bounded [Finite J] :
    vertexBounded J A = t.bounded := by
  ext X
  let := HasDerivedCategory.standard A
  rw [vertexBounded_iff]
  exact ((jointlyReflectIsomorphisms_evaluation J A).mapDerivedCategory.mem_bounded_iff
    t (fun _ ↦ t) X).symm

/-- A triangulated subcategory of derived diagrams stable under truncations
has bounded induced t-structure exactly when its objects are vertexwise
bounded, provided there are only finitely many vertices. -/
theorem bounded_tStructure_iff_le_vertexBounded [Finite J]
    (P : ObjectProperty (DerivedCategory (J ⥤ A))) [P.IsTriangulated]
    [P.HasInducedTStructure t] :
    (∀ X, (P.tStructure t).bounded X) ↔ P ≤ vertexBounded J A := by
  rw [vertexBounded_eq_bounded, P.bounded_tStructure_iff_le_bounded]

/-- All ordinary diagrams placed in one degree are vertexwise bounded. -/
@[simp]
theorem vertexBounded_singleFunctor (X : J ⥤ A) (n : ℤ) :
    vertexBounded J A ((singleFunctor _ n).obj X) := by
  let := HasDerivedCategory.standard A
  rw [vertexBounded_iff]
  intro j
  let F := ((evaluation J A).obj j).mapDerivedCategory
  exact (t.mem_bounded_iff _).mpr
    ⟨⟨n, F.isGE_obj t t _ n⟩, ⟨n, F.isLE_obj t t _ n⟩⟩

/-- Vertexwise bounds preserve the ordinary heart of any triangulated
cohomology condition, even for an infinite diagram. -/
noncomputable instance instHeartVertexBoundedInfHomologyIn
    (R : ObjectProperty (J ⥤ A)) [R.ContainsZero]
    [R.IsClosedUnderIsomorphisms] [(homologyIn.{w} R).IsTriangulated] :
    ((vertexBounded J A ⊓ homologyIn R).tStructure t).Heart R.FullSubcategory :=
  (vertexBounded J A ⊓ homologyIn R).tStructureHeart t _ fun X ↦ by
    change vertexBounded J A ((singleFunctor _ 0).obj X) ∧
      homologyIn R ((singleFunctor _ 0).obj X) ↔ _
    simp

end DerivedCategory
