/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Comparison
public import QPainleve.CategoryTheory.ObjectProperty.Diagram.Detection
public import QPainleve.CategoryTheory.ObjectProperty.Diagram.Edge

import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded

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

open CategoryTheory Limits Triangulated DerivedCategory DerivedCategory.TStructure

universe w w'

namespace CategoryTheory

/-- A jointly conservative family of exact functors induces a jointly
conservative family of functors on unbounded derived categories. -/
theorem JointlyReflectIsomorphisms.mapDerivedCategory
    {C I : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : I → Type*} [∀ i, Category* (D i)] [∀ i, Abelian (D i)]
    [∀ i, HasDerivedCategory.{w'} (D i)] {F : ∀ i, C ⥤ D i}
    [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
    [∀ i, PreservesFiniteColimits (F i)] (hF : JointlyReflectIsomorphisms F) :
    JointlyReflectIsomorphisms (fun i ↦ (F i).mapDerivedCategory) where
  isIso f hf := by
    refine (DerivedCategory.isIso_iff _ _).mpr fun n ↦ (hF.isIso_iff _).mpr fun i ↦ ?_
    exact (NatIso.isIso_map_iff ((F i).mapDerivedCategoryCompHomologyFunctorIso n) f).mp
      ((DerivedCategory.isIso_iff _ _).mp (hf i) n)

end CategoryTheory

namespace DerivedCategory

variable {J A : Type*} [Category* J] [Category* A] [Abelian A]
  [HasDerivedCategory.{w} (J ⥤ A)] [HasDerivedCategory.{w'} A]

/-- The subcategory of derived diagrams bounded at every vertex, with no
uniformity condition on the bounds. -/
def vertexBounded (J A : Type*) [Category* J] [Category* A] [Abelian A]
    [HasDerivedCategory.{w} (J ⥤ A)] [HasDerivedCategory.{w'} A] :
    ObjectProperty (DerivedCategory (J ⥤ A)) :=
  ⨅ j, t.bounded.inverseImage ((evaluation J A).obj j).mapDerivedCategory

/-- Membership amounts to separate bounds for each vertex. -/
theorem vertexBounded_iff (X : DerivedCategory (J ⥤ A)) :
    vertexBounded J A X ↔ ∀ j, t.bounded (((evaluation J A).obj j).mapDerivedCategory.obj X) := by
  simp only [vertexBounded, iInf_apply, iInf_Prop_eq, ObjectProperty.prop_inverseImage_iff]

instance : (vertexBounded J A).IsClosedUnderIsomorphisms := by
  unfold vertexBounded
  infer_instance

instance : (vertexBounded J A).IsTriangulated := by
  unfold vertexBounded
  infer_instance

instance : (vertexBounded J A).HasInducedTStructure t := by
  have := fun j : J ↦ t.bounded.hasInducedTStructure_inverseImage
    ((evaluation J A).obj j).mapDerivedCategory t t
  unfold vertexBounded
  infer_instance

/-- With finitely many vertices separate bounds imply uniform bounds. -/
theorem vertexBounded_eq_bounded [Finite J] :
    vertexBounded J A = t.bounded := by
  ext X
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
  rw [vertexBounded_eq_bounded]
  have h (X : P.FullSubcategory) : (P.tStructure t).bounded X ↔ t.bounded X.obj := by
    simp only [TStructure.mem_bounded_iff, P.tStructure_isGE_iff, P.tStructure_isLE_iff]
  exact ⟨fun hP X hX ↦ (h ⟨X, hX⟩).mp (hP _), fun hP X ↦ (h X).mpr (hP _ X.property)⟩

/-- All ordinary diagrams placed in one degree are vertexwise bounded. -/
@[simp]
theorem vertexBounded_singleFunctor (X : J ⥤ A) (n : ℤ) :
    vertexBounded J A ((singleFunctor _ n).obj X) := by
  rw [vertexBounded_iff]
  intro j
  let F := ((evaluation J A).obj j).mapDerivedCategory
  exact (t.mem_bounded_iff _).mpr
    ⟨⟨n, F.isGE_obj t t _ n⟩, ⟨n, F.isLE_obj t t _ n⟩⟩

section Edges

open CategoryTheory.NatTrans

variable {I : Type*} {D : I → Type*} [∀ i, Category* (D i)]
  {a b : I → J} (e : ∀ i, a i ⟶ b i) (L : ∀ i, A ⥤ D i)

local notation "P" => vertexBounded J A ⊓ homologyIn (commonIsoLocus (edgeComparison e L))

/-- A derived diagram is in the comparison subcategory exactly when each
vertex is bounded and the edge tests hold on every cohomology diagram. -/
theorem mem_edgeComparison_iff (X : DerivedCategory (J ⥤ A)) :
    P X ↔ (∀ j, t.bounded (((evaluation J A).obj j).mapDerivedCategory.obj X)) ∧
      ∀ n : ℤ, ∀ i, IsIso ((L i).map (((homologyFunctor _ n).obj X).map (e i))) := by
  change (vertexBounded J A X ∧ homologyIn (commonIsoLocus (edgeComparison e L)) X) ↔ _
  simp only [vertexBounded_iff, homologyIn_iff,
    commonIsoLocus_iff, edgeComparison_app]

variable [∀ i, Abelian (D i)] [∀ i, (L i).Additive]
  [∀ i, PreservesFiniteLimits (L i)] [∀ i, PreservesFiniteColimits (L i)]

/-- The induced t-structure is bounded when there are finitely many vertices.
The set of arrows being tested need not be finite. -/
theorem bounded_edgeComparison [Finite J] (X : (P).FullSubcategory) :
    ((P).tStructure t).bounded X :=
  (bounded_tStructure_iff_le_vertexBounded P).mpr inf_le_left X

end Edges

end DerivedCategory

namespace CategoryTheory.NatTrans

variable {J A I : Type*} [Category* J] [Category* A] [Abelian A]
  {D : I → Type*} [∀ i, Category* (D i)] [∀ i, Abelian (D i)]
  {F G : ∀ i, (J ⥤ A) ⥤ D i} (τ : ∀ i, F i ⟶ G i)
  [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesFiniteColimits (F i)] [∀ i, (G i).Additive]
  [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]

/-- Requiring separate bounds at every vertex does not change the ordinary
heart of comparisons, even when the vertex set is infinite. -/
noncomputable instance [HasDerivedCategory.{w} (J ⥤ A)] [HasDerivedCategory.{w'} A] :
    ((vertexBounded J A ⊓ homologyIn (commonIsoLocus τ)).tStructure t).Heart
      (commonIsoLocus τ).FullSubcategory :=
  (vertexBounded J A ⊓ homologyIn (commonIsoLocus τ)).tStructureHeart t _ fun X ↦ by
    change vertexBounded J A ((singleFunctor _ 0).obj X) ∧
      homologyIn (commonIsoLocus τ) ((singleFunctor _ 0).obj X) ↔ _
    simp

end CategoryTheory.NatTrans
