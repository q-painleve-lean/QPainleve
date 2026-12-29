/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Vertex
public import QPainleve.CategoryTheory.ObjectProperty.DiagramIntersection

/-!
# Vertex hearts for diagrams with localized edges

A family of arrows in an indexing category is required to become invertible
after applying a specified exact functor for each arrow, such as a flat
localization. The arrows may have different target categories.

For a finite set of vertices the derived comparison category with separate
bounds at each vertex carries a bounded t-structure. The ordinary comparison
diagrams are its heart, with exactness tested at the vertices. If the torus
is a terminal vertex, every subobject there gives a subobject of the diagram
by intersection. This construction is an order embedding, even if some
other subobjects are invisible at the torus.
-/

public section

open CategoryTheory Limits NatTrans ObjectProperty DerivedCategory DerivedCategory.TStructure

universe w w'

namespace QPainleve.ToricQConnection

variable {J A I : Type*} [Category* J] [Category* A]
  {D : I → Type*} [∀ i, Category* (D i)]
  {a b : I → J} (e : ∀ i, a i ⟶ b i) (L : ∀ i, A ⥤ D i)

/-- The comparison at an edge is its image under the corresponding functor. -/
def edgeComparison (i : I) :
    (evaluation J A).obj (a i) ⋙ L i ⟶ (evaluation J A).obj (b i) ⋙ L i :=
  Functor.whiskerRight ((evaluation J A).map (e i)) (L i)

@[simp]
theorem edgeComparison_app (i : I) (X : J ⥤ A) :
    (edgeComparison e L i).app X = (L i).map (X.map (e i)) := by
  rfl

/-- Every constant diagram satisfies the edge conditions. -/
theorem commonIsoLocus_const (B : A) :
    commonIsoLocus (edgeComparison e L) ((Functor.const J).obj B) := by
  rw [commonIsoLocus_iff]
  intro i
  rw [edgeComparison_app]
  exact (L i).map_isIso (𝟙 B)

/-- A subdiagram cartesian along the specified edges still satisfies the
comparison conditions if the functors preserve pullbacks. -/
theorem commonIsoLocus_of_isPullback [∀ i, PreservesLimitsOfShape WalkingCospan (L i)]
    {X Y : J ⥤ A} (f : Y ⟶ X) (hX : commonIsoLocus (edgeComparison e L) X)
    (h : ∀ i, IsPullback (Y.map (e i)) (f.app (a i)) (f.app (b i)) (X.map (e i))) :
    commonIsoLocus (edgeComparison e L) Y := by
  simp only [commonIsoLocus_iff, edgeComparison_app] at hX ⊢
  exact fun i ↦ ((h i).map (L i)).isIso_fst_of_isIso (hX i)

variable [Abelian A]

section Derived

variable [HasDerivedCategory.{w} (J ⥤ A)] [HasDerivedCategory.{w'} A]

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

end Derived

variable [∀ i, Abelian (D i)] [∀ i, (L i).Additive]
  [∀ i, PreservesFiniteLimits (L i)] [∀ i, PreservesFiniteColimits (L i)]
  {z : J} (hz : IsTerminal z) (X : (commonIsoLocus (edgeComparison e L)).FullSubcategory)

/-- Intersection embeds the subobjects at the torus into the subobjects
of the comparison diagram. -/
noncomputable def torusIntersection :
    Subobject (X.obj.obj z) ↪o Subobject X :=
  OrderEmbedding.ofMapLEIff (diagramIntersection (commonIsoLocus_const e L) hz X)
    fun _ _ ↦ (diagramIntersectionInsertion (commonIsoLocus_const e L) hz X).u_le_u_iff

/-- The subobject at each vertex is the inverse image along the structure map. -/
@[simp]
theorem vertexSubobject_torusIntersection (S : Subobject (X.obj.obj z)) (j : J) :
    vertexSubobject X j (torusIntersection e L hz X S) =
      (Subobject.pullback (X.obj.map (hz.from j))).obj S :=
  vertexSubobject_diagramIntersection (commonIsoLocus_const e L) hz X S j

/-- Evaluation at the torus recovers the original subobject. -/
@[simp high]
theorem vertexSubobject_torusIntersection_self (S : Subobject (X.obj.obj z)) :
    vertexSubobject X z (torusIntersection e L hz X S) = S :=
  vertexSubobject_diagramIntersection_self (commonIsoLocus_const e L) hz X S

/-- Universal property of the intersection in the comparison heart. -/
theorem le_torusIntersection_iff (Y : Subobject X) (S : Subobject (X.obj.obj z)) :
    Y ≤ torusIntersection e L hz X S ↔ vertexSubobject X z Y ≤ S :=
  le_diagramIntersection_iff (commonIsoLocus_const e L) hz X Y S

end QPainleve.ToricQConnection
