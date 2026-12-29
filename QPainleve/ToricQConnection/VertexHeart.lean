/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Vertex
public import QPainleve.CategoryTheory.ObjectProperty.Diagram.Intersection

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

open CategoryTheory Limits NatTrans ObjectProperty

namespace QPainleve.ToricQConnection

variable {J A I : Type*} [Category* J] [Category* A]
  {D : I → Type*} [∀ i, Category* (D i)]
  {a b : I → J} (e : ∀ i, a i ⟶ b i) (L : ∀ i, A ⥤ D i)

variable [Abelian A] [∀ i, Abelian (D i)] [∀ i, (L i).Additive]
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
    X.vertexSubobject j (torusIntersection e L hz X S) =
      (Subobject.pullback (X.obj.map (hz.from j))).obj S :=
  vertexSubobject_diagramIntersection (commonIsoLocus_const e L) hz X S j

/-- Evaluation at the torus recovers the original subobject. -/
@[simp high]
theorem vertexSubobject_torusIntersection_self (S : Subobject (X.obj.obj z)) :
    X.vertexSubobject z (torusIntersection e L hz X S) = S :=
  vertexSubobject_diagramIntersection_self (commonIsoLocus_const e L) hz X S

/-- Universal property of the intersection in the comparison heart. -/
theorem le_torusIntersection_iff (Y : Subobject X) (S : Subobject (X.obj.obj z)) :
    Y ≤ torusIntersection e L hz X S ↔ X.vertexSubobject z Y ≤ S :=
  le_diagramIntersection_iff (commonIsoLocus_const e L) hz X Y S

end QPainleve.ToricQConnection
