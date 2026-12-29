/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Recovery.Circuit

/-!
# Ordinary diagrams from localized circuits with prescribed layers

The common vertex and one initial vertex per restriction suffice as starting
points. All other vertices are reached by forward edges. The conclusion
is an isomorphism in the derived category of diagrams, together with purity
and ranks in the resulting ordinary diagram over the base ring.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe u v w

namespace DerivedCategory

variable {J : Type*} [Category* J] {R : Type u} [CommRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (X : DerivedCategory (J ⥤ ModuleCat.{u} R)) {d : ℤ}

local notation "A" => Functor.obj (homologyFunctor (J ⥤ ModuleCat R) d) X

variable {ι : Type u} [Finite ι] {j : ι → J} {o : J} (p : ∀ i, j i ⟶ o)
    (s : ∀ i, j i ⟶ j i) (t : ι → (o ⟶ o)) (hp : ∀ i, p i ≫ t i = s i ≫ p i)

variable {Γ : DerivedCategory (ModuleCat.{u} R)}
    (hT : ∃ (α : Γ ⟶ _) (δ : _ ⟶ Γ⟦(1 : ℤ)⟧), Triangle.mk α ((NatTrans.gluingDifference fun i ↦
      (evaluation J (ModuleCat.{u} R)).map (p i)).mapDerivedCategory.app X) δ ∈ distTriang _)
    (ht : ∀ i, IsIso (X.vertexDiagram.map (t i)))
    (hl : ∀ i, IsIso
      ((NatTrans.iterateEdgeComparison (R := R) s t p hp i).mapDerivedCategory.app X))

variable {I : Type*} {a b : I → J} (e : ∀ k, a k ⟶ b k)
    (hs : ∀ i, (MorphismProperty.ofHoms e).multiplicativeClosure (s i))
    (hc : ∀ y, y = o ∨ ∃ i, ∃ g : j i ⟶ y, (MorphismProperty.ofHoms e).multiplicativeClosure g)

include hT ht hl hs hc

/-- Edges from the initial vertices propagate flatness and concentration
to all intermediate vertices. -/
theorem flatInDegree_all_vertices_of_localized_circuits
    (he : ∀ k, (flatInDegree R d).trW (X.vertexDiagram.map (e k)))
    (hΓ : flatInDegree R d Γ) (y : J) : flatInDegree R d (X.vertexDiagram.obj y) := by
  obtain ⟨hw, hm⟩ := X.flatInDegree_of_localized_circuits p s t hp hT ht hl e hs he hΓ
  rcases hc y with rfl | ⟨i, g, hg⟩
  · exact hw
  · exact flatInDegree.of_source (X.trW_vertexDiagram_of_multiplicativeClosure e he hg) (hm i).1

open TensorProduct

/-- Recovery from the perfect single-degree conditions on the gluing
fibre and the elementary layers. Rank one for the fibre is the line case.
The new base need not be flat over the old one. -/
theorem ordinary_diagram_of_localized_circuits {r : ℕ} (m : I → ℕ)
    (he : ∀ k, (singleDegreeProperty R d (m k)).trW (X.vertexDiagram.map (e k)))
    (hΓ : singleDegreeProperty R d r Γ) (S : Type*) [CommRing S] [Algebra R S] :
    Nonempty (X ≅ (singleFunctor (J ⥤ ModuleCat R) d).obj (A)) ∧
    (∀ y, Module.Flat R ((A).obj y)) ∧
    (∀ i, ((A).map (p i)).hom.IsPure) ∧
    Submodule.HasDiagonalRank (fun i ↦ LinearMap.range (((A).map (p i)).hom.baseChange S)) r ∧
    ∀ k, ((A).map (e k)).hom.IsPure ∧
      let Q := (S ⊗[R] (A).obj (b k)) ⧸ LinearMap.range (((A).map (e k)).hom.baseChange S)
      Module.Finite S Q ∧ Module.Projective S Q ∧
        ∀ x : PrimeSpectrum S, Module.rankAtStalk Q x = m k := by
  have hflat := (singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp hΓ).1
  have hedge (k : I) := ObjectProperty.trW_monotone
    (show singleDegreeProperty R d (m k) ≤ flatInDegree R d from
      fun _ h ↦ (singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp h).1)
    _ (he k)
  have hrank (k : I) := ObjectProperty.trW_monotone
    (show singleDegreeProperty R d (m k) ≤ homologyFiniteProjectiveOfRank R d (m k) from
      fun _ h ↦ (singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp h).2)
    _ (he k)
  have hv := X.flatInDegree_all_vertices_of_localized_circuits p s t hp hT ht hl e hs hc hedge hflat
  have hm := (X.flatInDegree_of_localized_circuits p s t hp hT ht hl e hs hedge hflat).2
  obtain ⟨_, _⟩ := X.isGE_and_isLE_of_vertexDiagram d fun y ↦ (hv y).isZero_homology
  refine ⟨⟨X.isoSingleFunctorHomology d⟩, ?_,
    fun i ↦ (hm i).2, X.hasDiagonalRank_of_localized_circuits p s t hp hT ht hl e hs hedge hΓ S,
    fun k ↦ ⟨((evaluation J (ModuleCat R)).map (e k)).isPure_app_homology_of_trW
        (X := X) (hedge k)
        ((hv _).isZero_homology _ (by lia)),
      X.rankAtStalk_quotient_range_vertexDiagram_of_trW (hrank k)
        ((hv _).isZero_homology _ (by lia)) S⟩⟩
  intro y
  have : Module.Flat R ((X.vertexDiagram ⋙ homologyFunctor (ModuleCat R) d).obj y) :=
    (hv y).flat_homology
  exact Module.Flat.of_linearEquiv
    ((X.vertexDiagramCompHomologyFunctorIso d).app y).symm.toLinearEquiv

end DerivedCategory
