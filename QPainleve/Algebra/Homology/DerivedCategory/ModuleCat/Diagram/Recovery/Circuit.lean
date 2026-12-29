/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Recovery.Edge
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Recovery.Rank
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.IterateColimit
public import QPainleve.Algebra.Category.ModuleCat.Diagram.Iterate.Comparison

/-!
# Vertex recovery from localized circuits

The source of each restriction carries a loop, written as a finite
composite of the allowed edges. The corresponding loop at the common
vertex need only be invertible after derived evaluation.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe u v w

namespace DerivedCategory

variable {J : Type*} [Category* J] {R : Type u} [CommRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {X : DerivedCategory (J ⥤ ModuleCat.{u} R)} {d : ℤ}

local notation "ev" => evaluation J (ModuleCat R)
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
    (he : ∀ k, (flatInDegree R d).trW (X.vertexDiagram.map (e k)))

include he in
/-- Composites of elementary extensions still have flat cofiber in degree d. -/
theorem trW_vertexDiagram_of_multiplicativeClosure {x y : J} {g : x ⟶ y}
    (hg : (MorphismProperty.ofHoms e).multiplicativeClosure g) :
    (flatInDegree R d).trW (X.vertexDiagram.map g) := by
  let P := (flatInDegree R d).trW.inverseImage X.vertexDiagram
  exact ((MorphismProperty.ofHoms e).multiplicativeClosure_le_iff P).mpr
    ((MorphismProperty.ofHoms_le_iff e P).mpr he) _ hg

include ht hl hs he

omit [Finite ι] in
/-- The arrow to the common vertex has flat cofiber without assuming
concentration of either endpoint or specifying a model for the colimit. -/
theorem trW_vertexDiagram_of_localized_circuit (i : ι) :
    (flatInDegree R d).trW (X.vertexDiagram.map (p i)) := by
  have hi := hl i
  rw [NatTrans.iterateEdgeComparison_eq] at hi
  exact NatTrans.trW_mapDerivedCategory_app_of_isIso_mapIterateColimit
    ((ev).map (s i)) ((ev).map (t i)) ((ev).map (p i)) _ X (ht i) hi
    (trW_vertexDiagram_of_multiplicativeClosure e he (hs i))

include hT

/-- The torus and each initial vertex recover flat modules. The ordinary
restriction maps are universally injective. -/
theorem flatInDegree_of_localized_circuits (hΓ : flatInDegree R d Γ) :
    flatInDegree R d (X.vertexDiagram.obj o) ∧
      ∀ i, flatInDegree R d (X.vertexDiagram.obj (j i)) ∧ ((A).map (p i)).hom.IsPure := by
  obtain ⟨_, _, h⟩ := hT
  exact NatTrans.flatInDegree_of_gluingDifference h
    (trW_vertexDiagram_of_localized_circuit p s t hp ht hl e hs he) hΓ

/-- The simultaneous quotient test on the actual cohomology diagram
survives arbitrary base change. -/
theorem hasDiagonalRank_of_localized_circuits {r : ℕ} (hΓ : singleDegreeProperty R d r Γ)
    (S : Type*) [CommRing S] [Algebra R S] :
    Submodule.HasDiagonalRank
      (fun i ↦ LinearMap.range (((A).map (p i)).hom.baseChange S)) r := by
  obtain ⟨_, _, h⟩ := hT
  obtain ⟨hflat, hr⟩ :=
    singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp hΓ
  exact NatTrans.hasDiagonalRank_of_gluingDifference h
    (trW_vertexDiagram_of_localized_circuit p s t hp ht hl e hs he) hflat hr S

end DerivedCategory
