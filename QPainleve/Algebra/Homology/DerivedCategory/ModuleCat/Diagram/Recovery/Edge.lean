/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Diagram.Evaluation
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Basic

/-! # Flat cofibers along paths of a derived diagram -/

public section

open CategoryTheory DerivedCategory

universe u v w

namespace DerivedCategory

variable {J : Type*} [Category* J] {R : Type u} [CommRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (X : DerivedCategory (J ⥤ ModuleCat.{u} R)) {d : ℤ}

variable {I : Type*} {a b : I → J} (e : ∀ k, a k ⟶ b k)
    (he : ∀ k, (flatInDegree R d).trW (X.vertexDiagram.map (e k)))

include he in
/-- Composites of elementary extensions still have flat cofiber in degree d. -/
theorem trW_vertexDiagram_of_multiplicativeClosure {x y : J} {g : x ⟶ y}
    (hg : (MorphismProperty.ofHoms e).multiplicativeClosure g) :
    (flatInDegree R d).trW (X.vertexDiagram.map g) := by
  let P := (flatInDegree R d).trW.inverseImage X.vertexDiagram
  exact ((MorphismProperty.ofHoms e).multiplicativeClosure_le_iff P).mpr
    ((MorphismProperty.ofHoms_le_iff e P).mpr he) _ hg

end DerivedCategory
