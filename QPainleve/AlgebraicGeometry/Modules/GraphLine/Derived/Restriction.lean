/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Descent

/-! # Restriction and refinement for derived graph lines -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w' w''

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [IsOpenImmersion p] (H : IsPullback p q f g)
    {n : ℤ} {K : Core (DerivedCategory X.Modules)}

include H in
/-- Restricting the ambient complex preserves the graph-line presentation. -/
theorem singleCore_graphLineProperty_derivedRestrict (h : f.graphLineProperty.singleCore n K) :
    q.graphLineProperty.singleCore n (p.derivedRestrict.core.obj K) := by
  apply h.mapDerivedCategory
  exact fun M hM ↦ q.graphLineProperty.prop_of_iso
    (Core.isoMk ((restrictFunctorIsoPullback p).app M.of).symm) (H.graphLineProperty_pullback hM)

include H in
/-- A graph presentation over one chart gives a presentation over any
smaller chart, even with independently chosen cartesian squares and models
of the derived category. -/
theorem singleCore_graphLineProperty_of_refinement
    (h : q.graphLineProperty.singleCore n (p.derivedRestrict.core.obj K))
    {Z W : Scheme.{u}} [HasDerivedCategory.{w''} W.Modules]
    {r : W ⟶ X} {v : W ⟶ Z} {k : Z ⟶ S} [IsOpenImmersion r]
    (G : IsPullback r v f k) (a : Z ⟶ T) (ha : a ≫ g = k) :
    v.graphLineProperty.singleCore n (r.derivedRestrict.core.obj K) := by
  subst k
  let l := H.lift r (v ≫ a) (by rw [G.w, Category.assoc])
  have hl : l ≫ p = r := H.lift_fst _ _ _
  have G' : IsPullback l v q a := G.of_right' H
  have : IsOpenImmersion (l ≫ p) := hl.symm ▸ ‹IsOpenImmersion r›
  have := IsOpenImmersion.of_comp l p
  exact (v.graphLineProperty.singleCore n).prop_of_iso
    (Core.isoMk ((Scheme.Hom.derivedRestrictComp l p r hl).app K.of))
    (G'.singleCore_graphLineProperty_derivedRestrict h)

end CategoryTheory.IsPullback
