/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.Pullback.Restrict
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Restriction.Flat
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Pullback

/-! # Transport of graph-line neighbourhoods through flat pullback -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w' w₁ w₂

/-- Test the graph condition after restricting the complex to any open
containing the image of the chosen chart. Only the map of total spaces
has to be flat. -/
theorem AlgebraicGeometry.Scheme.Hom.le_derivedGraphLineLocus_pullback_iff
    {X Y T : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (q : Y ⟶ T) {p : Y ⟶ X} [Flat p] (n : ℤ) (K : Core (DerivedCategory X.Modules))
    {U : X.Opens} {V : T.Opens} (h : q ⁻¹ᵁ V ≤ p ⁻¹ᵁ U)
    [HasDerivedCategory.{w₁} U.toScheme.Modules]
    [HasDerivedCategory.{w₂} (q ⁻¹ᵁ V).toScheme.Modules] :
    V ≤ q.derivedGraphLineLocus n ((pullback p).mapDerivedCategory.core.obj K) ↔
      (q ∣_ V).graphLineProperty.singleCore n
        ((pullback (p.resLE _ _ h)).mapDerivedCategory.core.obj
          (U.ι.derivedRestrict.core.obj K)) := by
  rw [Scheme.Hom.le_derivedGraphLineLocus_iff]
  let i := (p.derivedRestrictPullbackIso _ _ h).app K.of
  exact ((q ∣_ V).graphLineProperty.singleCore n).prop_iff_of_iso (Core.isoMk i)

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [Flat p] (H : IsPullback p q f g) (n : ℤ) (K : Core (DerivedCategory X.Modules))

include H in
/-- Every graph-line neighbourhood pulls back to one under a flat
ambient projection. No quasi-coherence hypothesis is needed. -/
theorem preimage_derivedGraphLineLocus_le :
    g ⁻¹ᵁ f.derivedGraphLineLocus n K ≤
      q.derivedGraphLineLocus n ((pullback p).mapDerivedCategory.core.obj K) := by
  let U := f.derivedGraphLineLocus n K
  let V := g ⁻¹ᵁ U
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  let := HasDerivedCategory.standard (q ⁻¹ᵁ V).toScheme.Modules
  apply (q.le_derivedGraphLineLocus_pullback_iff n K
    (H.toCommSq.preimage_le_preimage_of_le (U := U) (V := V) le_rfl)).mpr
  exact (H.morphismRestrict_resLE (U := U) (V := V) le_rfl).singleCore_graphLineProperty_pullback n
    ((f.le_derivedGraphLineLocus_iff n K U).mp le_rfl)

end CategoryTheory.IsPullback
