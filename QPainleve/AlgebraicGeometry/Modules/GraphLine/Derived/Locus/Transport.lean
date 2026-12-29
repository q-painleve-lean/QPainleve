/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.Pullback.Restrict
public import QPainleve.AlgebraicGeometry.Modules.Derived.RestrictPullback
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Pullback

/-! # Transport of graph-line neighbourhoods through flat pullback -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w' w₁ w₂

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [Flat p] (H : IsPullback p q f g) (n : ℤ) (K : Core (DerivedCategory X.Modules))

include H in
/-- Test the graph condition on a chart upstairs after restricting the
original complex downstairs. Only the ambient projection has to be flat. -/
theorem le_derivedGraphLineLocus_pullback_iff
    {U : S.Opens} {V : T.Opens} (e : V ≤ g ⁻¹ᵁ U)
    [HasDerivedCategory.{w₁} (f ⁻¹ᵁ U).toScheme.Modules]
    [HasDerivedCategory.{w₂} (q ⁻¹ᵁ V).toScheme.Modules] :
    V ≤ q.derivedGraphLineLocus n ((pullback p).mapDerivedCategory.core.obj K) ↔
      (q ∣_ V).graphLineProperty.singleCore n
        ((pullback (p.resLE _ _
          (H.toCommSq.preimage_le_preimage_of_le e))).mapDerivedCategory.core.obj
          ((f ⁻¹ᵁ U).ι.derivedRestrict.core.obj K)) := by
  rw [Scheme.Hom.le_derivedGraphLineLocus_iff]
  let i := (derivedRestrictPullbackIso p _ _
    (H.toCommSq.preimage_le_preimage_of_le e)).app K.of
  exact ((q ∣_ V).graphLineProperty.singleCore n).prop_iff_of_iso (Core.isoMk i)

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
  apply (H.le_derivedGraphLineLocus_pullback_iff n K (U := U) (V := V) le_rfl).mpr
  exact (H.morphismRestrict_resLE (U := U) (V := V) le_rfl).singleCore_graphLineProperty_pullback n
    ((f.le_derivedGraphLineLocus_iff n K U).mp le_rfl)

end CategoryTheory.IsPullback
