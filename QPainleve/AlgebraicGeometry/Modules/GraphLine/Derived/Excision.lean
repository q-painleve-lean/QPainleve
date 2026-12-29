/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Excision
public import QPainleve.AlgebraicGeometry.Modules.Restriction.Homology

/-! # Excision for graph lines in the derived category -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] (f : X ⟶ Y)
    {U V : X.Opens} [HasDerivedCategory.{w} U.toScheme.Modules]
    [HasDerivedCategory.{w} V.toScheme.Modules]

/-- Restricting to any open containing the support preserves and reflects graph lines. -/
theorem derivedGraphLineProperty_iff_of_isZero_restrict
    (hUV : U ⊔ V = ⊤) {K : DerivedCategory X.Modules} (hU : IsZero (U.ι.derivedRestrict.obj K)) :
    f.derivedGraphLineProperty K ↔
      (V.ι ≫ f).derivedGraphLineProperty (V.ι.derivedRestrict.obj K) := by
  have hz := isZero_homology_restrict_iff_of_isZero_restrict hUV hU
  have hu := ((homologyFunctor U.toScheme.Modules 0).map_isZero hU).of_iso
    (((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryCompHomologyFunctorIso 0).app K).symm
  rw [derivedGraphLineProperty_iff, derivedGraphLineProperty_iff,
    isGE_iff, isLE_iff, isGE_iff, isLE_iff, f.graphLineProperty_iff_of_isZero_restrict hUV _ hu]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun _ ↦ (hz i).symm)
    (and_congr (forall_congr' fun i ↦ forall_congr' fun _ ↦ (hz i).symm) ?_)
  exact (V.ι ≫ f).graphLineProperty.prop_iff_of_iso (Core.isoMk
    (((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategoryCompHomologyFunctorIso 0).app K).symm)

end AlgebraicGeometry.Scheme.Hom
