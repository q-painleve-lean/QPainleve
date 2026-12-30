/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange

/-! # The restriction unit for complexes supported away from the boundary -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

/-- A complex is recovered by derived direct image from any open immersion
containing the closure of its cohomological support. No quasi-coherence or
quasi-compactness assumption is needed. -/
theorem isIso_derivedRestrictAdjunction_unit_app_of_closure_cohomologySupport_subset
    {X U : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} U.Modules]
    (j : U ⟶ X) [IsOpenImmersion j] {K : DerivedCategory X.Modules}
    (h : closure (cohomologySupport K) ⊆ Set.range j) :
    IsIso (j.derivedRestrictAdjunction.unit.app K) := by
  let V : X.Opens := ⟨(closure (cohomologySupport K))ᶜ, isClosed_closure.isOpen_compl⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  let := HasDerivedCategory.standard j.opensRange.toScheme.Modules
  have hc : V ⊔ j.opensRange = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    exact or_iff_not_imp_left.mpr fun hx ↦ h (not_not.mp hx)
  have hz : IsZero (V.ι.derivedRestrict.obj K) := by
    rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, V.range_ι]
    exact Set.disjoint_left.mpr fun _ hx hy ↦ hx (subset_closure hy)
  have := Scheme.isIso_derivedRestrictAdjunction_unit_app_of_isZero hc hz
  have he : j.isoOpensRange.inv ≫ j = j.opensRange.ι := by simp
  exact j.derivedRestrictAdjunction.isIso_unit_app_of_iso
    (asIso (j.opensRange.ι.derivedRestrictAdjunction.unit.app K) ≪≫
      (j.isoOpensRange.inv.totalDirectImageCompIsoOfIsOpenImmersionOfEq j he).app _)

end AlgebraicGeometry.Scheme.Hom
