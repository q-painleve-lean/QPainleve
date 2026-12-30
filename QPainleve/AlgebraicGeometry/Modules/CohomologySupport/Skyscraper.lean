/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Stalk

/-! # Cohomology support of a residue field skyscraper -/

public section

open CategoryTheory

universe u

open DerivedCategory Order

namespace AlgebraicGeometry.Scheme.Modules

universe w

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- Every specialization of a point has at least its codimension. This applies
to the support of a residue skyscraper, even at a nonclosed point. -/
theorem coheight_le_coheight_of_iso_skyscraperResidueField_of_mem_cohomologySupport
    {K : DerivedCategory X.Modules} {x y : X} {i : ℤ}
    (e : K ≅ (singleFunctor X.Modules i).obj (skyscraperResidueField x))
    (hy : y ∈ cohomologySupport K) : coheight x ≤ coheight y := by
  rw [cohomologySupport_eq_of_iso e, cohomologySupport_singleFunctor,
    stalkSupport_skyscraperResidueField, ← specializes_iff_mem_closure] at hy
  exact coheight_anti (show y ≤ x from hy)

end AlgebraicGeometry.Scheme.Modules
