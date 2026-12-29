/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Support
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Skyscraper

/-! # Rank and first Chern class of a point in codimension at least two -/

public section

open CategoryTheory

universe u

open DerivedCategory Order

namespace AlgebraicGeometry.Scheme.Modules

universe w

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

namespace isStrictlyPerfect

variable [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {K : CochainComplex X.Modules ℤ}

/-- Every strictly perfect representative of a shifted residue field in
codimension at least two has rank zero and trivial determinant. -/
theorem virtualRank_eq_zero_and_determinantClass_eq_one_of_iso_skyscraperResidueField
    (h : isStrictlyPerfect X K) {x : X} (hx : 2 ≤ coheight x) {i : ℤ}
    (e : Q.obj K ≅ (singleFunctor X.Modules i).obj (skyscraperResidueField x)) :
    h.virtualRank = 0 ∧ h.determinantClass = 1 :=
  h.virtualRank_eq_zero_and_determinantClass_eq_one_of_two_le_coheight fun _ hy ↦
    hx.trans (coheight_le_coheight_of_iso_skyscraperResidueField_of_mem_cohomologySupport e hy)

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules
