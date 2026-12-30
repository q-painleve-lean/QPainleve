/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Cohomology
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine

/-! # Higher direct images of sheaves concentrated over a point -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)

/-- If the closure of the support lies over a point, vanishing of one
cohomology group implies vanishing of the corresponding higher direct image.
This includes the ordinary direct image in degree zero. -/
theorem isZero_higherDirectImage_of_closure_stalkSupport_subset_fiber
    {y : Y} (h : closure M.stalkSupport ⊆ f ⁻¹' {y})
    (q : ℕ) (hq : Subsingleton (Cohomology M q)) :
    IsZero ((f.higherDirectImage q).obj M) := by
  have H := M.subsingleton_cohomologyOn_preimage_of_closure_stalkSupport_subset_fiber f h q hq
  cases q with
  | zero =>
    refine ((f.higherDirectImageZeroIso).app M).isZero_iff.mpr
      ((isZero_iff_subsingleton_sections _).mpr fun W ↦ ?_)
    exact @Equiv.subsingleton _ _ (M.cohomologyOnZeroEquiv (f ⁻¹ᵁ W)).symm.toEquiv (H W)
  | succ q =>
    exact f.isZero_higherDirectImage_succ_of_isBasis M q Y.isBasis_affineOpens fun W _ ↦ H W

end AlgebraicGeometry.Scheme.Hom
