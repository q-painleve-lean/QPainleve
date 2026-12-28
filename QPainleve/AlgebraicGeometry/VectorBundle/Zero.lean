/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-! # The zero sheaf as a vector bundle -/

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Every zero sheaf is a bundle of rank zero. -/
theorem isVectorBundleOfRank_of_isZero {Y : Scheme.{u}} {M : Y.Modules} (h : IsZero M) :
    isVectorBundleOfRank Y 0 M := by
  let F := FiniteLocallyFreeSheaf.FixedRank.free Y 0
  have hz := F.obj.isZero_obj_iff_forall_rank_eq_zero.mpr F.rank_apply
  exact (isVectorBundleOfRank Y 0).prop_of_iso
    (hz.isoZero ≪≫ h.isoZero.symm) F.isVectorBundleOfRank_obj_obj

end AlgebraicGeometry.Scheme.Modules
