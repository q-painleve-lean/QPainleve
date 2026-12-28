/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-! # The zero sheaf as a vector bundle -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- A zero sheaf of modules is a vector bundle of rank zero. -/
theorem isVectorBundleOfRank_zero_of_isZero {Y : Scheme.{u}} {M : Y.Modules} (hM : IsZero M) :
    isVectorBundleOfRank Y 0 M := by
  let F := FiniteLocallyFreeSheaf.FixedRank.free Y 0
  have hz := F.obj.isZero_obj_iff_forall_rank_eq_zero.mpr F.rank_apply
  exact (isVectorBundleOfRank Y 0).prop_of_iso
    (hz.isoZero ≪≫ hM.isoZero.symm) F.isVectorBundleOfRank_obj_obj

end AlgebraicGeometry.Scheme.Modules
