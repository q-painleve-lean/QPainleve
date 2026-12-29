/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Basic
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Basic
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.SingleDegree
public import QPainleve.AlgebraicGeometry.VectorBundle.Affine
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine

/-! # Recognition on an affine scheme by derived fibre ranks -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.DerivedDeRham

universe u v w

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace DerivedCategory

variable {R : CommRingCat.{u}} [HasDerivedCategory.{v} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w} (Spec R).Modules] (K : DerivedCategory (ModuleCat.{u} R))

/-- A perfect complex on an affine scheme represents a single bundle
if and only if all its derived fibres have the indicated rank profile. -/
theorem isSingleVectorBundle_mapDerivedCategory_tilde_iff (hK : IsPerfect R K) (n : ℤ) (r : ℕ) :
    isSingleVectorBundle (Spec R) n r ((tilde.functor R).mapDerivedCategory.obj K) ↔
      K.singleDegreeHomologyRankLocus n r = Set.univ := by
  rw [isSingleVectorBundle_iff_exists_iso,
    (tilde.functor R).exists_iso_singleFunctor_mapDerivedCategory_obj_iff,
    singleDegreeHomologyRankLocus_eq_univ_iff K hK]
  refine exists_congr fun M ↦ and_congr_left' ?_
  rw [CommAlgCat.finiteProjectiveOfRank_prop_iff, and_assoc]
  exact isVectorBundleOfRank_tilde_iff M r

end DerivedCategory
