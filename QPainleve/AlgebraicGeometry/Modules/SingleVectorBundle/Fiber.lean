/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Affine
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Locus
public import QPainleve.AlgebraicGeometry.Modules.Tilde.DerivedPullback
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Flat

/-! # The single-bundle criterion on affine charts -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.DerivedDeRham

universe u v w

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace DerivedCategory

variable {R : CommRingCat.{u}} [HasDerivedCategory.{v} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w} (Spec R).Modules] (K : DerivedCategory (ModuleCat.{u} R))

variable {S : CommRingCat.{u}} [HasDerivedCategory (Spec S).Modules]

/-- The derived affine pullback is a bundle in one degree exactly when the extended
complex is perfect and the image lies in the rank locus. -/
theorem isSingleVectorBundle_derivedPullback_tilde_iff
    [HasDerivedCategory (ModuleCat.{u} S)] (φ : R ⟶ S) (n : ℤ) (r : ℕ) :
    isSingleVectorBundle (Spec S) n r
      ((Spec.map φ).derivedPullback.obj
        ((tilde.functor R).mapDerivedCategory.obj K)) ↔
      IsPerfect S ((derivedExtendScalars φ.hom).obj K) ∧
      Set.range (Spec.map φ) ⊆ K.singleDegreeHomologyRankLocus n r := by
  have e : (Spec.map φ).derivedPullback.obj
      ((tilde.functor R).mapDerivedCategory.obj K) ≅
      (tilde.functor S).mapDerivedCategory.obj ((derivedExtendScalars φ.hom).obj K) :=
    (derivedTildeCompDerivedPullbackIso φ).app K
  rw [(isSingleVectorBundle _ _ _).prop_iff_of_iso e,
    isSingleVectorBundle_mapDerivedCategory_tilde_iff, singleDegreeProperty_def,
    singleDegreeHomologyRankLocus_derivedExtendScalars, Set.preimage_eq_univ_iff]
  rfl

/-- On an affine chart the test can be applied directly to restriction. -/
theorem isSingleVectorBundle_derivedRestrict_tilde_iff
    [HasDerivedCategory (ModuleCat.{u} S)]
    (j : Spec S ⟶ Spec R) [IsOpenImmersion j] (n : ℤ) (r : ℕ) :
    isSingleVectorBundle (Spec S) n r
      (j.derivedRestrict.obj ((tilde.functor R).mapDerivedCategory.obj K)) ↔
      IsPerfect S ((derivedExtendScalars (Spec.preimage j).hom).obj K) ∧
      Set.range j ⊆ K.singleDegreeHomologyRankLocus n r := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective j
  rw [Spec.preimage_map]
  exact ((isSingleVectorBundle _ _ _).prop_iff_of_iso
    ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback (Spec.map φ))).app _ ≪≫
      ((Spec.map φ).derivedPullbackIsoOfFlat.app _).symm)).trans
      (isSingleVectorBundle_derivedPullback_tilde_iff K φ n r)

/-- The intrinsic open on a spectrum is the derived fibre rank locus. -/
theorem singleVectorBundleLocus_mapDerivedCategory_tilde
    (hK : IsPerfect R K) (n : ℤ) (r : ℕ) :
    (singleVectorBundleLocus ((tilde.functor R).mapDerivedCategory.obj K) n r : Set (Spec R)) =
      K.singleDegreeHomologyRankLocus n r := by
  refine TopologicalSpace.IsTopologicalBasis.eq_of_forall_subset_iff
    (Spec R).isBasis_affineOpens (singleVectorBundleLocus _ _ _).isOpen
    (K.isOpen_singleDegreeHomologyRankLocus hK n r) ?_
  rintro _ ⟨U, hU, rfl⟩
  change IsAffineOpen U at hU
  let := HasDerivedCategory.standard (Spec Γ(Spec R, U)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(Spec R, U))
  rw [← hU.range_fromSpec, range_subset_singleVectorBundleLocus_iff,
    isSingleVectorBundle_derivedRestrict_tilde_iff K, and_iff_right
      (hK.baseChange (Spec.preimage hU.fromSpec).hom _ (derivedExtendScalarsCounit _))]

end DerivedCategory
