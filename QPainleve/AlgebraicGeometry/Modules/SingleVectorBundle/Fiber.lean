/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Affine
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Locus
public import QPainleve.AlgebraicGeometry.Modules.Tilde.FlatPullback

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

/-- A flat affine test map detects the bundle condition by its image. -/
theorem isSingleVectorBundle_mapDerivedCategory_pullback_tilde_iff
    (hK : IsPerfect R K) (φ : R ⟶ S) [Flat (Spec.map φ)] (n : ℤ) (r : ℕ) :
    isSingleVectorBundle (Spec S) n r
      ((Scheme.Modules.pullback (Spec.map φ)).mapDerivedCategory.obj
        ((tilde.functor R).mapDerivedCategory.obj K)) ↔
      Set.range (Spec.map φ) ⊆ K.singleDegreeHomologyRankLocus n r := by
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  have e : (Scheme.Modules.pullback (Spec.map φ)).mapDerivedCategory.obj
      ((tilde.functor R).mapDerivedCategory.obj K) ≅
      (tilde.functor S).mapDerivedCategory.obj ((derivedExtendScalars φ.hom).obj K) :=
    (derivedTildeCompDerivedPullbackIso φ).app K
  rw [(isSingleVectorBundle _ _ _).prop_iff_of_iso e,
    isSingleVectorBundle_mapDerivedCategory_tilde_iff, singleDegreeProperty_def,
    and_iff_right (hK.baseChange φ.hom (derivedExtendScalars φ.hom)
      (derivedExtendScalarsCounit φ.hom)),
    singleDegreeHomologyRankLocus_derivedExtendScalars, Set.preimage_eq_univ_iff]
  rfl

/-- On an affine chart the test can be applied directly to restriction. -/
theorem isSingleVectorBundle_derivedRestrict_tilde_iff
    (hK : IsPerfect R K) (j : Spec S ⟶ Spec R) [IsOpenImmersion j] (n : ℤ) (r : ℕ) :
    isSingleVectorBundle (Spec S) n r
      (j.derivedRestrict.obj ((tilde.functor R).mapDerivedCategory.obj K)) ↔
      Set.range j ⊆ K.singleDegreeHomologyRankLocus n r := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective j
  exact ((isSingleVectorBundle _ _ _).prop_iff_of_iso
    ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback (Spec.map φ))).app _)).trans
      (isSingleVectorBundle_mapDerivedCategory_pullback_tilde_iff K hK φ n r)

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
  rw [← hU.range_fromSpec, range_subset_singleVectorBundleLocus_iff,
    isSingleVectorBundle_derivedRestrict_tilde_iff K hK]

end DerivedCategory
