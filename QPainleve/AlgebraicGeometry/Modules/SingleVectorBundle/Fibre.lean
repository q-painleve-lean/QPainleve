/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Affine
import QPainleve.AlgebraicGeometry.Scheme.AffineChart
public import QPainleve.AlgebraicGeometry.Modules.Tilde.FlatPullback

/-! # The single-bundle criterion on affine charts -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.DerivedDeRham

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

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
  obtain ⟨e⟩ := nonempty_mapDerivedCategory_pullback_tilde_iso K φ
  rw [(isSingleVectorBundle _ _ _).prop_iff_of_iso e,
    isSingleVectorBundle_mapDerivedCategory_tilde_iff _
      (hK.baseChange φ.hom (derivedExtendScalars φ.hom) (derivedExtendScalarsCounit φ.hom)),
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
    singleVectorBundleLocus ((tilde.functor R).mapDerivedCategory.obj K) n r =
      K.singleDegreeHomologyRankLocus n r := by
  refine Scheme.eq_of_forall_range_subset_iff (isOpen_singleVectorBundleLocus _ _ _)
    (K.isOpen_singleDegreeHomologyRankLocus hK n r) fun A j _ ↦ ?_
  let := HasDerivedCategory.standard (Spec A).Modules
  rw [range_subset_singleVectorBundleLocus_iff, isSingleVectorBundle_derivedRestrict_tilde_iff K hK]

end AlgebraicGeometry.Scheme.Modules
