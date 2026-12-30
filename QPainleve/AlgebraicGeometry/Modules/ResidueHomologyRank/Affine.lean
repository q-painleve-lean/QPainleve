/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueHomologyRank.Basic
public import QPainleve.AlgebraicGeometry.Modules.Tilde.Stalk
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatBaseChange

/-! # Derived residue ranks via arbitrary affine charts -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry

universe u v v' w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    {K : DerivedCategory X.Modules}

/-- Every affine presentation around the point computes its intrinsic
rank. The field can be any extension of the residue field. -/
theorem residueHomologyRank_eq_of_tilde
    {R : CommRingCat.{u}} [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w'} (Spec R).Modules] {i : Spec R ⟶ X} [IsOpenImmersion i]
    {P : DerivedCategory (ModuleCat.{u} R)}
    (e : (tilde.functor R).mapDerivedCategory.obj P ≅ i.derivedRestrict.obj K)
    {F : Type u} [Field F] (a : R →+* F) {p : PrimeSpectrum R}
    (hp : p.asIdeal = RingHom.ker a) (n : ℤ) :
    residueHomologyRank K (i p) n = P.fieldHomologyRank a n := by
  let q : Spec R := p
  let S := (Spec R).presheaf.stalk q
  let : Algebra R S := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S p.asIdeal
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let φ := algebraMap R S
  have hf : φ.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S p.asIdeal.primeCompl)
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let l := (Functor.mapDerivedCategoryCompIso (tilde.functor R)
      (linearStalkFunctor q)).app P ≪≫
    (NatIso.mapDerivedCategory (tilde.extendScalarsIsoStalkFunctor (R := R) q)).symm.app P ≪≫
    (φ.derivedExtendScalarsIsoMapDerivedCategory.app P).symm
  have hk : RingHom.ker ((IsLocalRing.residue S).comp φ) = RingHom.ker a := by
    refine (congrArg (Ideal.comap φ) (IsLocalRing.ker_residue (R := S))).trans ?_
    exact (IsLocalization.AtPrime.under_maximalIdeal S p.asIdeal).trans hp
  refine (residueHomologyRank_derivedRestrict (K := K) i q n).symm.trans
    ((residueHomologyRank_eq_of_iso e q n).symm.trans ?_)
  rw [residueHomologyRank_def]
  exact (fieldHomologyRank_eq_of_iso _ l _ n).trans
    ((fieldHomologyRank_derivedExtendScalars P φ (IsLocalRing.residue S) n).trans
      (P.fieldHomologyRank_eq_of_ker_eq _ a hk n))

/-- In an affine chart the prescribed residue rank profile pulls back
to the single-degree rank locus of the presenting complex. -/
theorem preimage_setOf_residueHomologyRank (n : ℤ) (r : ℕ)
    {R : CommRingCat.{u}} [HasDerivedCategory.{w'} (Spec R).Modules]
    [HasDerivedCategory.{v'} (ModuleCat.{u} R)] {j : Spec R ⟶ X} [IsOpenImmersion j]
    {P : DerivedCategory (ModuleCat.{u} R)}
    (e : (tilde.functor R).mapDerivedCategory.obj P ≅ j.derivedRestrict.obj K) :
    j ⁻¹' {x | ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0} =
      P.singleDegreeHomologyRankLocus n r := by
  ext p
  change PrimeSpectrum R at p
  let a := algebraMap R p.asIdeal.ResidueField
  have hp : p.asIdeal = RingHom.ker a := p.asIdeal.ker_algebraMap_residueField.symm
  change (∀ i, residueHomologyRank K (j p) i = if i = n then (r : Cardinal) else 0) ↔ _
  simp only [residueHomologyRank_eq_of_tilde e a hp]
  exact (P.mem_singleDegreeHomologyRankLocus_iff a hp n r).symm

end AlgebraicGeometry.Scheme.Modules
