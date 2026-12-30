/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.ResidueHomologyRank.Basic
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Stalk
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointAmplitude.Minimal
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Vanishing

/-! # Cohomological support and the derived residue fibre -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti TauCeti.DerivedDeRham

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] {K : DerivedCategory X.Modules}
    {x : X}

/-- Every derived fibre rank vanishes away from the support, for arbitrary complexes. -/
theorem residueHomologyRank_eq_zero_of_notMem_cohomologySupport
    (hx : x ∉ cohomologySupport K) (i : ℤ) : residueHomologyRank K x i = 0 := by
  let R := X.presheaf.stalk x
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (ModuleCat.{u} (IsLocalRing.ResidueField R))
  have h := (notMem_cohomologySupport_iff K x).mp hx
  rw [residueHomologyRank_def]
  exact (isZero_derivedExtendScalars_iff_forall_fieldHomologyRank_eq_zero _
    (IsLocalRing.residue R)).mp ((derivedExtendScalars _).map_isZero h) i

/-- At a perfect stalk the derived residue fibre detects cohomological support. -/
theorem notMem_cohomologySupport_iff_residueHomologyRank_eq_zero_of_isPerfect_stalk
    (h : letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
         IsPerfect (X.presheaf.stalk x) ((linearStalkFunctor x).mapDerivedCategory.obj K)) :
    x ∉ cohomologySupport K ↔ ∀ i, residueHomologyRank K x i = 0 := by
  refine ⟨residueHomologyRank_eq_zero_of_notMem_cohomologySupport, fun hz ↦ ?_⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  rw [notMem_cohomologySupport_iff, isZero_iff_forall_isZero_homologyFunctor_obj]
  intro i
  exact h.isZero_homology_of_fieldHomologyRank_eq_zero i ((residueHomologyRank_def x i).symm.trans
    (hz i))

/-- The support of a perfect complex is detected by nonzero derived fibre ranks. -/
theorem notMem_cohomologySupport_iff_residueHomologyRank_eq_zero (hK : isPerfect X K) (x : X) :
    x ∉ cohomologySupport K ↔ ∀ i, residueHomologyRank K x i = 0 := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  exact notMem_cohomologySupport_iff_residueHomologyRank_eq_zero_of_isPerfect_stalk
    (isPerfect_linearStalkFunctor_obj x hK)

end AlgebraicGeometry.Scheme.Modules
