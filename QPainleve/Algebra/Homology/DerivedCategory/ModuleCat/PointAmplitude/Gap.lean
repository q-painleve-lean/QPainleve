/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointAmplitude.Minimal
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Localization

/-! # Detecting gaps in perfect complexes at closed points -/

public section

open CategoryTheory Limits TauCeti TauCeti.DerivedDeRham DerivedCategory

universe u w

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {K : DerivedCategory (ModuleCat.{u} R)}

namespace TauCeti.DerivedDeRham.IsPerfect

/-- A missing degree in every closed fibre is missing in cohomology. -/
theorem isZero_homology_of_forall_fieldHomologyRank_eq_zero (hK : IsPerfect R K) (i : ℤ)
    (h : ∀ (I : Ideal R) [I.IsMaximal], K.fieldHomologyRank (algebraMap R I.ResidueField) i = 0) :
    IsZero ((homologyFunctor _ i).obj K) := by
  apply K.isZero_homology_of_localization_maximal
  intro I hI
  let := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
  let f := algebraMap R (Localization.AtPrime I)
  apply (hK.baseChange f (derivedExtendScalars f)
    (derivedExtendScalarsCounit f)).isZero_homology_of_fieldHomologyRank_eq_zero
  rw [fieldHomologyRank_derivedExtendScalars]
  exact h I

/-- After a gap in the derived fibres at all closed points, cohomology is torsion-free. -/
theorem isTorsionFree_homology_of_forall_fieldHomologyRank_prev_eq_zero (hK : IsPerfect R K)
    (i : ℤ) (h : ∀ (I : Ideal R) [I.IsMaximal],
      K.fieldHomologyRank (algebraMap R I.ResidueField) (i - 1) = 0) :
    Module.IsTorsionFree R ((homologyFunctor (ModuleCat R) i).obj K) := by
  apply K.isTorsionFree_homology_of_localization_maximal
  intro I hI
  let := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
  let f := algebraMap R (Localization.AtPrime I)
  apply (hK.baseChange f (derivedExtendScalars f)
    (derivedExtendScalarsCounit f)).isTorsionFree_homology_of_fieldHomologyRank_prev_eq_zero
  rw [fieldHomologyRank_derivedExtendScalars]
  exact h I

end TauCeti.DerivedDeRham.IsPerfect
