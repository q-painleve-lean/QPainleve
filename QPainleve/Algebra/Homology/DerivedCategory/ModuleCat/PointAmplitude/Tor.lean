/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointAmplitude.Minimal
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Localization
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.TensorBaseChange

/-! # Testing Tor amplitude at maximal ideals -/

public section

open CategoryTheory Limits TauCeti TauCeti.DerivedDeRham DerivedCategory

universe u w

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {K : DerivedCategory (ModuleCat.{u} R)}

namespace DerivedCategory

/-- Tor amplitude can be checked after derived localization at maximal ideals.
This implication has no finiteness hypothesis on the complex. -/
theorem torAmplitude_of_localization_maximal {a b : ℤ}
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      letI := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
      torAmplitude (ModuleCat (Localization.AtPrime I)) a b
        ((derivedExtendScalars (algebraMap R (Localization.AtPrime I))).obj K)) :
    torAmplitude (ModuleCat R) a b K := by
  refine torAmplitude_iff.mpr fun M i hi ↦ ?_
  apply isZero_homology_of_localization_maximal
  intro I hI
  let := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
  let f := algebraMap R (Localization.AtPrime I)
  exact IsZero.of_iso (torAmplitude_iff.mp (h I) ((ModuleCat.extendScalars f).obj M) i hi)
    ((homologyFunctor _ i).mapIso (derivedExtendScalarsTensorSingleIso f K M 0))

end DerivedCategory

namespace TauCeti.DerivedDeRham.IsPerfect

/-- For a perfect complex, testing Tor amplitude against residue fields of maximal
ideals suffices, even if the ring is not noetherian. -/
theorem torAmplitude_iff_forall_fieldHomologyRank_eq_zero (hK : IsPerfect R K) (a b : ℤ) :
    torAmplitude (ModuleCat R) a b K ↔
      ∀ (I : Ideal R) [I.IsMaximal], ∀ i, i ∉ Set.Icc a b →
        K.fieldHomologyRank (algebraMap R I.ResidueField) i = 0 := by
  constructor
  · intro h I hI i hi
    exact K.fieldHomologyRank_eq_zero_of_torAmplitude h _ i hi
  · intro h
    apply torAmplitude_of_localization_maximal
    intro I hI
    let := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
    let f := algebraMap R (Localization.AtPrime I)
    apply ((hK.baseChange f (derivedExtendScalars f)
      (derivedExtendScalarsCounit f)).torAmplitude_iff_fieldHomologyRank_eq_zero a b).mpr
    intro i hi
    rw [fieldHomologyRank_derivedExtendScalars]
    exact h I i hi

end TauCeti.DerivedDeRham.IsPerfect
