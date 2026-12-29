/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatBaseChange
public import QPainleve.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Flat.Localization

/-! # Detecting cohomology after localization at maximal ideals -/

public section

open CategoryTheory Limits TauCeti

universe u w w'

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (K : DerivedCategory (ModuleCat.{u} R))

/-- The cohomology of a derived localization is the localization of cohomology. -/
noncomputable def homologyLocalizationIso (T : Submonoid R)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (Localization T))] (i : ℤ) :
    (homologyFunctor _ i).obj ((derivedExtendScalars (algebraMap R (Localization T))).obj K) ≅
      ModuleCat.of (Localization T) (LocalizedModule T ((homologyFunctor (ModuleCat R) i).obj K)) :=
  (derivedExtendScalarsCompHomologyFunctorIso (algebraMap R (Localization T)) i).app K ≪≫
    ModuleCat.extendScalarsLocalizationIso _ T

/-- Cohomology vanishes if it does so after derived localization at every maximal ideal. -/
theorem isZero_homology_of_localization_maximal (i : ℤ)
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      letI := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
      IsZero ((homologyFunctor _ i).obj
        ((derivedExtendScalars (algebraMap R (Localization.AtPrime I))).obj K))) :
    IsZero ((homologyFunctor _ i).obj K) := by
  let M := (homologyFunctor (ModuleCat R) i).obj K
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply Module.subsingleton_of_localization_maximal (R := R)
    (fun I _ ↦ LocalizedModule I.primeCompl M)
    (fun I _ ↦ LocalizedModule.mkLinearMap I.primeCompl M)
  intro I hI
  let := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((h I).of_iso (K.homologyLocalizationIso I.primeCompl i).symm)

/-- Torsion-freeness of cohomology may also be checked at maximal ideals. -/
theorem isTorsionFree_homology_of_localization_maximal (i : ℤ)
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      letI := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
      Module.IsTorsionFree (Localization.AtPrime I)
        ((homologyFunctor (ModuleCat (Localization.AtPrime I)) i).obj
          ((derivedExtendScalars (algebraMap R (Localization.AtPrime I))).obj K))) :
    Module.IsTorsionFree R ((homologyFunctor (ModuleCat R) i).obj K) := by
  apply Module.IsTorsionFree.of_localization_maximal
  intro I hI
  let := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
  have := h I
  let e := (K.homologyLocalizationIso I.primeCompl i).symm.toLinearEquiv
  exact e.injective.moduleIsTorsionFree _ (map_smul e)

end DerivedCategory
