/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatBaseChange
public import QPainleve.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree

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
  ((algebraMap R (Localization T)).derivedExtendScalarsCompHomologyFunctorIso i).app K ≪≫
    ModuleCat.extendScalarsLocalizationIso _ T

@[simp] theorem homologyLocalizationIso_hom (T : Submonoid R)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (Localization T))] (i : ℤ) :
    (K.homologyLocalizationIso T i).hom =
      ((algebraMap R (Localization T)).derivedExtendScalarsCompHomologyFunctorIso i).hom.app K ≫
        (ModuleCat.extendScalarsLocalizationIso ((homologyFunctor _ i).obj K) T).hom := by
  rfl

@[simp] theorem homologyLocalizationIso_inv (T : Submonoid R)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (Localization T))] (i : ℤ) :
    (K.homologyLocalizationIso T i).inv =
      (ModuleCat.extendScalarsLocalizationIso ((homologyFunctor _ i).obj K) T).inv ≫
        ((algebraMap R (Localization T)).derivedExtendScalarsCompHomologyFunctorIso i).inv.app K :=
  by rfl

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
  let M := (homologyFunctor (ModuleCat R) i).obj K
  apply Module.IsTorsionFree.of_localization_maximal (R := R)
    (fun I _ ↦ LocalizedModule I.primeCompl M)
    (fun I _ ↦ LocalizedModule.mkLinearMap I.primeCompl M)
  intro I hI
  let := HasDerivedCategory.standard (ModuleCat.{u} (Localization.AtPrime I))
  have := h I
  let e := (K.homologyLocalizationIso I.primeCompl i).symm.toLinearEquiv
  have := IsLocalization.flat (Localization.AtPrime I) I.primeCompl
  have : Module.IsTorsionFree (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
    e.injective.moduleIsTorsionFree _ (map_smul e)
  exact Module.IsTorsionFree.trans (Localization.AtPrime I)

end DerivedCategory
