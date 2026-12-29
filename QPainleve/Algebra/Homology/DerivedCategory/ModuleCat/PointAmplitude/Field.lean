/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.RankLocus
public import TauCeti.Algebra.Homology.ModuleCat.TorAmplitude

/-! # Testing Tor amplitude on field extensions -/

public section

open CategoryTheory Limits TauCeti MonoidalCategory HomologicalComplex

universe u w

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (K : DerivedCategory (ModuleCat.{u} R)) {k : Type u} [Field k]

/-- Vanishing after derived tensor product with a field as an underlying
module is equivalent to rank zero in the derived fibre over that field. -/
theorem isZero_homology_derivedTensor_singleFunctor_iff_fieldHomologyRank_eq_zero
    (f : R →+* k) (i : ℤ) :
    IsZero ((homologyFunctor (ModuleCat R) i).obj (((derivedTensor (ModuleCat R)).obj K).obj
      ((singleFunctor (ModuleCat R) 0).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of k k))))) ↔
      K.fieldHomologyRank f i = 0 := by
  obtain ⟨P, _, ⟨e⟩⟩ := K.exists_isKFlat_Q_obj_iso
  let N := (ModuleCat.restrictScalars f).obj (ModuleCat.of k k)
  let L := (single (ModuleCat R) (.up ℤ) 0).obj N
  let T := derivedTensor (ModuleCat R)
  let t := (T.mapIso e.symm).app ((singleFunctor (ModuleCat R) 0).obj N) ≪≫
    (T.obj (Q.obj P)).mapIso ((singleFunctorIsoCompQ _ 0).app N) ≪≫
    P.derivedTensorKFlatLeftIso L ≪≫ Q.mapIso (β_ P L) ≪≫
    Q.mapIso ((complexBaseChangeCompRestrictScalarsIso f).app P).symm
  let j := (homologyFunctor _ i).mapIso t ≪≫ (homologyFunctorFactors _ i).app _ ≪≫
    ((((complexBaseChange f).obj P).sc i).mapHomologyIso (ModuleCat.restrictScalars f))
  rw [← fieldHomologyRank_eq_of_iso _ e, fieldHomologyRank_Q_obj, rank_zero_iff]
  have hr : IsZero ((ModuleCat.restrictScalars f).obj
      (((complexBaseChange f).obj P).homology i)) ↔
      Subsingleton (((complexBaseChange f).obj P).homology i) :=
    ModuleCat.isZero_iff_subsingleton (M := (ModuleCat.restrictScalars f).obj _)
  exact ⟨fun h ↦ hr.mp (h.of_iso j.symm), fun h ↦ (hr.mpr h).of_iso j⟩

/-- A complex of Tor amplitude `[a,b]` has vanishing derived fibres in every
degree outside this interval, over arbitrary field-valued points. -/
theorem fieldHomologyRank_eq_zero_of_torAmplitude {a b : ℤ}
    (h : torAmplitude (ModuleCat R) a b K) (f : R →+* k) (i : ℤ) (hi : i ∉ Set.Icc a b) :
    K.fieldHomologyRank f i = 0 := by
  apply (K.isZero_homology_derivedTensor_singleFunctor_iff_fieldHomologyRank_eq_zero f i).mp
  exact torAmplitude_iff.mp h _ i (by simp only [Set.mem_Icc] at hi; lia)

end DerivedCategory
