/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.RankLocus
import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalarsComp
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Fibre ranks of a derived object -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

variable {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (K : DerivedCategory (ModuleCat.{u} R))

/-- Rank at a field-valued point, computed on derived scalar extension.
Use the standard localization on the target so no choice of derived category
for every field is part of the data. -/
def fieldHomologyRank {F : Type u} [Field F] (f : R →+* F) (i : ℤ) : Cardinal.{u} :=
  let := HasDerivedCategory.standard (ModuleCat.{u} F)
  Module.rank F ((homologyFunctor (ModuleCat.{u} F) i).obj ((derivedExtendScalars f).obj K))

theorem fieldHomologyRank_eq_of_iso {L : DerivedCategory (ModuleCat.{u} R)} (e : K ≅ L)
    {F : Type u} [Field F] (f : R →+* F) (i : ℤ) :
    K.fieldHomologyRank f i = L.fieldHomologyRank f i := by
  let := HasDerivedCategory.standard (ModuleCat.{u} F)
  exact ((homologyFunctor _ i).mapIso
    ((derivedExtendScalars f).mapIso e)).toLinearEquiv.rank_eq

/-- On a K-flat representative these ranks can be calculated termwise. -/
theorem fieldHomologyRank_Q_obj (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsKFlat]
    {F : Type u} [Field F] (f : R →+* F) (i : ℤ) :
    (Q.obj P).fieldHomologyRank f i =
      Module.rank F (((complexBaseChange f).obj P).homology i) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} F)
  exact ((homologyFunctor _ i).mapIso (derivedExtendScalarsKFlatIso f P) ≪≫
    (homologyFunctorFactors _ i).app _).toLinearEquiv.rank_eq

/-- The rank is independent of the localization chosen to compute the
derived category of the target. -/
theorem fieldHomologyRank_eq {F : Type u} [Field F] [HasDerivedCategory.{w'} (ModuleCat.{u} F)]
    (f : R →+* F) (i : ℤ) :
    K.fieldHomologyRank f i = Module.rank F
      ((homologyFunctor (ModuleCat.{u} F) i).obj ((derivedExtendScalars f).obj K)) := by
  obtain ⟨P, _, ⟨e⟩⟩ := K.exists_isKFlat_Q_obj_iso
  rw [← (Q.obj P).fieldHomologyRank_eq_of_iso e, fieldHomologyRank_Q_obj]
  exact ((homologyFunctor _ i).mapIso
    ((derivedExtendScalars f).mapIso e.symm ≪≫ derivedExtendScalarsKFlatIso f P) ≪≫
      (homologyFunctorFactors _ i).app _).toLinearEquiv.rank_eq.symm

/-- The locus where the derived fibre has dimension `r` in degree `j`
and vanishes in every other degree. -/
def singleDegreeHomologyRankLocus (j : ℤ) (r : ℕ) : Set (PrimeSpectrum R) :=
  {p | ∀ i, K.fieldHomologyRank (algebraMap R p.asIdeal.ResidueField) i =
    if i = j then (r : Cardinal) else 0}

theorem singleDegreeHomologyRankLocus_eq_of_iso {L : DerivedCategory (ModuleCat.{u} R)}
    (e : K ≅ L) (j : ℤ) (r : ℕ) :
    K.singleDegreeHomologyRankLocus j r = L.singleDegreeHomologyRankLocus j r := by
  simp only [singleDegreeHomologyRankLocus, K.fieldHomologyRank_eq_of_iso e]

theorem singleDegreeHomologyRankLocus_Q_obj
    (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsKFlat] (j : ℤ) (r : ℕ) :
    (Q.obj P).singleDegreeHomologyRankLocus j r = P.singleDegreeHomologyRankLocus j r := by
  ext p
  simp only [Set.mem_ofPred_eq, singleDegreeHomologyRankLocus, fieldHomologyRank_Q_obj,
    HomologicalComplex.mem_singleDegreeHomologyRankLocus_iff,
    HomologicalComplex.fiberHomologyRank_def, complexBaseChange]

/-- The rank in each degree depends only on the image prime of the field-valued point. -/
theorem fieldHomologyRank_eq_of_ker_eq
    {F G : Type u} [Field F] [Field G] (a : R →+* F) (b : R →+* G)
    (h : RingHom.ker a = RingHom.ker b) (i : ℤ) :
    K.fieldHomologyRank a i = K.fieldHomologyRank b i := by
  let p : PrimeSpectrum R := ⟨RingHom.ker a, RingHom.ker_isPrime a⟩
  obtain ⟨P, _, ⟨e⟩⟩ := K.exists_isKFlat_Q_obj_iso
  simp only [← (Q.obj P).fieldHomologyRank_eq_of_iso e, fieldHomologyRank_Q_obj]
  exact (P.rank_homology_extendScalars_eq_fiberHomologyRank a (p := p) rfl i).trans
    (P.rank_homology_extendScalars_eq_fiberHomologyRank b (p := p) h i).symm

/-- Any field over a point computes the same derived rank condition as
the residue field, even when the terms of a model need not be finite. -/
theorem mem_singleDegreeHomologyRankLocus_iff {F : Type u} [Field F] (f : R →+* F)
    {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f) (j : ℤ) (r : ℕ) :
    p ∈ K.singleDegreeHomologyRankLocus j r ↔
      ∀ i, K.fieldHomologyRank f i = if i = j then (r : Cardinal) else 0 := by
  have h := p.asIdeal.ker_algebraMap_residueField.trans hp
  simp only [singleDegreeHomologyRankLocus, Set.mem_ofPred_eq,
    K.fieldHomologyRank_eq_of_ker_eq _ f h]

/-- Over any field above a point, membership in the single-degree rank locus
is equivalent to a presentation by a given vector space of that dimension.
The complex need not be perfect. -/
theorem mem_singleDegreeHomologyRankLocus_iff_nonempty_iso {F : Type u} [Field F]
    [HasDerivedCategory.{w'} (ModuleCat.{u} F)] (f : R →+* F)
    {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f)
    (n : ℤ) (M : ModuleCat.{u} F) [Module.Finite F M] :
    p ∈ K.singleDegreeHomologyRankLocus n (Module.finrank F M) ↔
      Nonempty ((singleFunctor _ n).obj M ≅ (derivedExtendScalars f).obj K) := by
  rw [mem_singleDegreeHomologyRankLocus_iff K f hp]
  let L := (derivedExtendScalars f).obj K
  simp only [fieldHomologyRank_eq, Module.finrank_eq_rank]
  have hs := exists_iso_singleFunctor_iff (ObjectProperty.singleton M).isoClosure L n
  simp only [Iso.nonempty_iso_symm L, ← ObjectProperty.prop_map_iff,
    ObjectProperty.map_isoClosure] at hs
  rw [← ObjectProperty.isoClosure_strictMap, ObjectProperty.strictMap_singleton] at hs
  simp only [ObjectProperty.prop_isoClosure_iff,
    ObjectProperty.singleton_iff, exists_prop, exists_eq_left'] at hs
  rw [Iso.nonempty_iso_symm, hs]
  constructor
  · intro h
    let e := LinearEquiv.ofRankEq (R := F) ((homologyFunctor (ModuleCat F) n).obj L) M
      ((h n).trans (ite_eq_left rfl))
    exact ⟨fun i hi ↦ ModuleCat.isZero_iff_subsingleton.mpr
      (rank_zero_iff.mp ((h i).trans (ite_eq_right hi))), ⟨e.toModuleIso⟩⟩
  · rintro ⟨hz, ⟨e⟩⟩ i
    split_ifs with h
    · subst i
      exact e.toLinearEquiv.rank_eq
    · exact rank_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp (hz i h))

/-- Openness of the fixed-rank, single-degree condition on a perfect object. -/
theorem isOpen_singleDegreeHomologyRankLocus (hK : IsPerfect R K) (j : ℤ) (r : ℕ) :
    IsOpen (K.singleDegreeHomologyRankLocus j r) := by
  obtain ⟨P, a, b, _, _, hfin, hproj, ⟨e⟩⟩ := (isPerfect_iff K).mp hK
  have : P.IsKFlat :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P b fun _ ↦ inferInstance
  rw [← (Q.obj P).singleDegreeHomologyRankLocus_eq_of_iso e,
    singleDegreeHomologyRankLocus_Q_obj]
  exact P.isOpen_singleDegreeHomologyRankLocus a b hfin hproj j r

variable [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- A field-valued point of the new base gives the same rank as the
corresponding point of the old base. -/
theorem fieldHomologyRank_derivedExtendScalars (f : R →+* S) {F : Type u} [Field F]
    (g : S →+* F) (i : ℤ) :
    ((derivedExtendScalars f).obj K).fieldHomologyRank g i = K.fieldHomologyRank (g.comp f) i := by
  let := HasDerivedCategory.standard (ModuleCat.{u} F)
  exact ((homologyFunctor _ i).mapIso
    ((derivedExtendScalarsComp f g).symm.app K)).toLinearEquiv.rank_eq

/-- The rank locus pulls back along arbitrary changes of base ring. -/
theorem singleDegreeHomologyRankLocus_derivedExtendScalars (f : R →+* S) (j : ℤ) (r : ℕ) :
    ((derivedExtendScalars f).obj K).singleDegreeHomologyRankLocus j r =
      PrimeSpectrum.comap f ⁻¹' K.singleDegreeHomologyRankLocus j r := by
  ext p
  let g := algebraMap S p.asIdeal.ResidueField
  have hp : (PrimeSpectrum.comap f p).asIdeal = RingHom.ker (g.comp f) := by
    ext x
    simp [g, RingHom.mem_ker, PrimeSpectrum.comap_asIdeal]
  rw [Set.mem_preimage, K.mem_singleDegreeHomologyRankLocus_iff _ hp]
  simp only [singleDegreeHomologyRankLocus, Set.mem_ofPred_eq,
    fieldHomologyRank_derivedExtendScalars, g]

end DerivedCategory
