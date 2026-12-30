/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.RankLocus
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Localization
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.LocalRing
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.TExact
import QPainleve.Algebra.Homology.DerivedCategory.Homology.Bounds
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.RingTheory.Spectrum.Prime.Module

/-! # The single-degree locus in terms of ordinary cohomology -/

public section

open CategoryTheory CategoryTheory.Limits ModuleCat TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (K : DerivedCategory (ModuleCat.{u} R)) (hb : TStructure.t.minus K)
    (hK : ∀ i, Module.FinitePresentation R ((homologyFunctor (ModuleCat R) i).obj K))

include hb hK

/-- A fibre of dimension `r` in degree `n` and zero otherwise is equivalent
to freeness of rank `r` in that degree over the local ring. -/
theorem mem_singleDegreeHomologyRankLocus_iff_localization (p : PrimeSpectrum R)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (Localization.AtPrime p.asIdeal))]
    (n : ℤ) (r : ℕ) :
    p ∈ K.singleDegreeHomologyRankLocus n r ↔
      Nonempty ((singleFunctor _ n).obj
        (ModuleCat.of (Localization.AtPrime p.asIdeal) (Fin r → Localization.AtPrime p.asIdeal)) ≅
          (derivedExtendScalars (algebraMap R (Localization.AtPrime p.asIdeal))).obj K) := by
  let S := Localization.AtPrime p.asIdeal
  let f := algebraMap R S
  let L := (derivedExtendScalars f).obj K
  have hb' : TStructure.t.minus L := by
    obtain ⟨b, hb⟩ := hb
    exact ⟨b, (derivedExtendScalars f).isLE_obj TStructure.t TStructure.t K b⟩
  have hL (i : ℤ) : Module.FinitePresentation S ((homologyFunctor (ModuleCat S) i).obj L) := by
    have := hK i
    let e := (K.homologyLocalizationIso p.asIdeal.primeCompl i).symm.toLinearEquiv
    exact Module.FinitePresentation.of_equiv e
  have hp : PrimeSpectrum.comap f (IsLocalRing.closedPoint S) = p :=
    PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal S p.asIdeal)
  have e := L.mem_singleDegreeHomologyRankLocus_closedPoint_iff hb' hL n
    (ModuleCat.of S (Fin r → S))
  rw [show Module.finrank S (ModuleCat.of S (Fin r → S)) = r by
    exact (Module.finrank_pi S).trans (Fintype.card_fin r)] at e
  unfold L at e
  rw [singleDegreeHomologyRankLocus_derivedExtendScalars, Set.mem_preimage, hp] at e
  exact e

local notation "H" i:arg =>
  (CategoryTheory.Functor.obj (homologyFunctor (ModuleCat R) i) K : ModuleCat R)

/-- At each prime the derived rank condition means that ordinary
cohomology is supported in the indicated degree after localization,
and that the remaining module is free there with the indicated rank. -/
theorem mem_singleDegreeHomologyRankLocus_iff_mem_freeLocus (p : PrimeSpectrum R)
    (n : ℤ) (r : ℕ) :
    p ∈ K.singleDegreeHomologyRankLocus n r ↔
      (∀ i, i ≠ n → p ∉ Module.support R (H i)) ∧
        p ∈ Module.freeLocus R (H n) ∧ Module.rankAtStalk (H n) p = r := by
  let S := Localization.AtPrime p.asIdeal
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let L := (derivedExtendScalars (algebraMap R S)).obj K
  have he (i : ℤ) : IsZero ((homologyFunctor _ i).obj L) ↔ p ∉ Module.support R (H i) :=
    (K.homologyLocalizationIso p.asIdeal.primeCompl i).isZero_iff.trans
      (ModuleCat.isZero_iff_subsingleton.trans Module.notMem_support_iff.symm)
  let A := LocalizedModule p.asIdeal.primeCompl (H n)
  let e := K.homologyLocalizationIso p.asIdeal.primeCompl n
  have hr : Module.finrank S (Fin r → S) = r :=
    (Module.finrank_pi S).trans (Fintype.card_fin r)
  rw [mem_singleDegreeHomologyRankLocus_iff_localization K hb hK p n r]
  let M := ModuleCat.of S (Fin r → S)
  have hs := exists_iso_singleFunctor_iff (ObjectProperty.singleton M).isoClosure L n
  simp only [Iso.nonempty_iso_symm L, ← ObjectProperty.prop_map_iff,
    ObjectProperty.map_isoClosure] at hs
  rw [← ObjectProperty.isoClosure_strictMap, ObjectProperty.strictMap_singleton] at hs
  simp only [ObjectProperty.prop_isoClosure_iff,
    ObjectProperty.singleton_iff, exists_prop, exists_eq_left'] at hs
  rw [Iso.nonempty_iso_symm, hs]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun _ ↦ he i) ?_
  constructor
  · rintro ⟨i⟩
    let u : (Fin r → S) ≃ₗ[S] A := (i.symm ≪≫ e).toLinearEquiv
    exact ⟨Module.Free.of_equiv u, u.finrank_eq.symm.trans hr⟩
  · rintro ⟨hf, h⟩
    have := hK n
    have : Module.Free S A := hf
    let u := LinearEquiv.ofFinrankEq (R := S) A (Fin r → S) (h.trans hr.symm)
    exact ⟨e ≪≫ u.toModuleIso⟩

omit hb in
/-- For bounded complexes with finitely presented cohomology the single-degree
locus is open, including at points over singular local rings. -/
theorem isOpen_singleDegreeHomologyRankLocus_of_bounded
    (h : TStructure.t.bounded K) (n : ℤ) (r : ℕ) :
    IsOpen (K.singleDegreeHomologyRankLocus n r) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  let U := Module.freeLocus R (H n)
  have := hK n
  have ho : IsOpen {p : PrimeSpectrum R | p ∈ U ∧ Module.rankAtStalk (H n) p = r} := by
    have e : {p : PrimeSpectrum R | p ∈ U ∧ Module.rankAtStalk (H n) p = r} =
        Subtype.val '' {p : U | Module.rankAtStalk (H n) p.val = r} :=
      (Subtype.image_preimage_val U {p | Module.rankAtStalk (H n) p = r}).symm
    rw [e]
    exact Module.isOpen_freeLocus.isOpenMap_subtypeVal _
      (Module.isLocallyConstant_rankAtStalk_freeLocus.isOpen_fiber r)
  let s := Set.Icc a b \ {n}
  have hs : IsOpen (⋂ i ∈ s, (Module.support R (H i))ᶜ) := by
    refine ((Set.finite_Icc a b).sdiff).isOpen_biInter fun i _ ↦ ?_
    have := hK i
    exact Module.isClosed_support.isOpen_compl
  convert! hs.inter ho using 1
  ext p
  rw [mem_singleDegreeHomologyRankLocus_iff_mem_freeLocus K ⟨b, hb⟩ hK, Set.mem_inter_iff,
    Set.mem_iInter₂]
  refine and_congr_left' ⟨fun h i hi ↦ h i hi.2, fun h i hi ↦ ?_⟩
  by_cases hmem : i ∈ Set.Icc a b
  · exact h i ⟨hmem, hi⟩
  have hz := K.isZero_homologyFunctor_obj_of_notMem_Icc a b (i := i)
    (by simpa only [Finset.mem_Icc, Set.mem_Icc] using hmem)
  have := ModuleCat.isZero_iff_subsingleton.mp hz
  exact Module.notMem_support_iff.mpr inferInstance

end DerivedCategory
