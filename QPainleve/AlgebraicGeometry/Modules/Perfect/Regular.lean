/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.FiniteProjectiveDimension.Locus
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Single
public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation

/-! # Perfection near a regular point -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v

open TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- A uniform bound on the projective dimension locus over a principal open gives
the same bound on sections there. -/
theorem isFPD_sections_basicOpen_of_subset (M : X.Modules) [M.IsFinitePresentation]
    {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) {n : ℕ}
    (h : (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(X, U))) ⊆
      TauCeti.Module.fpdLocus Γ(X, U) Γ(M, U) n) :
    TauCeti.Module.IsFPD Γ(X, X.basicOpen s) Γ(M, X.basicOpen s) n := by
  have := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := IsLocallyNoetherian.component_noetherian ⟨_, hU.basicOpen s⟩
  have := M.finitePresentation_sections_of_isAffineOpen _ hU
  have := isQuasicoherent_of_isFinitePresentation M
  have : IsLocalization.Away s Γ(X, X.basicOpen s) := hU.isLocalization_basicOpen s
  have hb := (isLocalizedModule_iff_isBaseChange (Submonoid.powers s)
    Γ(X, X.basicOpen s) _).mp (M.isLocalizedModule_basicOpenRestrict hU s)
  exact ((TauCeti.Module.isFPD_away_iff _ Γ(X, X.basicOpen s) s n).mpr h).of_equiv hb.equiv

variable [HasDerivedCategory.{v} X.Modules]

/-- A bounded coherent complex is perfect on an affine neighbourhood of any regular
point. Only finitely many cohomology modules have to be considered, so their resolution
bounds at the point hold simultaneously on a single principal open of an affine chart. -/
theorem exists_isPerfect_derivedRestrict_of_isRegularLocalRing
    {K : DerivedCategory X.Modules} (hK : DCohBounded X K)
    (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] :
    ∃ (V : X.Opens) (hV : IsAffineOpen V), x ∈ V ∧
      letI := HasDerivedCategory.standard (Spec Γ(X, V)).Modules
      letI := hV.isOpenImmersion_fromSpec
      isPerfect (Spec Γ(X, V)) (hV.fromSpec.derivedRestrict.obj K) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨hcoh, ⟨a, ha⟩, b, hb⟩ := DCohBounded.mem_iff.mp hK
  let M (i : ℤ) := (homologyFunctor X.Modules i).obj K
  have hM (i : ℤ) : (M i).IsFinitePresentation := DCoh.mem_iff.mp hcoh i
  have := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hfin (i : ℤ) := (M i).finitePresentation_sections_of_isAffineOpen _ hU
  let p := hU.primeIdealOf ⟨x, hx⟩
  let S := Localization.AtPrime p.asIdeal
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have : IsRegularLocalRing S := .of_ringEquiv (IsLocalization.algEquiv p.asIdeal.primeCompl
    (X.presheaf.stalk x) S).toRingEquiv
  let n := (IsLocalRing.maximalIdeal S).spanFinrank
  have hd : TauCeti.globalDimension.{u} S ≤ n := by
    rw [TauCeti.IsRegularLocalRing.globalDimension_eq_ringKrullDim]
    exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge
  let D := fun i : ℤ ↦ TauCeti.Module.fpdLocus Γ(X, U) Γ(M i, U) n
  let W := ⋂ i ∈ Finset.Icc a b, D i
  have ho : IsOpen W := isOpen_biInter_finset fun i _ ↦ TauCeti.Module.isOpen_fpdLocus _ n
  have hp : p ∈ W := by
    refine Set.mem_iInter₂.mpr fun i _ ↦ ?_
    have := Module.finitePresentation_of_finite S (S ⊗[Γ(X, U)] Γ(M i, U))
    exact (TauCeti.Module.mem_fpdLocus_iff _ p n).mpr
      (TauCeti.Module.IsFPD.of_globalDimension_le hd (S ⊗[Γ(X, U)] Γ(M i, U)))
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp ho
  have hV := hU.basicOpen s
  refine ⟨_, hV, (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ s).mpr hps, ?_⟩
  let := HasDerivedCategory.standard (Spec Γ(X, X.basicOpen s)).Modules
  have := hV.isOpenImmersion_fromSpec
  let P := (isPerfect _).inverseImage hV.fromSpec.derivedRestrict
  refine P.prop_of_bounded_of_homology (X := K) (DCohBounded.mem_iff.mp hK).2 fun i ↦ ?_
  by_cases hi : i ∈ Finset.Icc a b
  · have := isQuasicoherent_of_isFinitePresentation (M i)
    exact isPerfect_derivedRestrict_single_of_isFPD hV (isFPD_sections_basicOpen_of_subset
      (M i) hU s (n := n) (fun _ hz ↦ Set.mem_iInter₂.mp (hs hz) i hi)) i
  · have hz : IsZero (M i) := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      exact hi.elim (fun h ↦ isZero_of_isGE K a i h) (fun h ↦ isZero_of_isLE K b i h)
    exact P.prop_of_isZero ((singleFunctor _ i).map_isZero hz)

end AlgebraicGeometry.Scheme.Modules
