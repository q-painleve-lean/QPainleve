/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.FiniteProjectiveDimension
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

universe u v w

open TensorProduct TauCeti.Huber

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable [HasDerivedCategory.{v} X.Modules]

/-- At a regular point of an affine chart with coherent coordinate ring, a bounded
complex with finitely presented cohomology becomes perfect on a principal neighbourhood.
The same open works for all the finitely many nonzero cohomology modules. -/
theorem exists_isPerfect_derivedRestrict_of_isRegularLocalRing
    {K : DerivedCategory X.Modules} (hK : DCohBounded X K)
    {U : X.Opens} (hU : IsAffineOpen U) [TauCeti.IsCoherentRing Γ(X, U)]
    {x : X} (hx : x ∈ U) [IsRegularLocalRing (X.presheaf.stalk x)] :
    ∃ s : Γ(X, U), x ∈ X.basicOpen s ∧
      ∀ [HasDerivedCategory.{w} (Spec Γ(X, X.basicOpen s)).Modules],
      letI := (hU.basicOpen s).isOpenImmersion_fromSpec
      isPerfect (Spec Γ(X, X.basicOpen s))
        ((hU.basicOpen s).fromSpec.derivedRestrict.obj K) := by
  obtain ⟨hcoh, ⟨a, ha⟩, b, hb⟩ := DCohBounded.mem_iff.mp hK
  let M (i : ℤ) := (homologyFunctor X.Modules i).obj K
  have hM (i : ℤ) : (M i).IsFinitePresentation := DCoh.mem_iff.mp hcoh i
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
  have ho : IsOpen W := isOpen_biInter_finset fun i _ ↦
    TauCeti.Module.isOpen_fpdLocus n (IsPseudoCoherentOver.of_isCoherentRing.mono le_top)
  have hp : p ∈ W := by
    refine Set.mem_iInter₂.mpr fun i _ ↦ ?_
    have := Module.finitePresentation_of_finite S (S ⊗[Γ(X, U)] Γ(M i, U))
    exact (TauCeti.Module.mem_fpdLocus_iff p n).mpr
      (TauCeti.Module.IsFPD.of_globalDimension_le hd (S ⊗[Γ(X, U)] Γ(M i, U)))
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp ho
  have hV := hU.basicOpen s
  have : IsLocalization.Away s Γ(X, X.basicOpen s) := hU.isLocalization_basicOpen s
  have : TauCeti.IsCoherentRing Γ(X, X.basicOpen s) :=
    TauCeti.IsCoherentRing.of_isLocalization (Submonoid.powers s)
  refine ⟨s, (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ s).mpr hps, ?_⟩
  intro _
  have := hV.isOpenImmersion_fromSpec
  let P := (isPerfect _).inverseImage hV.fromSpec.derivedRestrict
  refine P.prop_of_bounded_of_homology (X := K) (DCohBounded.mem_iff.mp hK).2 fun i ↦ ?_
  by_cases hi : i ∈ Finset.Icc a b
  · have := isQuasicoherent_of_isFinitePresentation (M i)
    have := (M i).finitePresentation_sections_of_isAffineOpen _ hV
    exact isPerfect_derivedRestrict_single_of_isFPD hV
      ((isFPD_sections_basicOpen_iff (M i) hU.isCompact hU.isQuasiSeparated s n
        (IsPseudoCoherentOver.of_isCoherentRing.mono le_top)).mpr fun _ hz ↦
        Set.mem_iInter₂.mp (hs hz) i hi) i
  · have hz : IsZero (M i) := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      exact hi.elim (fun h ↦ isZero_of_isGE K a i h) (fun h ↦ isZero_of_isLE K b i h)
    exact P.prop_of_isZero ((singleFunctor _ i).map_isZero hz)

end AlgebraicGeometry.Scheme.Modules
