/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Vanishing
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalGeneration
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation

/-! # Finite presentation of the sections of high twists

A fixed presentation suffices for all high twists. Applying the same
construction to its kernel gives finite generation of the relations,
even when the base ring is non-Noetherian.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Filter

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

local instance tensorRightTwistingSheafIsEquivalence (n : ℤ) :
    (tensorRight (𝒪(n))).IsEquivalence := by
  let L : InvertibleSheaf P := ⟨𝒪(n), inferInstance⟩
  change (tensorRight L.obj).IsEquivalence
  infer_instance

/-- An epimorphism with quasi-coherent kernel of finite type is
surjective on global sections after every sufficiently high twist. -/
theorem eventually_surjective_cohomologyMapBaseLinear_zero_of_epi
    {M N : (P).Modules} (p : M ⟶ N) [Epi p] [(kernel p).IsQuasicoherent]
    [(kernel p).IsFiniteType] :
    ∀ᶠ n : ℤ in atTop, Function.Surjective (cohomologyMapBaseLinear R P (p ▷ 𝒪(n)) 0) := by
  obtain ⟨n₀, hn₀⟩ := exists_subsingleton_cohomology_one_tensor_twistingSheaf R (kernel p)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have ht := (TauCeti.kernelSequence_shortExact p).map_of_exact (tensorRight (𝒪(n)))
  rw [coe_cohomologyMapBaseLinear]
  exact cohomologyMap_surjective ht 0 1 rfl (hn₀ n hn)

/-- A fixed presentation of a finitely presented sheaf by a sum of
twists induces a surjection on sections after all sufficiently high twists. -/
theorem exists_epi_eventually_surjective_cohomologyMapBaseLinear_zero
    (M : (P).Modules) [M.IsFinitePresentation] :
    ∃ (I : Type u) (_ : Finite I) (a : ℤ)
      (p : ((SheafOfModules.free I : (P).Modules) ⊗ 𝒪(a) : (P).Modules) ⟶ M),
      Epi p ∧
        ∀ᶠ n : ℤ in atTop, Function.Surjective (cohomologyMapBaseLinear R P (p ▷ 𝒪(n)) 0) := by
  have := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  obtain ⟨r, I, _, p, _⟩ := (Proj.eventually_exists_epi_free_tensor_twistingSheaf
    (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) M).exists
  have hL := isFiniteLocallyFree_tensor_twistingSheaf R (isFiniteLocallyFree_free P I) (-r)
  have := ((isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType _).mp hL).2
  have := isFiniteType_kernel_of_epi p
  exact ⟨I, inferInstance, -r, p, inferInstance,
    eventually_surjective_cohomologyMapBaseLinear_zero_of_epi R p⟩

/-- High twists of a finitely presented sheaf have finitely generated sections. -/
theorem eventually_finite_cohomology_zero_tensor_twistingSheaf
    (M : (P).Modules) [M.IsFinitePresentation] :
    ∀ᶠ n : ℤ in atTop, Module.Finite R (Cohomology (M ⊗ 𝒪(n)) 0) := by
  obtain ⟨I, _, a, p, _, h⟩ := exists_epi_eventually_surjective_cohomologyMapBaseLinear_zero R M
  filter_upwards [h] with n hn
  obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_free_tensor_twistingSheaf_tensor R I a n 0
  have := Module.Finite.equiv e.symm
  exact Module.Finite.of_surjective _ hn

/-- High twists of a vector bundle have finitely presented sections. -/
theorem eventually_finitePresentation_cohomology_zero_tensor_twistingSheaf
    (E : FiniteLocallyFreeSheaf P) :
    ∀ᶠ n : ℤ in atTop, Module.FinitePresentation R (Cohomology (E.obj ⊗ 𝒪(n)) 0) := by
  obtain ⟨I, _, a, p, _, h⟩ := exists_epi_eventually_surjective_cohomologyMapBaseLinear_zero R E.obj
  have hk : isFiniteLocallyFree P (kernel p) :=
    (TauCeti.kernelSequence_shortExact p).isFiniteLocallyFree_X₁
      (isFiniteLocallyFree_tensor_twistingSheaf R (isFiniteLocallyFree_free P I) a) E.property
  have := hk.2
  filter_upwards [h, eventually_finite_cohomology_zero_tensor_twistingSheaf R (kernel p)]
    with n hn hK
  obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_free_tensor_twistingSheaf_tensor R I a n 0
  have := Module.finitePresentation_of_projective R (Cohomology (𝒪(a + n)) 0)
  have := Module.FinitePresentation.of_equiv e.symm
  have hs := (TauCeti.kernelSequence_shortExact p).map_of_exact (tensorRight (𝒪(n)))
  apply Module.finitePresentation_of_surjective _ hn
  have hex : Function.Exact (cohomologyMapBaseLinear R P (kernel.ι p ▷ 𝒪(n)) 0)
      (cohomologyMapBaseLinear R P (p ▷ 𝒪(n)) 0) :=
    exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear R P hs 0
  rw [hex.linearMap_ker_eq]
  exact Submodule.fg_range _

end TauCeti.AlgebraicGeometry.projectiveLine
