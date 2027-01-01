/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.FinitePresentation
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.FinitePresentation
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic

/-! # Uniform vanishing and base change on the projective line

The bound depends only on the sheaf over the original ring. No flatness
of the change of coefficients is needed.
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

/-- All sufficiently high twists of a vector bundle have finite projective
global sections compatible with arbitrary base change. First cohomology
of each such twist vanishes both before and after base change. -/
theorem eventually_finite_projective_cohomology_zero_and_baseChange
    (E : FiniteLocallyFreeSheaf P) :
    ∀ᶠ n : ℤ in atTop,
      let M := (E.obj ⊗ 𝒪(n) : (P).Modules)
      Module.Finite R (Cohomology M 0) ∧ Module.Projective R (Cohomology M 0) ∧
        Subsingleton (Cohomology M 1) ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
          Function.Bijective (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
            M 0) ∧
          Subsingleton (Cohomology
            ((Scheme.Modules.pullback (baseChangeProjection R S)).obj M) 1) := by
  obtain ⟨n₀, hn₀⟩ := exists_subsingleton_cohomology_one_tensor_twistingSheaf R E.obj
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨hf, hp, hb⟩ :=
    finite_projective_cohomology_zero_and_baseChange_of_subsingleton_cohomology_one R
      ⟨_, isFiniteLocallyFree_tensor_twistingSheaf R E.property n⟩ (hn₀ n hn)
  exact ⟨hf, hp, hn₀ n hn, hb⟩

end TauCeti.AlgebraicGeometry.projectiveLine
