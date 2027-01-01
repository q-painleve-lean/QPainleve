/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic

/-! # Generic fibers of twists on the projective line -/

public section

open CategoryTheory AlgebraicGeometry Proj.twistingSheaf

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R] (n : ℤ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

open FiniteLocallyFreeSheaf

local notation "E" => (ObjectProperty.FullSubcategory.mk 𝒪(n)
  (Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance) : FiniteLocallyFreeSheaf P)

/-- On any nonempty open in a standard chart, the chart generator
determines a nonzero vector in the generic fiber. -/
theorem sectionsToGenericFiber_chartGenerator_ne_zero [IsDomain R] (i : Fin 2)
    {W : (projectiveLine R).Opens} [Nonempty W] (hW : W ≤ D(i)) :
    sectionsToGenericFiber E W (chartGenerator n _ (coord_mem R i) W hW) ≠ 0 := by
  apply (map_ne_zero_iff _ (sectionsToGenericFiber_injective E W)).mpr
  have he := (chartSectionsLinearEquiv n _ (coord_mem R i) W hW).map_ne_zero_iff.mpr
    (one_ne_zero : (1 : Γ(P, W)) ≠ 0)
  rwa [chartSectionsLinearEquiv_apply, one_smul] at he

end TauCeti.AlgebraicGeometry.projectiveLine
