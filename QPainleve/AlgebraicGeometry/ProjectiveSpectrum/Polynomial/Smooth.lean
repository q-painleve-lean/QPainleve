/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth

/-!
# Smoothness of projective space

Polynomial projective `d`-space is smooth of relative dimension `d` over its coefficient ring.
This is Tau Ceti's `SymmetricAlgebra.smoothOfRelativeDimension_projToSpec` along the
isomorphism of the standard basis.
-/

public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Proj

universe u

variable (R : Type u) [CommRing R] (d : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R

/-- Polynomial projective `d`-space is smooth of relative dimension `d` over `R`. -/
instance smoothOfRelativeDimension_toSpecCoeff :
    SmoothOfRelativeDimension d (toSpecCoeff 𝒜) := by
  rw [← (Pi.basisFun R (Fin (d + 1))).polynomialProjIso_hom_over]
  have := TauCeti.SymmetricAlgebra.instSmoothOfRelativeDimensionProjToSpecFin R d
  rw [MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d)]
  exact this

end AlgebraicGeometry.Proj
