/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-! # The standard cover of polynomial projective space -/

public section

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard charts cover projective space even when the variables and the
coefficient ring belong to different universes. -/
theorem iSup_basicOpen_polynomial_eq_top (R : Type*) (I : Type*) [CommRing R] :
    ⨆ i : I, basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) = ⊤ :=
  iSup_basicOpen_eq_top _ MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X I R).le

end AlgebraicGeometry.Proj
