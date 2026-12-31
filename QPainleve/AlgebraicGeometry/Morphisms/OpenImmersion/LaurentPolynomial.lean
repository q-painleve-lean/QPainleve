/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! # The open immersion from Laurent polynomials to the affine line -/

public section

open scoped LaurentPolynomial

namespace AlgebraicGeometry

/-- Inverting the polynomial variable identifies the Laurent spectrum with
the principal open where the variable does not vanish. -/
instance (R : Type*) [CommRing R] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) R[T;T⁻¹]))) :=
  IsOpenImmersion.of_isLocalization Polynomial.X

end AlgebraicGeometry
