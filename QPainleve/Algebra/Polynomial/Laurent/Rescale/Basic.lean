/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-! # Inverse homomorphisms for semilinear maps over Laurent rescalings -/

public section

namespace LaurentPolynomial

variable {R : Type*} [CommSemiring R]

-- Use the algebra equivalences directly so that the scalar homomorphisms
-- in the computation lemmas are already in simp normal form.
instance (c : Rˣ) : RingHomInvPair (rescaleEquiv c : R[T;T⁻¹] →+* R[T;T⁻¹])
    ((rescaleEquiv c).symm : R[T;T⁻¹] →+* R[T;T⁻¹]) :=
  RingHomInvPair.of_ringEquiv (rescaleEquiv c).toRingEquiv

instance (c : Rˣ) : RingHomInvPair ((rescaleEquiv c).symm : R[T;T⁻¹] →+* R[T;T⁻¹])
    (rescaleEquiv c : R[T;T⁻¹] →+* R[T;T⁻¹]) :=
  RingHomInvPair.of_ringEquiv_symm (rescaleEquiv c).toRingEquiv

end LaurentPolynomial
