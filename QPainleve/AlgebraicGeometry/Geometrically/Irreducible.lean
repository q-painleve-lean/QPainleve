/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.MonoidAlgebra.BaseChange

/-!
# Geometric irreducibility of Laurent spectra

Base change of a Laurent polynomial ring to a field is again a Laurent polynomial ring.
-/

public section

open CategoryTheory TensorProduct TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

/-- The one-dimensional split torus has irreducible geometric fibers. -/
theorem geometricallyIrreducible_laurentSpec (k : Type u) [CommRing k] :
    GeometricallyIrreducible (Spec.algebraMap k (LaurentPolynomial k)) := by
  rw [geometricallyIrreducible_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let e : LaurentPolynomial k ⊗[k] K ≃+* LaurentPolynomial K :=
    (Algebra.TensorProduct.comm k (LaurentPolynomial k) K).toRingEquiv.trans
      (_root_.AddMonoidAlgebra.scalarTensorEquiv k K (M := ℤ)).toRingEquiv
  have h : IrreducibleSpace (PrimeSpectrum (LaurentPolynomial k ⊗[k] K)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv e).irreducibleSpace_iff.mpr inferInstance
  exact (pullbackSpecIso k (LaurentPolynomial k) K).inv.homeomorph.irreducibleSpace_iff.mp h

end AlgebraicGeometry
