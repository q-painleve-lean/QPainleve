/-
Copyright (c) 2026 Yuma Mizuno. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuma Mizuno
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import QPainleve.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded

import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Graded base change of the Rees algebra to the center

The Rees symbol map is graded, and identifies the associated graded ring as the base change
of the Rees algebra along the quotient by the center ideal. The comparison uses Mathlib's
`Algebra.TensorProduct.quotIdealMapEquivQuotTensor` and Tau Ceti's
`Ideal.ReesQuotient.equivAssociatedGraded`.
-/

public section

namespace reesAlgebra

open scoped TensorProduct

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The degree-one Rees monomial of a center element maps to its class in degree one. -/
@[simp]
theorem toAssociatedGraded_monomialDegreeOne {a : R} (ha : a ∈ I) :
    toAssociatedGraded I (monomialDegreeOne ha) =
      Ideal.AssociatedGraded.mk I 1 ⟨a, by simpa only [pow_one] using ha⟩ := by
  have ha' : a ∈ I ^ 1 := by simpa only [pow_one] using ha
  have h : monomialDegreeOne ha = ⟨Polynomial.monomial 1 a, monomial_mem.mpr ha'⟩ :=
    Subtype.ext (coe_monomialDegreeOne ha)
  rw [h, toAssociatedGraded_monomial ha']

end reesAlgebra
