/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Reduced monoid algebras over a reduced ring

Reduction modulo each prime of the coefficient ring detects the coefficients of a nilpotent.
-/

public section

namespace MonoidAlgebra

/-- A monoid algebra with unique products over a reduced ring is reduced. -/
@[to_additive (dont_translate := R)
/-- An additive monoid algebra with unique sums over a reduced ring is reduced. -/]
instance isReduced_of_uniqueProds {R M : Type*} [CommRing R] [IsReduced R]
    [Monoid M] [UniqueProds M] : IsReduced (MonoidAlgebra R M) := by
  constructor
  intro a ha
  ext m
  apply IsNilpotent.eq_zero
  apply nilpotent_iff_mem_prime.mpr
  intro p hp
  let f := mapRingHom M (Ideal.Quotient.mk p)
  have he := (ha.map f).eq_zero
  simpa [f, Ideal.Quotient.eq_zero_iff_mem] using congrArg (fun x ↦ coeff x m) he

end MonoidAlgebra
