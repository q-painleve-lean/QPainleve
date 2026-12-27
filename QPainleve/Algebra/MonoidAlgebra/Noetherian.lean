/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.FiniteType

/-!
# Noetherian algebras of finitely generated commutative monoids
-/

public section

namespace AddMonoidAlgebra

/-- A finitely generated commutative monoid gives a Noetherian algebra over a Noetherian ring. -/
theorem isNoetherianRing_of_finite (k M : Type*) [CommRing k] [IsNoetherianRing k]
    [AddCommMonoid M] [IsAddFG M] : IsNoetherianRing (AddMonoidAlgebra k M) := by
  exact Algebra.FiniteType.isNoetherianRing k _

end AddMonoidAlgebra
