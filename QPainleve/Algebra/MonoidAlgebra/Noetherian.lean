/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noetherian group algebras of finitely generated lattices
-/

public section

namespace AddMonoidAlgebra

/-- A finitely generated additive group has Noetherian group algebra over a Noetherian ring. -/
theorem isNoetherianRing_of_finite (k M : Type*) [CommRing k] [IsNoetherianRing k]
    [AddCommGroup M] [Module.Finite ℤ M] : IsNoetherianRing (AddMonoidAlgebra k M) := by
  let : IsAddFG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  exact Algebra.FiniteType.isNoetherianRing k _

end AddMonoidAlgebra
