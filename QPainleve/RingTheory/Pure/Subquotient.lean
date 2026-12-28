/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.Pure.Basic

/-! # Purity and flat subquotients -/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The inclusion of a submodule with flat quotient is pure. -/
theorem isPure_inclusion_of_flat_subquotient {P Q : Submodule R M} (h : Q ≤ P)
    [Module.Flat R (P.Subquotient Q)] : (inclusion h).IsPure := by
  have he : Function.Exact (inclusion h) (Q.comap P.subtype).mkQ := by
    rw [LinearMap.exact_iff, ker_mkQ, range_inclusion]
  exact LinearMap.isPure_of_exact_of_flat (inclusion_injective h) he (mkQ_surjective _)

/-- A pure ambient inclusion stays pure upon taking a submodule
with flat quotient. -/
theorem isPure_subtype_of_flat_subquotient {P Q : Submodule R M} (h : Q ≤ P)
    (hp : P.subtype.IsPure) [Module.Flat R (P.Subquotient Q)] : Q.subtype.IsPure := by
  exact hp.comp (isPure_inclusion_of_flat_subquotient h)

end Submodule
