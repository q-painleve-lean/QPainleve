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

/-- If the lower inclusion is pure, tensor injectivity of the ambient inclusion descends. -/
theorem injective_lTensor_subtype_of_isPure_inclusion {P Q : Submodule R M} {h : Q ≤ P}
    (hi : (inclusion h).IsPure) {A : Type*} [AddCommGroup A] [Module R A]
    (hp : Function.Injective (P.subtype.lTensor A)) : Function.Injective (Q.subtype.lTensor A) := by
  rw [← subtype_comp_inclusion _ _ h, LinearMap.lTensor_comp]
  exact hp.comp (hi.lTensor_injective A)

end Submodule
