/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
public import Mathlib.RingTheory.OrzechProperty

/-! # Surjectivity through subquotients and the Orzech property -/

public section

namespace Submodule

/-- If an endomorphism maps P onto itself and preserves Q inside P,
surjectivity descends to Q whenever P/Q is finite over an Orzech ring. -/
theorem map_eq_self_of_finite_subquotient {R M : Type*} [Ring R] [OrzechProperty R]
    [AddCommGroup M] [Module R M] {T : Module.End R M} {P Q : Submodule R M}
    [Module.Finite R (P.Subquotient Q)] (hle : Q ≤ P) (hQ : Q ≤ Q.comap T)
    (hP : P.map T = P) : Q.map T = Q :=
  map_eq_of_injective_of_surjective_subquotient
    OrzechProperty.injective_of_surjective_endomorphism hQ hP hle

end Submodule
