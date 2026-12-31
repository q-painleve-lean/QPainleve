/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.Preserving
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import QPainleve.LinearAlgebra.Submodule.EndPreserving

/-! # Dimensions of subquotients invariant under a division algebra -/

public section

open Module

namespace Subalgebra

/-- The dimension of the acting division algebra over the ground field
divides the dimension of every invariant subquotient. -/
theorem finrank_dvd_finrank_subquotient {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Subalgebra K (Module.End K M)) (he : ∀ a : E, IsUnit a ∨ a = 0)
    {P Q : Submodule K M} (hp : E ≤ P.endPreserving K) (hq : E ≤ Q.endPreserving K) :
    finrank K E ∣ finrank K (P.Subquotient Q) := by
  cases subsingleton_or_nontrivial M with
  | inl h => simp [finrank_zero_of_subsingleton]
  | inr h =>
    let := DivisionRing.ofIsUnitOrEqZero he
    suffices ∀ U V : Submodule E M, finrank K E ∣
        finrank K ((U.restrictScalars K).Subquotient (V.restrictScalars K)) by
      rw [← Submodule.restrictScalars_ofEndPreserving hp,
        ← Submodule.restrictScalars_ofEndPreserving hq]
      exact this (P.ofEndPreserving hp) (Q.ofEndPreserving hq)
    intro U V
    let e : (U.restrictScalars K).Subquotient (V.restrictScalars K) ≃ₗ[K] U.Subquotient V :=
      Submodule.Quotient.restrictScalarsEquiv K (V.comap U.subtype)
    rw [e.finrank_eq]
    exact Module.finrank_dvd_finrank_right K E (U.Subquotient V)

end Subalgebra
