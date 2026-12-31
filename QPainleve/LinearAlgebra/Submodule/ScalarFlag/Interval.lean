/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Submodule.Flag.Translate

/-! # Intervals between translates of scalar flags -/

public section

open scoped Pointwise

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}
    {T : Module.End R M} {c : Fin r → R} {d : Fin r → ℕ} {e : M ≃ₗ[R] M}
    {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (H : IsScalarFlag T c d (e • L) L C)

include H

/-- All intervals between a flag stage and a nonnegative parameter
translate of another stage are finite projective over the coefficients. -/
theorem finite_projective_subquotient_pow_smul (i j : Fin (r + 1)) (k : ℕ) :
    Module.Finite R ((C i).Subquotient (e ^ k • C j)) ∧
      Module.Projective R ((C i).Subquotient (e ^ k • C j)) :=
  Submodule.finite_projective_subquotient_pow_smul H.monotone H.finite H.projective
    H.first H.last (MulAction.injective e).injOn i j k

end Submodule.IsScalarFlag
