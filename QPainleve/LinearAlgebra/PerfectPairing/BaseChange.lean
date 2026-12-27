/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Base change of a multiplication pairing
-/

public section

open Module TensorProduct

namespace LinearMap

/-- Extending a multiplication pairing extends its defining functional. -/
@[simp] theorem baseChangePairing_mul_compr₂ {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (S : Type*) [CommSemiring S] [Algebra R S]
    (t : A →ₗ[R] R) :
    ((mul R A).compr₂ t).baseChangePairing S =
      (mul S (S ⊗[R] A)).compr₂ (Dual.baseChange S t) := by
  ext x y
  simp [Algebra.smul_def]

end LinearMap
