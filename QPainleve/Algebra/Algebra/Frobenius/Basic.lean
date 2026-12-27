/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Multiplication forms of Frobenius functionals
-/

public section

namespace LinearMap

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- A Frobenius functional is characterized by nondegeneracy of its multiplication form. -/
theorem isFrobeniusFunctional_iff_nondegenerate_mul (φ : A →ₗ[k] k) :
    φ.IsFrobeniusFunctional ↔ ((mul k A).compr₂ φ).Nondegenerate := by
  simp [isFrobeniusFunctional_iff, Nondegenerate, SeparatingLeft, SeparatingRight]

end LinearMap
