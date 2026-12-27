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

variable {B : Type*} [Semiring B] [Algebra k B]

/-- Pull a Frobenius functional back through an algebra isomorphism. -/
theorem IsFrobeniusFunctional.comp_algEquiv {φ : B →ₗ[k] k} (h : φ.IsFrobeniusFunctional)
    (e : A ≃ₐ[k] B) : (φ.comp e.toLinearMap).IsFrobeniusFunctional := by
  have he : (mul k A).compr₂ (φ.comp e.toLinearMap) =
      BilinForm.congr e.symm.toLinearEquiv ((mul k B).compr₂ φ) := by
    ext x y
    simp
  rw [isFrobeniusFunctional_iff_nondegenerate_mul] at h
  rw [isFrobeniusFunctional_iff_nondegenerate_mul, he]
  exact BilinForm.Nondegenerate.congr e.symm.toLinearEquiv h

end LinearMap
