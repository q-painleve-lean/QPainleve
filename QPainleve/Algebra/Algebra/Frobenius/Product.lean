/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Algebra.Frobenius.Basic
import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# Frobenius functionals on finite products
-/

public section

open Module

namespace LinearMap

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]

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

/-- Summing a finite family of functionals gives a Frobenius functional on the
product exactly when each factor functional is Frobenius. -/
@[simp↓] theorem isFrobeniusFunctional_lsum_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : Type*) [CommSemiring k] (C : ι → Type*) [∀ i, Semiring (C i)]
    [∀ i, Algebra k (C i)] (f : ∀ i, C i →ₗ[k] k) :
    (lsum k C k f).IsFrobeniusFunctional ↔ ∀ i, (f i).IsFrobeniusFunctional := by
  have he : (mul k (∀ i, C i)).compr₂ (lsum k C k f) =
      BilinForm.pi fun i ↦ (mul k (C i)).compr₂ (f i) := by
    ext x y
    simp [LinearMap.sum_apply]
  simp only [isFrobeniusFunctional_iff_nondegenerate_mul, he, BilinForm.nondegenerate_pi_iff]

/-- Frobenius functionals exist on a finite product precisely when they
exist on each factor. -/
theorem exists_isFrobeniusFunctional_pi_iff {ι : Type*} [Finite ι] (k : Type*)
    [CommSemiring k] (C : ι → Type*) [∀ i, Semiring (C i)] [∀ i, Algebra k (C i)] :
    (∃ φ : ((i : ι) → C i) →ₗ[k] k, φ.IsFrobeniusFunctional) ↔
      ∀ i, ∃ φ : C i →ₗ[k] k, φ.IsFrobeniusFunctional := by
  classical
  let := Fintype.ofFinite ι
  rw [(lsum k C k).surjective.exists, Classical.skolem]
  exact exists_congr (isFrobeniusFunctional_lsum_iff k C)

end LinearMap
