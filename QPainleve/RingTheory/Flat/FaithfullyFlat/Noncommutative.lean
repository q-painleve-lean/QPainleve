/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Faithfully flat algebras with noncommutative target

The scalar inclusion for an endomorphism algebra must reflect units even
when endomorphisms do not commute. Tensor on the left with the algebra to
test injectivity and surjectivity of linear maps of modules over the base.
-/

public section

open scoped TensorProduct
open LinearMap

namespace Module.FaithfullyFlat

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [Module.FaithfullyFlat R A]

/-- A faithfully flat algebra over a commutative ring detects units of the base,
also when the algebra itself is noncommutative. -/
theorem isUnit_algebraMap_iff {r : R} : IsUnit (algebraMap R A r) ↔ IsUnit r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  have hs : Function.Surjective (r • (LinearMap.id : R →ₗ[R] R)) := by
    rw [← lTensor_surjective_iff_surjective R A, lTensor_smul, lTensor_id]
    intro x
    obtain ⟨u, hu⟩ := h
    obtain ⟨y, rfl⟩ := (TensorProduct.rid R A).symm.surjective x
    refine ⟨(TensorProduct.rid R A).symm ((u⁻¹).val * y), ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← map_smul, Algebra.smul_def, ← hu,
      ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨x, hx⟩ := hs 1
  exact isUnit_of_dvd_one ⟨x, hx.symm⟩

/-- Faithfully flat algebras have injective structure map, including the
noncommutative case. -/
theorem algebraMap_injective : Function.Injective (algebraMap R A) := by
  change Function.Injective (Algebra.linearMap R A)
  rw [← lTensor_injective_iff_injective R A]
  let g := (TensorProduct.rid R A).symm.toLinearMap.comp (TensorProduct.lift (LinearMap.mul R A))
  suffices hh : Function.LeftInverse g ((Algebra.linearMap R A).lTensor A) by
    exact hh.injective
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change (a * algebraMap R A b) ⊗ₜ[R] (1 : R) = a ⊗ₜ[R] b
    rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

end Module.FaithfullyFlat
