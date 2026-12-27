/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Bijectivity under extension of scalars -/

public section

open scoped TensorProduct
open Function Module

namespace LinearMap

/-- Extending scalars through an intermediate algebra preserves precisely
the same bijectivity test as extending directly. -/
@[simp] theorem bijective_baseChange_baseChange_iff {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (S K : Type*) [CommSemiring S] [Semiring K]
    [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] :
    Bijective ((f.baseChange S).baseChange K) ↔ Bijective (f.baseChange K) := by
  refine (LinearEquiv.bijective_iff_of_comp_eq
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K M)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K N) ?_).symm
  rw [baseChange_baseChange, LinearEquiv.comp_symm_cancel_left]

variable {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

/-- Over a field, zero dimension of the extended cokernel detects surjectivity
of the extended map. Only the cokernel fiber needs to be finite. -/
theorem finrank_baseChange_coker_eq_zero_iff (K : Type*) [Field K] [Algebra R K]
    [Module.Finite K (K ⊗[R] (N ⧸ range f))] :
    finrank K (K ⊗[R] (N ⧸ range f)) = 0 ↔ Surjective (f.baseChange K) := by
  rw [finrank_zero_iff, (f.cokernelBaseChangeEquiv (S := K)).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, range_eq_top]

/-- Over any field, test acyclicity using just the dimensions of the two terms
and of the cokernel before base change. -/
theorem bijective_baseChange_field_iff (K : Type*) [Field K] [Algebra R K]
    [Module.Finite K (K ⊗[R] M)] [Module.Finite K (K ⊗[R] N)] :
    Bijective (f.baseChange K) ↔ finrank K (K ⊗[R] M) = finrank K (K ⊗[R] N) ∧
      finrank K (K ⊗[R] (N ⧸ range f)) = 0 := by
  have : Module.Finite K (K ⊗[R] (N ⧸ range f)) :=
    Module.Finite.equiv (f.cokernelBaseChangeEquiv (S := K)).symm
  rw [finrank_baseChange_coker_eq_zero_iff]
  exact ⟨fun h ↦ ⟨(LinearEquiv.ofBijective _ h).finrank_eq, h.2⟩,
    fun ⟨he, hs⟩ ↦ OrzechProperty.bijective_of_surjective_of_finrank_le _ hs he.le⟩

end LinearMap
