/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Algebra.Basic

/-!
# Comparing pointwise translates after restriction of scalars
-/

public section

open scoped Pointwise

namespace Submodule

variable {R S A M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] [Module S M] [SMul R S] [IsScalarTower R S M]

/-- Actions that agree pointwise give equal translates of a submodule after
restricting scalars, even when the two scalar monoids are different. -/
theorem smul_restrictScalars_eq_of_forall {α β : Type*} [Monoid α] [Monoid β]
    [DistribMulAction α M] [DistribMulAction β M] [SMulCommClass α R M] [SMulCommClass β S M]
    (x : α) (z : β) (h : ∀ m : M, x • m = z • m) (N : Submodule S M) :
    x • N.restrictScalars R = (z • N).restrictScalars R := by
  ext m
  simp only [mem_smul_pointwise_iff_exists, restrictScalars_mem, h]

section Algebra

variable {K : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [Module K M] [Module A M] [IsScalarTower K A M]

/-- Scalar units embedded into an algebra fix every submodule over the scalar ring. -/
@[simp]
theorem units_map_algebraMap_smul (u : Kˣ) (N : Submodule K M) :
    Units.map (algebraMap K A : K →* A) u • N = N := by
  have he := smul_restrictScalars_eq_of_forall (R := K)
    (Units.map (algebraMap K A : K →* A) u) (u : K)
    (fun m : M ↦ algebraMap_smul A (u : K) m) N
  rw [smul_eq_self_of_isUnit u.isUnit] at he
  exact he

end Algebra

end Submodule
