/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Scalar relations under a change of coefficient algebra -/

public section

open TensorProduct

namespace IsBaseChange

variable {R S A B M N : Type*} [CommSemiring R] [CommRing S] [Semiring A] [Ring B]
    [Algebra R S] [Algebra R A] [Algebra S B]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module B N] [IsScalarTower S B N]

/-- When scalar actions correspond under base change, subtracting a scalar on
the target gives a regular action precisely when the original operator has
no nonzero vector of that eigenvalue after extending coefficients. -/
theorem isSMulRegular_sub_iff_baseChange {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    {a : A} {b : B} (h : ∀ x, f (a • x) = b • f x) (s : S) :
    IsSMulRegular N (b - algebraMap S B s) ↔
      ∀ x : S ⊗[R] M, (Algebra.lsmul R R M a).baseChange S x = s • x → x = 0 := by
  let e := hf.equiv
  change Function.Injective (Algebra.lsmul S S N (b - algebraMap S B s)) ↔ _
  rw [injective_iff_map_eq_zero, e.surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [Algebra.lsmul_apply, sub_smul, sub_eq_zero, algebraMap_smul B s,
    ← map_smul e, ← hf.equiv_baseChange_lsmul h, e.injective.eq_iff, map_eq_zero_iff _ e.injective]

end IsBaseChange
