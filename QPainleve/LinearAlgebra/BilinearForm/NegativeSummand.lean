/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.BilinearForm.Prod
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Projection away from a negative orthonormal summand

An isometry into a product with a negative orthonormal summand records the change
in the pairing under projection as a dot product. In a strictly ordered ring these coordinates
detect equality of squares.
-/

public section

namespace LinearMap.BilinForm.Isometry

variable {R M N ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Fintype ι]
  {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N}
  (f : B →bᵢ (C.prod (-(dotProductBilin R R : LinearMap.BilinForm R (ι → R)))))

/-- Forgetting a negative orthonormal summand adds the dot product of the
discarded coordinates to the pairing. -/
theorem apply_fst_prod_neg_dotProductBilin (x y : M) :
    C (f x).1 (f y).1 = B x y + (f x).2 ⬝ᵥ (f y).2 := by
  apply sub_eq_iff_eq_add.mp
  simpa only [LinearMap.BilinForm.prod_apply, LinearMap.neg_apply, dotProductBilin_apply_apply,
    sub_eq_add_neg] using f.map_app x y

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Forgetting a negative orthonormal summand preserves the square exactly
when all discarded coordinates vanish. -/
theorem apply_fst_prod_neg_dotProductBilin_eq_iff (x : M) :
    C (f x).1 (f x).1 = B x x ↔ (f x).2 = 0 := by
  rw [apply_fst_prod_neg_dotProductBilin, add_eq_left, dotProduct_self_eq_zero]

end LinearMap.BilinForm.Isometry
