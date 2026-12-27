/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Transport of subquotients by a linear action

Moving both terms of a subquotient by a group action preserves the quotient up to
linear equivalence. Taking images in a scalar extension commutes with the action
of a linear automorphism.
-/

public noncomputable section

open scoped Pointwise

namespace Submodule

variable {R M G : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Group G] [DistribMulAction G M] [SMulCommClass G R M]

/-- Simultaneous transport identifies the subquotients `A / (A ∩ B)` and
`g A / (g A ∩ g B)`, with no containment assumption on the pair. -/
def smulSubquotientEquiv (g : G) (A B : Submodule R M) :
    (A ⧸ B.comap A.subtype) ≃ₗ[R]
      (g • A : Submodule R M) ⧸ (g • B).comap (g • A).subtype := by
  let e := DistribMulAction.toLinearEquiv R M g
  refine Quotient.equiv _ _ (e.submoduleMap A) ?_
  apply map_injective_of_injective (g • A : Submodule R M).injective_subtype
  rw [← map_comp]
  change ((B.comap A.subtype).map (e.toLinearMap.comp A.subtype)) = _
  rw [map_comp, map_comap_subtype, map_inf _ e.injective, map_comap_subtype]
  rfl

end Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S]

/-- The submodule image in an arbitrary scalar extension commutes with linear
automorphisms, with no flatness assumption. -/
theorem Submodule.baseChange_linearEquiv_smul (F : M ≃ₗ[R] M) (L : Submodule R M) :
    (F • L).baseChange S = F.baseChange R S M M • L.baseChange S := by
  rw [Submodule.pointwise_smul_def, Submodule.baseChange_map]
  rfl
