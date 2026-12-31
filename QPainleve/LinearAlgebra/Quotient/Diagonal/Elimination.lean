/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Pi

/-!
# Eliminating two components of a simultaneous quotient

Eliminating two components restricts all remaining maps to the intersection
of the two submodules. Their targets are unchanged. The quotient by the sum
of the two submodules records the failure of simultaneous approximation.
-/

public noncomputable section

open LinearMap Module

universe u v

namespace Submodule

variable {ι : Type u} {R : Type*} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (P : ι → Submodule R M) {a b : ι} (hab : a ≠ b)

local notation "T" => {i : ι // ¬ (i = a ∨ i = b)}
local notation "G" => LinearMap.pi (fun i : T ↦ mkQ (P (Subtype.val i)))
local notation "D" => LinearMap.pi (fun i : ι ↦ mkQ (P i))
local notation "L" => P a ⊓ P b

include hab

/-- The kernel is finite exactly when the remaining system has finite
kernel on the intersection. -/
theorem finite_ker_pi_mkQ_iff_of_pair :
    Module.Finite R (ker (D)) ↔ Module.Finite R (ker ((G).comp (L).subtype)) := by
  rw [finite_ker_pi_iff_of_pair _ hab, ker_prod, ker_mkQ, ker_mkQ]

/-- Finiteness of the simultaneous cokernel can be checked separately for the
two selected components and for the remaining components on their intersection. -/
theorem finite_quotient_range_pi_mkQ_iff_of_pair [IsNoetherianRing R] :
    Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range (D)) ↔
      Module.Finite R (M ⧸ (P a ⊔ P b)) ∧
        Module.Finite R ((∀ i : T, M ⧸ P i.val) ⧸ LinearMap.range ((G).comp (L).subtype)) := by
  rw [finite_quotient_range_pi_iff_of_pair _ hab, ker_prod, ker_mkQ, ker_mkQ,
    Module.Finite.equiv_iff (cokernelProdMkQEquiv (P a) (P b))]

/-- Removing two rows subtracts the dimension of the obstruction to solving those
rows. The retained system acts on the intersection and still takes values in
the original quotient spaces. -/
theorem index_pi_mkQ_eq_index_comp_inf_sub [StrongRankCondition R] [HasRankNullity.{max u v} R]
    [hf : Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range (D))] :
    (D).index = ((G).comp (L).subtype).index - finrank R (M ⧸ (P a ⊔ P b)) := by
  rw [index_pi_eq_index_comp_ker_sub_of_pair _ hab, ker_prod, ker_mkQ, ker_mkQ,
    (cokernelProdMkQEquiv (P a) (P b)).finrank_eq]

end Submodule
