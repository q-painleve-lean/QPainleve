/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-! # The Laurent span of a coefficient submodule -/

public section

open scoped Pointwise
open LaurentPolynomial TauCeti

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]

/-- A coefficient submodule coincides with its Laurent span if and only if
the variable maps it onto itself. -/
theorem restrictScalars_span_laurent_eq_iff (P : Submodule R M) :
    (span R[T;T⁻¹] (P : Set M)).restrictScalars R = P ↔
      P.map (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) = P := by
  constructor
  · intro h
    let U := span R[T;T⁻¹] (P : Set M)
    rw [← h]
    refine le_antisymm (map_le_iff_le_comap.mpr fun x hx ↦ U.smul_mem _ hx) ?_
    intro x hx
    refine ⟨T (-1) • x, U.smul_mem _ hx, ?_⟩
    rw [Algebra.lsmul_apply, ← mul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
  intro h
  have ht : span R (Set.range (T : ℤ → R[T;T⁻¹])) = ⊤ :=
    (AddMonoidAlgebra.basis ℤ R).span_eq
  refine le_antisymm ?_ fun _ hx ↦ subset_span hx
  rw [← span_smul_of_span_eq_top ht, span_le]
  have hu : genericUnit R ∈ MulAction.stabilizer R[T;T⁻¹]ˣ (P : Set M) := by
    rw [MulAction.mem_stabilizer_iff]
    change (↑(genericUnit R) : R[T;T⁻¹]) • (P : Set M) = _
    rw [genericUnit_val]
    exact congrArg (fun Q : Submodule R M ↦ (Q : Set M)) h
  rintro _ ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩
  rw [← genericUnit_zpow_val]
  exact (MulAction.mem_stabilizer_iff.mp
    (Subgroup.zpow_mem _ hu n)).le (Set.smul_mem_smul_set hx)

end Submodule
