/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction.Pointwise
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Laurent submodules as submodules stable under the variable in both directions -/

public section

open LaurentPolynomial TauCeti
open scoped Pointwise

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]


/-- A Laurent submodule is carried onto itself by its coordinate. -/
@[simp] theorem map_lsmul_T_restrictScalars (P : Submodule R[T;T⁻¹] M) (i : ℤ) :
    (P.restrictScalars R).map (Algebra.lsmul R R M (T i : R[T;T⁻¹])) = P.restrictScalars R := by
  ext x
  change x ∈ (T i : R[T;T⁻¹]) • P ↔ x ∈ P
  rw [smul_eq_self_of_isUnit (isUnit_T i)]

variable {P : Submodule R M} (h : P.map (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) = P)

include h in
/-- Surjectivity on a submodule for the single variable implies stability
under arbitrary Laurent polynomials. -/
theorem laurentPolynomial_smul_mem_of_map_eq {x : M} (hx : x ∈ P) (a : R[T;T⁻¹]) :
    a • x ∈ P := by
  have hs : genericUnit R ∈ MulAction.stabilizer R[T;T⁻¹]ˣ (P : Set M) := by
    rw [MulAction.mem_stabilizer_iff, Units.smul_def, genericUnit_val]
    exact congrArg SetLike.coe h
  let f := (Algebra.lsmul R R M (A := R[T;T⁻¹])).toLinearMap.flip x
  suffices P.comap f = ⊤ from show a ∈ P.comap f by rw [this]; exact mem_top
  rw [eq_top_iff_forall_basis_mem (AddMonoidAlgebra.basis ℤ R)]
  intro n
  change (T n : R[T;T⁻¹]) • x ∈ P
  rw [← genericUnit_zpow_val]
  exact (MulAction.mem_stabilizer_iff.mp
    (Subgroup.zpow_mem _ hs n)).le (Set.smul_mem_smul_set hx)

/-- The unique Laurent submodule with the prescribed underlying
coefficient submodule, given stability in both directions. -/
def laurentOfMapEq : Submodule R[T;T⁻¹] M :=
  { P.toAddSubmonoid with
    smul_mem' := fun a _ hx ↦ laurentPolynomial_smul_mem_of_map_eq h hx a }

@[simp] theorem restrictScalars_laurentOfMapEq :
    (laurentOfMapEq h).restrictScalars R = P := by rfl

@[simp] theorem mem_laurentOfMapEq {x : M} : x ∈ laurentOfMapEq h ↔ x ∈ P := by rfl

@[simp] theorem laurentOfMapEq_restrictScalars (U : Submodule R[T;T⁻¹] M) :
    laurentOfMapEq (map_lsmul_T_restrictScalars U 1) = U := by rfl

end Submodule
