/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Translation and separation of generalized eigenspaces over a ring -/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Subtracting a scalar translates the generalized eigenvalue by the same amount. -/
@[simp] theorem genEigenspace_sub_smul_id (A : End R M) (a b : R) (k : ℕ∞) :
    (A - a • 1).genEigenspace (b - a) k = A.genEigenspace b k := by
  ext x
  rw [mem_genEigenspace, mem_genEigenspace, sub_smul, sub_sub_eq_add_sub, sub_add_cancel]

open Polynomial in
/-- Generalized eigenspaces for eigenvalues differing by a unit are disjoint
without any torsion-freeness assumption on the module. -/
theorem disjoint_genEigenspace_of_isUnit_sub (A : End R M) {a b : R}
    (hu : IsUnit (a - b)) (k l : ℕ∞) :
    Disjoint (A.genEigenspace a k) (A.genEigenspace b l) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  obtain ⟨m, -, hm⟩ := mem_genEigenspace.mp hx
  obtain ⟨n, -, hn⟩ := mem_genEigenspace.mp hy
  have hd := disjoint_ker_aeval_of_isCoprime A
    ((isCoprime_X_sub_C_of_isUnit_sub hu).pow (m := m) (n := n))
  simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hd
  exact Submodule.disjoint_def.mp hd x hm hn

end Module.End
