/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Module.LinearMap.Index

/-! # Kernel dimensions over a field in a tower -/

public section

open Module TensorProduct.AlgebraTensorModule

namespace LinearMap

/-- Extending scalars through a field to a nonzero commutative algebra
does not change the dimension of the kernel on that fibre. -/
theorem finrank_ker_baseChange_eq_of_tower {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (K A : Type*) [Field K] [CommRing A] [Nontrivial A]
    [Algebra R K] [Algebra R A] [Algebra K A] [IsScalarTower R K A] :
    finrank A (ker (f.baseChange A)) = finrank K (ker (f.baseChange K)) := by
  rw [← finrank_ker_baseChange A, baseChange_baseChange, LinearEquiv.ker_comp, ker_comp,
    Submodule.comap_equiv_eq_map_symm]
  exact ((cancelBaseChange R K A A M).symm.submoduleMap _).finrank_eq

end LinearMap
