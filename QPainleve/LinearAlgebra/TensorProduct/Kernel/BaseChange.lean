/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-! # Kernels of pairs of maps and fibre dimensions after base change -/

public section

namespace LinearMap

/-- Extending a pair of equations intersects the two extended kernels, even
for a non-flat change of scalars. -/
theorem ker_baseChange_prod {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    (d : M →ₗ[R] N) (b : M →ₗ[R] P) (S : Type*) [Semiring S] [Algebra R S] :
    ker ((d.prod b).baseChange S) = ker (d.baseChange S) ⊓ ker (b.baseChange S) := by
  ext x
  rw [Submodule.mem_inf, mem_ker, mem_ker, mem_ker,
    ← (TensorProduct.prodRight R S S N P).injective.eq_iff, map_zero]
  simp [baseChange_eq_lTensor]

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- In a tower through a field, the kernel after direct base change has
the same finite rank as the kernel over the intermediate field. -/
theorem finrank_ker_baseChange_eq_of_isScalarTower (d : M →ₗ[R] N)
    (K L : Type*) [Field K] [CommRing L] [Nontrivial L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] :
    Module.finrank L (ker (d.baseChange L)) = Module.finrank K (ker (d.baseChange K)) := by
  rw [← finrank_ker_baseChange L (d.baseChange K)]
  symm
  refine (kerEquivOfComp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L M)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L N) ?_).finrank_eq
  rw [baseChange_baseChange, LinearEquiv.comp_symm_cancel_left]

end LinearMap
