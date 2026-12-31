/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Evaluation
public import QPainleve.LinearAlgebra.TensorProduct.Kernel.BaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Kernel rank bounds from geometric evaluation -/

public section

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If nonzero solutions over an algebraically closed extension evaluate
to isomorphisms, the original fibre kernel has dimension at most one. -/
theorem rank_ker_baseChange_le_one_of_bijective_apply (d : M →ₗ[R] N)
    (K : Type*) [Field K] [Algebra R K] {L : Type*} [Field L] [IsAlgClosed L]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    {E F : Type*} [AddCommGroup E] [Module L E] [FiniteDimensional L E] [Nontrivial E]
    [AddCommGroup F] [Module L F]
    {ev : ker (d.baseChange L) →ₗ[L] (E →ₗ[L] F)}
    (h : ∀ z, z ≠ 0 → Function.Bijective (ev z)) :
    Module.rank K (ker (d.baseChange K)) ≤ 1 := by
  have hr := (d.tensorKerEquivOfIsScalarTower K L).lift_rank_eq
  let : Module.Free K (ker (d.baseChange K)) :=
    Module.Free.of_divisionRing K (ker (d.baseChange K))
  rw [Module.rank_baseChange] at hr
  have hb := rank_le_one_of_bijective_apply (K := L) (V := ker (d.baseChange L)) ev h
  simpa using hr.le.trans (Cardinal.lift_le.mpr hb)

end LinearMap
