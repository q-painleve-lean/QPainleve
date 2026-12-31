/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-! # Kernels of pairs of maps and scalar extension in towers -/

public section

open scoped TensorProduct

namespace LinearMap

/-- Extending a pair of equations intersects the two extended kernels, even
for a non-flat change of scalars. -/
@[simp] theorem ker_baseChange_prod {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    (d : M →ₗ[R] N) (b : M →ₗ[R] P) (S : Type*) [Semiring S] [Algebra R S] :
    ker ((d.prod b).baseChange S) = ker (d.baseChange S) ⊓ ker (b.baseChange S) := by
  ext x
  rw [Submodule.mem_inf, mem_ker, mem_ker, mem_ker,
    ← (TensorProduct.prodRight R S S N P).injective.eq_iff, map_zero]
  simp [baseChange_eq_lTensor]

/-- A base-changed pair vanishes exactly when both base-changed maps vanish. -/
@[simp] theorem baseChange_prod_eq_zero_iff {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    (d : M →ₗ[R] N) (b : M →ₗ[R] P) {S : Type*} [Semiring S] [Algebra R S] (x : S ⊗[R] M) :
    (d.prod b).baseChange S x = 0 ↔ d.baseChange S x = 0 ∧ b.baseChange S x = 0 := by
  rw [← mem_ker, ker_baseChange_prod, Submodule.mem_inf, mem_ker, mem_ker]

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For a flat extension of the intermediate ring, extending the kernel to the top of a tower
gives the kernel of the directly extended map. -/
noncomputable def tensorKerEquivOfIsScalarTower (d : M →ₗ[R] N)
    (K L : Type*) [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.Flat K L] :
    L ⊗[K] ker (d.baseChange K) ≃ₗ[L] ker (d.baseChange L) := by
  refine (tensorKerEquiv L L (d.baseChange K)).trans (kerEquivOfComp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L M)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L N) ?_)
  change _ ∘ₗ ((d.baseChange K).baseChange L) = _
  rw [baseChange_baseChange, LinearEquiv.comp_symm_cancel_left]

/-- The kernel comparison agrees with cancellation on the ambient tensor product. -/
@[simp] theorem coe_tensorKerEquivOfIsScalarTower_apply (d : M →ₗ[R] N)
    {K L : Type*} [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.Flat K L]
    (x : L ⊗[K] ker (d.baseChange K)) :
    (d.tensorKerEquivOfIsScalarTower K L x : L ⊗[R] M) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L M
        ((ker (d.baseChange K)).subtype.lTensor L x) := by
  rw [tensorKerEquivOfIsScalarTower, LinearEquiv.trans_apply, coe_kerEquivOfComp_apply,
    tensorKerEquiv_apply, tensorKer_coe]

/-- The inverse kernel comparison undoes cancellation on the ambient tensor product. -/
@[simp] theorem lTensor_ker_subtype_tensorKerEquivOfIsScalarTower_symm (d : M →ₗ[R] N)
    {K L : Type*} [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.Flat K L]
    (z : ker (d.baseChange L)) :
    (ker (d.baseChange K)).subtype.lTensor L ((d.tensorKerEquivOfIsScalarTower K L).symm z) =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L M).symm z.val := by
  apply (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L M).injective
  rw [← coe_tensorKerEquivOfIsScalarTower_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end LinearMap
