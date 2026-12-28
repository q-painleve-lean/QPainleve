/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic

/-! # Pure scalar actions on flat modules -/

public section

open TensorProduct

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- If multiplication by a scalar on an algebra is pure over the base, it
remains pure over the base on every flat module over the algebra. -/
theorem LinearMap.IsPure.lsmul_of_flat [Module.Flat A M] {a : A}
    (h : (Algebra.lsmul R R A a).IsPure) : (Algebra.lsmul R R M a).IsPure := by
  rw [LinearMap.isPure_iff]
  intro P _ _
  rw [LinearMap.lTensor_inj_iff_rTensor_inj]
  have hi : Function.Injective (LinearMap.lsmul A (A ⊗[R] P) a) := by
    intro x y he
    apply h.rTensor_injective P
    simpa only [LinearMap.lsmul_apply, AlgebraTensorModule.smul_eq_lsmul_rTensor] using he
  have hh := Module.Flat.lTensor_preserves_injective_linearMap (M := M) _ hi
  let e := AlgebraTensorModule.cancelBaseChange R A A M P
  have he (x : M ⊗[R] P) :
      e.symm ((Algebra.lsmul R R M a).rTensor P x) =
        (LinearMap.lsmul A (A ⊗[R] P) a).lTensor M (e.symm x) := by
    rw [← AlgebraTensorModule.smul_eq_lsmul_rTensor, map_smul]
    exact (LinearMap.congr_fun (LinearMap.lTensor_smul_action M (A ⊗[R] P) a)
      (e.symm x)).symm
  intro x y hxy
  apply e.symm.injective
  apply hh
  rw [← he, ← he, hxy]
