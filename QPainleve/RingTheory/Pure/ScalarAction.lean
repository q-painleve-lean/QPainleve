/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular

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
  have hi : IsSMulRegular (A ⊗[R] P) a := h.rTensor_injective P
  let e := AlgebraTensorModule.cancelBaseChange R A A M P
  exact (e.isSMulRegular_congr a).mp (hi.lTensor M)
