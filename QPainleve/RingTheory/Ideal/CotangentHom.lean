/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Ideal.Cotangent.ExtendScalars

/-! # Maps from an ideal into a module over the quotient -/

public noncomputable section

universe u v

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)
  (M : Type v) [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]

/-- An `R`-linear map into a module over the quotient kills products in the ideal,
so it descends uniquely to a quotient-linear map on the conormal module. -/
def cotangentHomEquiv : (I.Cotangent →ₗ[R ⧸ I] M) ≃ₗ[R] (I →ₗ[R] M) :=
  let e := I.isBaseChange_toCotangent.equiv
  ((e.symm.congrLeft M (R ⧸ I)).trans
    (LinearMap.liftBaseChangeEquiv (R ⧸ I)).symm).restrictScalars R

@[simp] theorem cotangentHomEquiv_apply (f : I.Cotangent →ₗ[R ⧸ I] M) (x : I) :
    I.cotangentHomEquiv M f x = f (I.toCotangent x) := by
  change f (I.isBaseChange_toCotangent.equiv (TensorProduct.tmul R 1 x)) = _
  rw [IsBaseChange.equiv_tmul, one_smul]

@[simp] theorem cotangentHomEquiv_symm_toCotangent (f : I →ₗ[R] M) (x : I) :
    (I.cotangentHomEquiv M).symm f (I.toCotangent x) = f x := by
  rw [← cotangentHomEquiv_apply, LinearEquiv.apply_symm_apply]

end Ideal
