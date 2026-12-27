/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import QPainleve.RingTheory.Pure.Algebra
import TauCeti.LinearAlgebra.TensorProduct.Divisible

/-!
# Scalar actions of faithfully flat modules

Tensoring with a faithfully flat module detects equality of scalars and
invertibility of a scalar, even for algebras whose elements need not commute.
-/

public section

open scoped TensorProduct
open LinearMap

namespace Module.FaithfullyFlat

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R M]

/-- Scalars act faithfully on any faithfully flat module. -/
instance faithfulSMul_of_module : FaithfulSMul R M where
  eq_of_smul_eq_smul {r s} h := by
    have hz : (r - s) • (LinearMap.id : R →ₗ[R] R) = 0 := by
      rw [zero_iff_lTensor_zero R M, lTensor_smul, lTensor_id]
      apply LinearMap.ext
      intro x
      apply (TensorProduct.rid R M).injective
      rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, sub_smul, h, sub_self,
        LinearMap.zero_apply, map_zero]
    simpa [sub_eq_zero] using congrArg (fun f : R →ₗ[R] R ↦ f 1) hz

/-- A scalar acts surjectively on a faithfully flat module precisely when it is a unit. -/
theorem surjective_smul_iff_isUnit {r : R} :
    Function.Surjective (fun x : M ↦ r • x) ↔ IsUnit r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_bijective.surjective⟩
  have hs : Function.Surjective (r • (LinearMap.id : R →ₗ[R] R)) := by
    rw [← lTensor_surjective_iff_surjective R M, lTensor_smul, lTensor_id]
    exact TensorProduct.surjective_smul_of_surjective_left (N := R) h
  obtain ⟨x, hx⟩ := hs 1
  exact isUnit_of_dvd_one ⟨x, hx.symm⟩

/-- For an algebra the scalar action is supplied by `Algebra` directly.
Expose the module instance along that path for typeclass inference. -/
instance faithfulSMul_of_algebra (A : Type*) [Ring A] [Algebra R A] [Module.FaithfullyFlat R A] :
    FaithfulSMul R A :=
  faithfulSMul_of_module R A

/-- Faithfully flat algebras have pure structure map even if the target ring
is noncommutative. -/
theorem isPure_linearMap (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [Module.FaithfullyFlat R A] : (Algebra.linearMap R A).IsPure := by
  rw [LinearMap.isPure_iff]
  intro P _ _
  rw [LinearMap.lTensor_inj_iff_rTensor_inj, ← TensorProduct.injective_mk_one_iff]
  exact (injective_iff_map_eq_zero _).mpr fun x hx ↦
    (Module.FaithfullyFlat.one_tmul_eq_zero_iff R P (A := A) x).mp hx

/-- The structure map of a faithfully flat algebra reflects units, including
when the algebra is noncommutative. -/
instance isLocalHom_algebraMap (A : Type*) [Ring A] [Algebra R A] [Module.FaithfullyFlat R A] :
    IsLocalHom (algebraMap R A) where
  map_nonunit r h := by
    apply (surjective_smul_iff_isUnit R A).mp
    simpa only [Algebra.smul_def] using (IsUnit.isUnit_iff_mulLeft_bijective.mp h).surjective

end Module.FaithfullyFlat
