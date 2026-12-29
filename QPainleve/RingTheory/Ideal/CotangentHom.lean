/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-! # Maps from an ideal into a module over the quotient -/

public noncomputable section

universe u v

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)
  (M : Type v) [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]

/-- An `R`-linear map into a module over the quotient kills products in the ideal,
so it descends uniquely to a quotient-linear map on the conormal module. -/
def cotangentHomEquiv : (I.Cotangent →ₗ[R ⧸ I] M) ≃ₗ[R] (I →ₗ[R] M) :=
  (LinearMap.extendScalarsOfSurjectiveEquiv
    (show Function.Surjective (algebraMap R (R ⧸ I)) from Quotient.mk_surjective)).symm.trans <|
    LinearEquiv.ofBijective (LinearMap.lcomp R M I.toCotangent) <| by
      refine ⟨LinearMap.lcomp_injective_of_surjective I.toCotangent
        I.toCotangent_surjective, ?_⟩
      intro f
      have hf (x y : I) : f (x * y) = 0 := by
        change f ((x : R) • y) = 0
        rw [map_smul]
        exact I.isTorsionBySet_of_isScalarTower M (x := _) (a := x)
      exact ⟨Cotangent.lift f hf, Cotangent.lift_comp_toCotangent f hf⟩

@[simp] theorem cotangentHomEquiv_apply (f : I.Cotangent →ₗ[R ⧸ I] M) (x : I) :
    I.cotangentHomEquiv M f x = f (I.toCotangent x) := by rfl

@[simp] theorem cotangentHomEquiv_symm_toCotangent (f : I →ₗ[R] M) (x : I) :
    (I.cotangentHomEquiv M).symm f (I.toCotangent x) = f x :=
  LinearMap.congr_fun ((I.cotangentHomEquiv M).apply_symm_apply f) x

end Ideal
