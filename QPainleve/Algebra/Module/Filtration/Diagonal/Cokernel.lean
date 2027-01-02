/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Cokernel

/-! # Transition maps of principal-part obstructions -/

public noncomputable section

namespace Submodule

open LinearMap

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Transport between the cokernel of `filtrationDiagonal` and the cokernel of the
explicit product of quotient maps. -/
def filtrationDiagonalCokernelEquivCokernelPi (P : ι → ℤ → Submodule R M) (c : ι → ℤ) :
    ((∀ i, M ⧸ P i (c i)) ⧸ range (filtrationDiagonal P c)) ≃ₗ[R]
      ((∀ i, M ⧸ P i (c i)) ⧸ range (LinearMap.pi fun i ↦ (P i (c i)).mkQ)) :=
  Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (filtrationDiagonal_def P c))

@[simp] theorem filtrationDiagonalCokernelEquivCokernelPi_mk (P : ι → ℤ → Submodule R M)
    (c : ι → ℤ) (y : ∀ i, M ⧸ P i (c i)) :
    filtrationDiagonalCokernelEquivCokernelPi P c (Quotient.mk y) = Quotient.mk y :=
  quotEquivOfEq_mk _ _ _ y

@[simp] theorem filtrationDiagonalCokernelEquivCokernelPi_symm_mk (P : ι → ℤ → Submodule R M)
    (c : ι → ℤ) (y : ∀ i, M ⧸ P i (c i)) :
    (filtrationDiagonalCokernelEquivCokernelPi P c).symm (Quotient.mk y) = Quotient.mk y := by
  rw [LinearEquiv.symm_apply_eq, filtrationDiagonalCokernelEquivCokernelPi_mk]

variable {P : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (P i))
    {c l : ι → ℤ} (hl : l ≤ c)

local notation "e(" r ")" => filtrationDiagonalCokernelEquivCokernelPi P r

local notation "a(" r ")" => fun i ↦ P i (r i)

/-- Lowering bounds coarsens the principal parts of a simultaneous obstruction.
The additive form of `arrowCongr` works over noncommutative rings. -/
def filtrationDiagonalCokernelMap :
    ((∀ i, M ⧸ P i (c i)) ⧸ range (filtrationDiagonal P c)) →ₗ[R]
      ((∀ i, M ⧸ P i (l i)) ⧸ range (filtrationDiagonal P l)) :=
  LinearEquiv.arrowCongrAddEquiv (e(c)).symm (e(l)).symm
    (cokernelPiMap (A := a(c)) (B := a(l)) (fun i ↦ ha i (hl i)))

theorem filtrationDiagonalCokernelMap_def :
    filtrationDiagonalCokernelMap ha hl =
      LinearEquiv.arrowCongrAddEquiv (e(c)).symm (e(l)).symm
        (cokernelPiMap (A := a(c)) (B := a(l)) (fun i ↦ ha i (hl i))) := by rfl

@[simp] theorem filtrationDiagonalCokernelMap_mk (y : ∀ i, M ⧸ P i (c i)) :
    filtrationDiagonalCokernelMap ha hl (Quotient.mk y) =
      Quotient.mk (fun i ↦ factor (ha i (hl i)) (y i)) := by
  simp only [filtrationDiagonalCokernelMap, LinearEquiv.arrowCongrAddEquiv_apply,
    comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm,
    filtrationDiagonalCokernelEquivCokernelPi_mk, cokernelPiMap_mk,
    filtrationDiagonalCokernelEquivCokernelPi_symm_mk]

theorem surjective_filtrationDiagonalCokernelMap :
    Function.Surjective (filtrationDiagonalCokernelMap ha hl) :=
  (e(l)).symm.surjective.comp ((surjective_cokernelPiMap (A := a(c)) (B := a(l))
    (fun i ↦ ha i (hl i))).comp (e(c)).surjective)

@[simp] theorem filtrationDiagonalCokernelMap_refl :
    filtrationDiagonalCokernelMap ha (le_refl c) = LinearMap.id := by
  rw [filtrationDiagonalCokernelMap, cokernelPiMap_refl]
  exact map_one (e(c)).symm.conjRingEquiv

@[simp] theorem filtrationDiagonalCokernelMap_comp {k : ι → ℤ} (hk : k ≤ l) :
    filtrationDiagonalCokernelMap ha hk ∘ₗ filtrationDiagonalCokernelMap ha hl =
      filtrationDiagonalCokernelMap ha (hk.trans hl) := by
  unfold filtrationDiagonalCokernelMap
  rw [← cokernelPiMap_comp (A := a(c)) (B := a(l)) (C := a(k))
      (fun i ↦ ha i (hl i)) (fun i ↦ ha i (hk i))]
  ext y
  simp only [LinearEquiv.arrowCongrAddEquiv_apply, comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

end Submodule
