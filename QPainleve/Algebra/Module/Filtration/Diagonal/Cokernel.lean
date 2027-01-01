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
    {P : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (P i))
    {c l : ι → ℤ} (hl : l ≤ c)

local notation "e(" r ")" =>
  Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (filtrationDiagonal_def P r))

/-- Lowering bounds coarsens the principal parts of a simultaneous obstruction. -/
def filtrationDiagonalCokernelMap :
    ((∀ i, M ⧸ P i (c i)) ⧸ range (filtrationDiagonal P c)) →ₗ[R]
      ((∀ i, M ⧸ P i (l i)) ⧸ range (filtrationDiagonal P l)) :=
  (e(l)).symm.toLinearMap ∘ₗ cokernelPiMap (A := fun i ↦ P i (c i))
    (B := fun i ↦ P i (l i)) (fun i ↦ ha i (hl i)) ∘ₗ (e(c)).toLinearMap

theorem filtrationDiagonalCokernelMap_def :
    filtrationDiagonalCokernelMap ha hl =
      (e(l)).symm.toLinearMap ∘ₗ cokernelPiMap (A := fun i ↦ P i (c i))
        (B := fun i ↦ P i (l i)) (fun i ↦ ha i (hl i)) ∘ₗ (e(c)).toLinearMap := by rfl

@[simp] theorem filtrationDiagonalCokernelMap_mk (y : ∀ i, M ⧸ P i (c i)) :
    filtrationDiagonalCokernelMap ha hl (Quotient.mk y) =
      Quotient.mk (fun i ↦ factor (ha i (hl i)) (y i)) := by
  simp only [filtrationDiagonalCokernelMap, comp_apply, LinearEquiv.coe_toLinearMap,
    quotEquivOfEq_mk, cokernelPiMap_mk, LinearEquiv.symm_apply_eq]

theorem surjective_filtrationDiagonalCokernelMap :
    Function.Surjective (filtrationDiagonalCokernelMap ha hl) :=
  (e(l)).symm.surjective.comp ((surjective_cokernelPiMap (A := fun i ↦ P i (c i))
    (B := fun i ↦ P i (l i)) (fun i ↦ ha i (hl i))).comp (e(c)).surjective)

@[simp] theorem filtrationDiagonalCokernelMap_refl :
    filtrationDiagonalCokernelMap ha (le_refl c) = LinearMap.id := by
  apply linearMap_qext
  ext y
  simp

@[simp] theorem filtrationDiagonalCokernelMap_comp {k : ι → ℤ} (hk : k ≤ l) :
    filtrationDiagonalCokernelMap ha hk ∘ₗ filtrationDiagonalCokernelMap ha hl =
      filtrationDiagonalCokernelMap ha (hk.trans hl) := by
  apply linearMap_qext
  ext y
  simp [factor_comp_apply]

end Submodule
