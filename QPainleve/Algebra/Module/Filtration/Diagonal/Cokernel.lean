/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic

/-! # Transition maps of principal-part obstructions -/

public noncomputable section

namespace Submodule

open LinearMap

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (P i))
    {c l k : ι → ℤ} (hl : l ≤ c) (hk : k ≤ l)

/-- Lowering bounds coarsens the principal parts of a simultaneous
obstruction. This works even for an infinite family. -/
def filtrationDiagonalCokernelMap :
    ((∀ i, M ⧸ P i (c i)) ⧸ range (filtrationDiagonal P c)) →ₗ[R]
      ((∀ i, M ⧸ P i (l i)) ⧸ range (filtrationDiagonal P l)) :=
  (quotEquivOfEq _ _ (congrArg LinearMap.range
    (piMap_factor_comp_filtrationDiagonal P ha hl))).toLinearMap ∘ₗ
      cokerToCokerComp (filtrationDiagonal P c) (piMap fun i ↦ factor (ha i (hl i)))

@[simp] theorem filtrationDiagonalCokernelMap_mk (y : ∀ i, M ⧸ P i (c i)) :
    filtrationDiagonalCokernelMap ha hl (Quotient.mk y) =
      Quotient.mk (fun i ↦ factor (ha i (hl i)) (y i)) := by
  rw [filtrationDiagonalCokernelMap, LinearMap.comp_apply, cokerToCokerComp_mk,
    LinearEquiv.coe_toLinearMap, quotEquivOfEq_mk]
  rfl

theorem surjective_filtrationDiagonalCokernelMap :
    Function.Surjective (filtrationDiagonalCokernelMap ha hl) := by
  intro z
  obtain ⟨y, rfl⟩ := (range (filtrationDiagonal P l)).mkQ_surjective z
  obtain ⟨x, rfl⟩ := (Function.Surjective.piMap fun i ↦ factor_surjective (ha i (hl i))) y
  exact ⟨Quotient.mk x, filtrationDiagonalCokernelMap_mk ha hl x⟩

@[simp] theorem filtrationDiagonalCokernelMap_refl :
    filtrationDiagonalCokernelMap ha (le_refl c) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ y =>
    rw [filtrationDiagonalCokernelMap_mk, LinearMap.id_apply]
    congr 1
    funext i
    obtain ⟨x, hx⟩ := (P i (c i)).mkQ_surjective (y i)
    rw [← hx, factor_mk]

@[simp] theorem filtrationDiagonalCokernelMap_comp :
    filtrationDiagonalCokernelMap ha hk ∘ₗ filtrationDiagonalCokernelMap ha hl =
      filtrationDiagonalCokernelMap ha (hk.trans hl) := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ y =>
    rw [LinearMap.comp_apply, filtrationDiagonalCokernelMap_mk,
      filtrationDiagonalCokernelMap_mk, filtrationDiagonalCokernelMap_mk]
    congr 1
    funext i
    exact factor_comp_apply _ _ _

end Submodule
