/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-!
# Reversing the shift of a growing filtration

Apply the inverse shift `n` times to each step of order `n`.
On the first step, interchange the two copies of the initial submodule.
-/

public section

open Submodule

namespace LinearEquiv

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (T : M ≃ₗ[R] M) (U : ℕ → Submodule R M)

/-- The opposite steps use the shift inverse to that on the original sequence. -/
def oppositeSteps (n : ℕ) : Submodule R M := (U n).map ((T.symm ^ n).toLinearMap)

/-- The order-`n` opposite step is the image under the `n`th inverse power of the shift. -/
theorem oppositeSteps_def (n : ℕ) :
    T.oppositeSteps U n = (U n).map ((T.symm ^ n).toLinearMap) := (rfl)

@[simp] theorem oppositeSteps_zero : T.oppositeSteps U 0 = U 0 := by
  simp [oppositeSteps_def]

@[simp] theorem mem_oppositeSteps {n : ℕ} {x : M} :
    x ∈ T.oppositeSteps U n ↔ (T ^ n) x ∈ U n := by
  rw [oppositeSteps_def, map_equiv_eq_comap_symm, mem_comap]
  change ((T⁻¹ ^ n)⁻¹) x ∈ U n ↔ _
  simp

@[simp] theorem oppositeSteps_symm :
    T.symm.oppositeSteps (T.oppositeSteps U) = U := by
  ext n x
  rw [mem_oppositeSteps, mem_oppositeSteps, ← mul_apply_eq_comp]
  change (T ^ n * T⁻¹ ^ n) x ∈ U n ↔ _
  simp

/-- Passing to opposite steps reverses the recurrence. -/
theorem oppositeSteps_succ {n : ℕ} (h : U (n + 1) = U n ⊔ (U n).map T.toLinearMap) :
    T.oppositeSteps U (n + 1) = T.oppositeSteps U n ⊔
      (T.oppositeSteps U n).map T.symm.toLinearMap := by
  rw [oppositeSteps_def, h, Submodule.map_sup, sup_comm, oppositeSteps_def]
  congr 1
  · rw [← Submodule.map_comp]
    congr 1
    ext x
    simp [pow_succ]
  · rw [← Submodule.map_comp]
    congr 1
    ext x
    simp [pow_succ']

/-- If the first step has blocks `A, B, T A`, its opposite has blocks
`A, T⁻¹ B, T⁻¹ A`. Thus the auxiliary block alone acquires the inverse shift
when choosing generators on the two charts. -/
theorem oppositeSteps_one {A B : Submodule R M}
    (h : U 1 = A ⊔ B ⊔ A.map T.toLinearMap)
    (hd : Disjoint A (B ⊔ A.map T.toLinearMap)) :
    T.oppositeSteps U 1 = (A ⊔ B.map T.symm.toLinearMap) ⊔ A.map T.symm.toLinearMap ∧
      Disjoint (A ⊔ B.map T.symm.toLinearMap) (A.map T.symm.toLinearMap) := by
  have he : (A.map T.toLinearMap).map T.symm.toLinearMap = A :=
    (map_symm_eq_iff T).mpr rfl
  have hd' := disjoint_map (f := T.symm.toLinearMap) T.symm.injective hd
  rw [Submodule.map_sup, he, sup_comm _ A] at hd'
  refine ⟨?_, hd'.symm⟩
  rw [oppositeSteps_def, pow_one, h, Submodule.map_sup, Submodule.map_sup, he]
  ac_rfl

end LinearEquiv
