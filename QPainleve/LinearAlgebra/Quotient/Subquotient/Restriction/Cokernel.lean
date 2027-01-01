/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # Transition maps of simultaneous principal-part obstructions -/

public noncomputable section

namespace Submodule

open LinearMap

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B C : ι → Submodule R M} (h : A ≤ B) (k : B ≤ C)

local notation "Δ(" P ")" => (LinearMap.pi fun i ↦ mkQ (P i))

/-- Enlarging the submodules coarsens the principal parts of an obstruction,
even for an infinite family. -/
def cokernelPiMap :
    ((∀ i, M ⧸ A i) ⧸ range Δ(A)) →ₗ[R] ((∀ i, M ⧸ B i) ⧸ range Δ(B)) :=
  (Δ(A)).cokerToCokerComp (piMap fun i ↦ factor (h i))

@[simp] theorem cokernelPiMap_mk (y : ∀ i, M ⧸ A i) :
    cokernelPiMap h (Quotient.mk y) = Quotient.mk (fun i ↦ factor (h i) (y i)) :=
  (Δ(A)).cokerToCokerComp_mk (piMap fun i ↦ factor (h i)) y

theorem cokernelPiMap_def :
    cokernelPiMap h =
      (range Δ(A)).mapQ (range Δ(B)) (piMap fun i ↦ factor (h i)) (by
        rw [← map_le_iff_le_comap, ← range_comp, Subquotient.piMap_factor_comp_pi_mkQ]) := by
  apply linearMap_qext
  ext y
  exact cokernelPiMap_mk h y

theorem surjective_cokernelPiMap : Function.Surjective (cokernelPiMap h) := by
  rw [cokernelPiMap_def]
  exact mapQ_surjective _ _ _ _ (Function.Surjective.piMap fun i ↦ factor_surjective (h i))

@[simp] theorem cokernelPiMap_refl : cokernelPiMap (le_refl A) = LinearMap.id := by
  apply linearMap_qext
  ext y
  simp

@[simp] theorem cokernelPiMap_comp :
    cokernelPiMap k ∘ₗ cokernelPiMap h = cokernelPiMap (h.trans k) := by
  apply linearMap_qext
  ext y
  simp [factor_comp_apply]

end Submodule
