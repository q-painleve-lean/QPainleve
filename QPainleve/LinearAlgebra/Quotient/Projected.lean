/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Quotient.Basic

/-! # Presentations after projecting the codomain -/

public noncomputable section

open Function Submodule

namespace LinearMap

variable {A M N P : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

/-- A surjective change of target induces a surjection on cokernels. -/
theorem cokerToCokerComp_surjective (f : M →ₗ[A] N) (g : N →ₗ[A] P) (hg : Surjective g) :
    Surjective (f.cokerToCokerComp g) := by
  intro x
  obtain ⟨y, rfl⟩ := (range (g ∘ₗ f)).mkQ_surjective x
  obtain ⟨z, rfl⟩ := hg y
  exact ⟨Submodule.Quotient.mk z, cokerToCokerComp_mk f g z⟩

variable {W : Type*} [AddCommGroup W] [Module A W]

/-- When a presentation is followed by a surjection, its cokernel is
the quotient of the old cokernel by the image of the projection kernel.
The presentation may also be precomposed with any surjection. -/
def projectedCokernelEquiv (D : M →ₗ[A] N) (π : N →ₗ[A] P) (hπ : Surjective π)
    (u : W →ₗ[A] M) (hu : Surjective u) :
    (P ⧸ range ((π ∘ₗ D) ∘ₗ u)) ≃ₗ[A] ((N ⧸ range D) ⧸ range (D.kerToCoker π)) :=
  (quotEquivOfEq _ _ (range_comp_of_range_eq_top _ (range_eq_top_of_surjective _ hu))).trans
    ((D.exact_kerToCoker_cokerToCokerComp π).linearEquivOfSurjective
      (D.cokerToCokerComp_surjective π hπ)).symm

@[simp]
theorem projectedCokernelEquiv_mk (D : M →ₗ[A] N) (π : N →ₗ[A] P) (hπ : Surjective π)
    (u : W →ₗ[A] M) (hu : Surjective u) (x : N) :
    projectedCokernelEquiv D π hπ u hu (Submodule.Quotient.mk (π x)) =
      Submodule.Quotient.mk (Submodule.Quotient.mk x) := by
  rw [projectedCokernelEquiv, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    ← cokerToCokerComp_mk D π, Function.Exact.linearEquivOfSurjective_symm_apply]

@[simp]
theorem projectedCokernelEquiv_symm_mk (D : M →ₗ[A] N) (π : N →ₗ[A] P) (hπ : Surjective π)
    (u : W →ₗ[A] M) (hu : Surjective u) (x : N) :
    (projectedCokernelEquiv D π hπ u hu).symm (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (π x) := by
  rw [LinearEquiv.symm_apply_eq, projectedCokernelEquiv_mk]

section Pencil

variable {B V W : Type*} [CommRing B] [AddCommGroup V] [AddCommGroup W]
  [Module B V] [Module B W]

/-- Pulling a projected pencil back through an invertible change in its
source yields the presentation by the inverse operator. -/
theorem projected_pencil_eq (π : V →ₗ[B] W) (e : V ≃ₗ[B] V) (y : B) :
    π - y • (π ∘ₗ e.toLinearMap) =
      (π ∘ₗ (e.symm.toLinearMap - y • LinearMap.id)) ∘ₗ e.toLinearMap := by
  ext x
  simp

end Pencil

end LinearMap
