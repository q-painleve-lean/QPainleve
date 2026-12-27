/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.Map

/-!
# Products of quotients of left modules

We specialize `LinearMap.cokerPiMapEquiv` to the coordinate inclusions.
This extends Mathlib's `Submodule.quotientPi` to noncommutative rings
and arbitrary index types.
-/

public section

namespace Submodule

variable {R ι : Type*} [Ring R] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)]

/-- Coordinatewise reduction identifies the quotient of a product by the product
of submodules with the product of the quotients, for arbitrary left modules. -/
noncomputable def quotientPiEquiv (p : ∀ i, Submodule R (M i)) :
    ((∀ i, M i) ⧸ Submodule.pi Set.univ p) ≃ₗ[R] ∀ i, M i ⧸ p i :=
  (Submodule.quotEquivOfEq _ _ (by
    simp only [LinearMap.range_piMap, Submodule.range_subtype])).trans
    ((LinearMap.cokerPiMapEquiv fun i ↦ (p i).subtype).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (p i).range_subtype))

/-- Coordinatewise reduction on representatives. -/
@[simp] theorem quotientPiEquiv_mk (p : ∀ i, Submodule R (M i)) (x : ∀ i, M i) (j : ι) :
    quotientPiEquiv p (Submodule.Quotient.mk x) j = Submodule.Quotient.mk (x j) := by
  simp only [quotientPiEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.cokerPiMapEquiv_mk, LinearEquiv.piCongrRight_apply]

/-- The inverse assembles any family of representatives into its product class. -/
@[simp] theorem quotientPiEquiv_symm_apply (p : ∀ i, Submodule R (M i)) (x : ∀ i, M i) :
    (quotientPiEquiv p).symm (fun i ↦ Submodule.Quotient.mk (x i)) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  rw [quotientPiEquiv_mk]

end Submodule
