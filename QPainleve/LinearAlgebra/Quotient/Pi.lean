/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Pi.Map

/-!
# Products of quotients of left modules

The kernel of the coordinatewise projection is the product of the
submodules. This gives the quotient equivalence over arbitrary rings
and arbitrary index types.
-/

public section

namespace Submodule

variable {R ι : Type*} [Ring R] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)]

/-- Coordinatewise reduction identifies the quotient of a product by the product
of submodules with the product of the quotients, for arbitrary left modules. -/
noncomputable def quotientPiEquiv (p : ∀ i, Submodule R (M i)) :
    ((∀ i, M i) ⧸ Submodule.pi Set.univ p) ≃ₗ[R] ∀ i, M i ⧸ p i := by
  let f := LinearMap.piMap fun i ↦ (p i).mkQ
  have hk : LinearMap.ker f = Submodule.pi Set.univ p := by
    simp only [f, LinearMap.ker_piMap, Submodule.ker_mkQ]
  have hs : Function.Surjective f := by
    unfold f
    rw [← LinearMap.range_eq_top, LinearMap.range_piMap]
    simp
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hs)

/-- Coordinatewise reduction on representatives. -/
@[simp] theorem quotientPiEquiv_mk (p : ∀ i, Submodule R (M i)) (x : ∀ i, M i) (j : ι) :
    quotientPiEquiv p (Submodule.Quotient.mk x) j = Submodule.Quotient.mk (x j) := by
  simp only [quotientPiEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Submodule
