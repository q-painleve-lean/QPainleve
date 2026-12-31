/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap

/-! # Restriction of bilinear maps to submodules -/

public section

namespace LinearMap

open Submodule

variable {R M V W : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] {P : Submodule R V} {P' : Submodule R W}
    (b : M →ₗ[R] V →ₗ[R] W) (hp : ∀ x, P ≤ P'.comap (b x))

/-- Restrict the second argument and the codomain of a bilinear map. -/
noncomputable def restrict₂ : M →ₗ[R] P →ₗ[R] P' :=
  (b.domRestrict₂ P).codRestrict₂ P'.subtype P'.injective_subtype
    (fun x y ↦ by rw [domRestrict₂_apply, range_subtype]; exact hp x y.property)

@[simp] theorem coe_restrict₂_apply (x : M) (y : P) :
    (b.restrict₂ hp x y : W) = b x y := by
  rw [← Submodule.subtype_apply, restrict₂, codRestrict₂_apply, domRestrict₂_apply]

end LinearMap
