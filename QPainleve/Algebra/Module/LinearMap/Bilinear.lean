/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map

/-! # Restriction of bilinear maps to submodules -/

public section

namespace LinearMap

variable {R M V W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {P : Submodule R V} {P' : Submodule R W} (b : M →ₗ[R] V →ₗ[R] W)
    (hp : ∀ x, P ≤ P'.comap (b x))

/-- Restrict the second argument and the values of a bilinear map to submodules. -/
def restrict₂ : M →ₗ[R] P →ₗ[R] P' where
  toFun x := (b x).restrict fun _ hy ↦ hp x hy
  map_add' x y := by ext z; simp
  map_smul' r x := by ext z; simp

@[simp] theorem restrict₂_apply (x : M) (y : P) :
    (b.restrict₂ hp x y : W) = b x y := by rfl

end LinearMap
