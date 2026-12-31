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

variable {R S R' S' M V W : Type*} [Semiring R] [Semiring S] [Semiring R'] [Semiring S']
    {ρ : R →+* R'} {σ : S →+* S'} [AddCommMonoid M] [Module R M]
    [AddCommMonoid V] [Module S V] [AddCommMonoid W] [Module R' W] [Module S' W]
    [SMulCommClass S' R' W] [SMul R' S'] [IsScalarTower R' S' W]
    {P : Submodule S V} {P' : Submodule S' W}
    (b : M →ₛₗ[ρ] V →ₛₗ[σ] W) (hp : ∀ x, P ≤ P'.comap (b x))

/-- Restrict the second argument and the codomain of a map semilinear in
both variables. The scalar tower lets the first action restrict to the target. -/
def restrict₂ : M →ₛₗ[ρ] P →ₛₗ[σ] P' where
  toFun x := (b x).restrict fun _ hy ↦ hp x hy
  map_add' x y := by
    ext z
    exact LinearMap.congr_fun (b.map_add x y) z.val
  map_smul' c x := by
    ext z
    exact LinearMap.congr_fun (b.map_smulₛₗ c x) z.val

@[simp] theorem coe_restrict₂_apply (x : M) (y : P) :
    (b.restrict₂ hp x y : W) = b x y := (rfl)

end LinearMap
