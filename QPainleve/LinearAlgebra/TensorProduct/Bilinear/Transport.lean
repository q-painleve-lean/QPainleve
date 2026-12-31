/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Transport of bilinear images after extending scalars -/

public section

open TensorProduct AlgebraTensorModule LinearMap

variable {R S T M V W : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]

/-- A commuting square of bilinear maps identifies the images after
base change. The first argument can vary in a submodule over the new
base, even if this submodule does not descend to the original ring. -/
theorem LinearMap.map_map₂_baseChange₂_of_comm
    {U Z : Type*} [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]
    (b : M →ₗ[R] V →ₗ[R] W) (a : M →ₗ[R] U →ₗ[R] Z)
    (f : U →ₗ[R] V) (g : Z →ₗ[R] W)
    (h : ∀ x y, g (a x y) = b x (f y)) (L : Submodule S (S ⊗[R] M)) (A : Submodule R U) :
    (Submodule.map₂ (a.baseChange₂ S) L (A.baseChange S)).map (g.baseChange S) =
      Submodule.map₂ (b.baseChange₂ S) L ((A.map f).baseChange S) := by
  have he : a.compr₂ g = b.compl₁₂ LinearMap.id f :=
    LinearMap.ext fun x ↦ LinearMap.ext (h x)
  rw [Submodule.map_map₂, ← baseChange₂_compr₂, he, baseChange₂_compl₁₂, baseChange_id,
    Submodule.baseChange_map, ← Submodule.map₂_map_map, Submodule.map_id]

open Submodule in
/-- Cancelling the intermediate algebra carries an extended bilinear
image to the image of the two transported submodules. -/
theorem LinearMap.map_cancelBaseChange_map₂ (b : M →ₗ[R] V →ₗ[R] W)
    (L : Submodule T (T ⊗[S] (S ⊗[R] M))) (P : Submodule T (T ⊗[S] (S ⊗[R] V))) :
    (map₂ ((b.baseChange₂ S).baseChange₂ T) L P).map
      (cancelBaseChange R S T T W).toLinearMap =
      map₂ (b.baseChange₂ T) (L.map (cancelBaseChange R S T T M).toLinearMap)
        (P.map (cancelBaseChange R S T T V).toLinearMap) := by
  rw [map_map₂, map₂_map_map]
  congr 1
  apply LinearMap.ext
  intro x
  exact LinearMap.ext (b.baseChange₂_baseChange₂_apply S x)

/-- If the kernel commutes with the second extension, scalar extension
of the image under evaluation against that kernel gives exactly the
image under evaluation against the kernel over the top ring. -/
theorem LinearMap.map_cancelBaseChange_baseChange_map₂_ker
    {N : Type*} [AddCommMonoid N] [Module R N] (d : M →ₗ[R] N)
    (b : M →ₗ[R] V →ₗ[R] W) (P : Submodule R V)
    (hk : ker ((d.baseChange S).baseChange T) = (ker (d.baseChange S)).baseChange T) :
    ((Submodule.map₂ (b.baseChange₂ S) (ker (d.baseChange S)) (P.baseChange S)).baseChange T).map
      (cancelBaseChange R S T T W).toLinearMap =
      Submodule.map₂ (b.baseChange₂ T) (ker (d.baseChange T)) (P.baseChange T) := by
  rw [Submodule.baseChange_map₂, LinearMap.map_cancelBaseChange_map₂,
    Submodule.map_cancelBaseChange_baseChange_baseChange, ← hk, baseChange_baseChange,
    LinearEquiv.ker_comp, ker_comp, Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _)]
