/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.Limits
public import QPainleve.CategoryTheory.Subobject.Diagonal.Basic

/-! # The simultaneous quotient map in linear coordinates -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

universe v

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {R : Type*} [Ring R]
    (G : C ⥤ ModuleCat.{v} R) [HasZeroMorphisms C] [G.PreservesZeroMorphisms]
    {M : C} {I : Type*} (P : I → Subobject M) [∀ i, HasCokernel (P i).arrow]
    [HasProduct fun i ↦ cokernel (P i).arrow]
    [∀ i, PreservesColimit (parallelPair (P i).arrow 0) G]
    [PreservesLimit (Discrete.functor fun i ↦ cokernel (P i).arrow) G]
    [PreservesLimit (Discrete.functor (fun i ↦ G.obj (cokernel (P i).arrow)))
      (forget (ModuleCat.{v} R))]

local notation "S" => fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map G
  (Subobject.arrow (P i))))

/-- Evaluating the target of the simultaneous quotient map. -/
def quotientProductLinearEquiv :
    G.obj (∏ᶜ fun i ↦ cokernel (P i).arrow) ≃ₗ[R] ∀ i, G.obj M ⧸ (S) i :=
  (G.productLinearEquiv _).trans (LinearEquiv.piCongrRight fun i ↦
    G.cokernelLinearEquiv (P i).arrow)

@[simp] theorem quotientProductLinearEquiv_apply
    (x : G.obj (∏ᶜ fun i ↦ cokernel (P i).arrow)) (i : I) :
    G.quotientProductLinearEquiv P x i =
      G.cokernelLinearEquiv (P i).arrow
        (G.map (Pi.π (fun j ↦ cokernel (P j).arrow) i) x) := by
  simp [quotientProductLinearEquiv]

/-- The categorical diagonal becomes the simultaneous quotient map used in
the index calculation, even when some mapped inclusions have kernels. -/
theorem quotientProductLinearEquiv_comp :
    (G.quotientProductLinearEquiv P).toLinearMap.comp (G.map (quotientDiagonal P)).hom =
      LinearMap.pi fun i ↦ ((S) i).mkQ := by
  ext x i
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, quotientProductLinearEquiv_apply]
  erw [← ModuleCat.comp_apply, ← map_comp, quotientDiagonal_π,
    cokernelLinearEquiv_π]
  rfl

theorem epi_map_quotientDiagonal_iff_surjective :
    Epi (G.map (quotientDiagonal P)) ↔ Function.Surjective (LinearMap.pi fun i ↦ ((S) i).mkQ) := by
  rw [← quotientProductLinearEquiv_comp, ModuleCat.epi_iff_surjective]
  exact (Function.Surjective.of_comp_iff' (G.quotientProductLinearEquiv P).bijective
    (G.map (quotientDiagonal P)).hom).symm

end CategoryTheory.Functor
