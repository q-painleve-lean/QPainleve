/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.BaseChange

/-! # Successive extensions of scalars on a gluing -/

public noncomputable section

open TensorProduct LinearMap Submodule
open scoped DirectSum

namespace QPainleve.DirectSum.Gluing

variable {R : Type*} [CommRing R] (A B M : Type*) [CommRing A] [Ring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [AddCommGroup M]
    [Module R M] [Module A M] [Module B M]
    [IsScalarTower R A M] [IsScalarTower A B M] [IsScalarTower R B M]
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

local notation "W" => Gluing H s t l r
local notation "T" => (fun i ↦ A ⊗[R] H i)
local notation "L" => (fun e ↦ AlgebraTensorModule.lTensor A A (l e))
local notation "D" => (fun e ↦ AlgebraTensorModule.lTensor A A (r e))
local notation "T₁" => (fun i ↦ M ⊗[R] H i)
local notation "L₁" => (fun e ↦ AlgebraTensorModule.lTensor B M (l e))
local notation "D₁" => (fun e ↦ AlgebraTensorModule.lTensor B M (r e))
local notation "T₂" => (fun i ↦ M ⊗[A] (A ⊗[R] H i))
local notation "L₂" => (fun e ↦ AlgebraTensorModule.lTensor B M (L e))
local notation "D₂" => (fun e ↦ AlgebraTensorModule.lTensor B M (D e))
local notation "c" => AlgebraTensorModule.cancelBaseChange R A B M
local notation "φ" => tensorEquiv A A H s t l r
local notation "ψ" => tensorEquiv B M H s t l r
local notation "θ" => tensorEquiv B M T s t L D

/-- Tensoring over A after extending to A gives the same gluing as
using the tensor factor directly over R. Taking M = B compares two
successive changes of rings with the direct extension. -/
def cancelBaseChange : Gluing T₂ s t L₂ D₂ ≃ₗ[B] Gluing T₁ s t L₁ D₁ :=
  (θ).symm ≪≫ₗ (AlgebraTensorModule.congr (LinearEquiv.refl B M) (φ)).symm ≪≫ₗ
    c (W) ≪≫ₗ ψ

/-- The comparison is obtained by undoing both gluing identifications,
cancelling the intermediate algebra, and gluing over the original ring. -/
theorem cancelBaseChange_def :
    cancelBaseChange A B M H s t l r =
      (θ).symm ≪≫ₗ (AlgebraTensorModule.congr (LinearEquiv.refl B M) (φ)).symm ≪≫ₗ
        c (W) ≪≫ₗ ψ := (rfl)

local notation "C" => cancelBaseChange A B M H s t l r
local notation "u" => vertex T₂ s t L₂ D₂
local notation "v" => vertex T₁ s t L₁ D₁

@[simp] theorem cancelBaseChange_symm_vertex (i : V) (x : T₁ i) :
    (C).symm (v i x) = u i ((c (H i)).symm x) := by
  induction x with
  | tmul b y => simp [cancelBaseChange]
  | add _ _ h h' => simp only [map_add, h, h']

/-- On each vertex the comparison is cancellation of the middle scalar ring. -/
@[simp] theorem cancelBaseChange_vertex (i : V) (x : T₂ i) :
    C (u i x) = v i (c (H i) x) := by
  rw [← LinearEquiv.eq_symm_apply, cancelBaseChange_symm_vertex, LinearEquiv.symm_apply_apply]

@[simp] theorem cancelBaseChange_mk (z : ⨁ i, T₂ i) :
    C (Submodule.Quotient.mk z) = Submodule.Quotient.mk
      (_root_.DirectSum.lmap (fun i ↦ (c (H i)).toLinearMap) z) :=
  map_mk_eq_mk_lmap (C).toLinearMap _ (cancelBaseChange_vertex A B M H s t l r) z

@[simp] theorem cancelBaseChange_symm_mk (z : ⨁ i, T₁ i) :
    (C).symm (Submodule.Quotient.mk z) = Submodule.Quotient.mk
      (_root_.DirectSum.lmap (fun i ↦ (c (H i)).symm.toLinearMap) z) :=
  map_mk_eq_mk_lmap (C).symm.toLinearMap _ (cancelBaseChange_symm_vertex A B M H s t l r) z

/-- Passing to the top ring in one or two steps gives the same vertex spans. -/
@[simp] theorem map_cancelBaseChange_vertexSpan (U : Set V) :
    (vertexSpan T₂ s t L₂ D₂ U).map (C).toLinearMap = vertexSpan T₁ s t L₁ D₁ U := by
  simp only [vertexSpan_def, Submodule.map_iSup, ← LinearMap.range_comp]
  refine iSup_congr fun i ↦ iSup_congr fun _ ↦ ?_
  have h : (C).toLinearMap.comp (u i) = (v i).comp (c (H i)).toLinearMap :=
    LinearMap.ext (cancelBaseChange_vertex A B M H s t l r i)
  rw [h, range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- The submodules of common edge images are independent of the intermediate ring. -/
@[simp] theorem map_cancelBaseChange_cutSpan (U : Set V) :
    (cutSpan T₂ s t L₂ D₂ U).map (C).toLinearMap = cutSpan T₁ s t L₁ D₁ U := by
  rw [← vertexSpan_inf_vertexSpan_compl, Submodule.map_inf _ (C).injective,
    map_cancelBaseChange_vertexSpan, map_cancelBaseChange_vertexSpan,
    vertexSpan_inf_vertexSpan_compl]

-- The ring extension API uses LinearMap.baseChange on the legs. Its
-- head symbol differs from lTensor, so these rules are needed by simp.
variable [IsScalarTower R A B]

local notation "v₁" => vertex (fun i ↦ B ⊗[R] H i) s t
  (fun e ↦ LinearMap.baseChange B (l e)) (fun e ↦ LinearMap.baseChange B (r e))
local notation "v₂" => vertex (fun i ↦ B ⊗[A] (A ⊗[R] H i)) s t
  (fun e ↦ LinearMap.baseChange B (LinearMap.baseChange A (l e)))
  (fun e ↦ LinearMap.baseChange B (LinearMap.baseChange A (r e)))

@[simp↓]
theorem cancelBaseChange_vertex_baseChange (i : V) (x : B ⊗[A] (A ⊗[R] H i)) :
    cancelBaseChange A B B H s t l r (v₂ i x) =
      v₁ i (AlgebraTensorModule.cancelBaseChange R A B B (H i) x) :=
  cancelBaseChange_vertex A B B H s t l r i x

@[simp↓]
theorem cancelBaseChange_symm_vertex_baseChange (i : V) (x : B ⊗[R] H i) :
    (cancelBaseChange A B B H s t l r).symm (v₁ i x) =
      v₂ i ((AlgebraTensorModule.cancelBaseChange R A B B (H i)).symm x) :=
  cancelBaseChange_symm_vertex A B B H s t l r i x

end QPainleve.DirectSum.Gluing
