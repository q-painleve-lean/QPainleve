/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Tensor
public import QPainleve.LinearAlgebra.DirectSum.Gluing.RestrictScalars
public import QPainleve.LinearAlgebra.TensorProduct.Basic

/-! # Vertex spans and cuts after arbitrary base change

With `QPainleve.DirectSum.Gluing` open, `simp` rewrites `LinearMap.baseChange` to
`TensorProduct.AlgebraTensorModule.lTensor` so the general tensor rules apply.
-/

public noncomputable section

open TensorProduct LinearMap Submodule

namespace QPainleve.DirectSum.Gluing

section

variable {R : Type*} [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

local notation "T" => (fun i ↦ S ⊗[R] H i)
local notation "L" => (fun e ↦ AlgebraTensorModule.lTensor S S (l e))
local notation "D" => (fun e ↦ AlgebraTensorModule.lTensor S S (r e))
local notation "P" => vertexSpan H s t l r
local notation "B" => cutSpan H s t l r

local notation "φ" => tensorEquiv S S H s t l r

attribute [scoped simp] AlgebraTensorModule.baseChange_eq_lTensor

/-- The inverse tensor comparison on a vertex whose legs are written using
`LinearMap.baseChange`. -/
@[simp↓]
theorem tensorEquiv_symm_vertex_baseChange (i : V) (x : S ⊗[R] H i) :
    (φ).symm (vertex T s t (fun e ↦ (l e).baseChange S) (fun e ↦ (r e).baseChange S) i x) =
      (vertex H s t l r i).baseChange S x :=
  tensorEquiv_symm_vertex S S H s t l r i x

/-- A span indexed by any set of vertices goes to the same span after base change. -/
@[simp] theorem map_tensorEquiv_vertexSpan (U : Set V) :
    ((P U).baseChange S).map (φ).toLinearMap = vertexSpan T s t L D U := by
  simp only [vertexSpan_def, baseChange_iSup, Submodule.map_iSup, ← range_baseChange,
    ← LinearMap.range_comp]
  exact iSup_congr fun i ↦ iSup_congr fun _ ↦ congrArg LinearMap.range
    (tensorEquiv_comp_lTensor_vertex S S H s t l r i)

/-- The submodule spanned by the crossing edges extends to the new cut span. -/
@[simp] theorem map_tensorEquiv_cutSpan (U : Set V) :
    ((B U).baseChange S).map (φ).toLinearMap = cutSpan T s t L D U := by
  simp only [cutSpan_def, baseChange_iSup, Submodule.map_iSup, ← range_baseChange,
    ← LinearMap.range_comp]
  exact iSup_congr fun e ↦ iSup_congr fun _ ↦ congrArg LinearMap.range
    (tensorEquiv_comp_lTensor_edge S S H s t l r e)

end

variable {R : Type*} [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {A : Type*} [Ring A] [SMul R A]

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
    [∀ i, Module R (H i)] [∀ i, IsScalarTower R A (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module A (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[A] H (s e)) (r : ∀ e, K e →ₗ[A] H (t e))

local notation "P" => vertexSpan H s t l r
local notation "B" => cutSpan H s t l r

variable [∀ e, Module R (K e)] [∀ e, IsScalarTower R A (K e)]

local notation "F" => LinearEquiv.baseChange R S _ _ (restrictScalarsEquiv R H s t l r)
local notation "L" => (fun e ↦ LinearMap.restrictScalars R (l e))
local notation "D" => (fun e ↦ LinearMap.restrictScalars R (r e))
local notation "φ" => tensorEquiv S S H s t L D

local notation "T" => (fun i ↦ S ⊗[R] H i)
local notation "L₁" => (fun e ↦ AlgebraTensorModule.lTensor S S (L e))
local notation "D₁" => (fun e ↦ AlgebraTensorModule.lTensor S S (D e))

/-- The vertex span comparison over the coefficient ring. -/
@[simp] theorem map_tensorEquiv_restrictScalars_vertexSpan (U : Set V) :
    (((P U).restrictScalars R).baseChange S).map ((F) ≪≫ₗ (φ)).toLinearMap =
      vertexSpan T s t L₁ D₁ U := by
  change Submodule.map ((φ).toLinearMap.comp
    ((restrictScalarsEquiv R H s t l r).toLinearMap.baseChange S)) _ = _
  rw [Submodule.map_comp, ← baseChange_map, map_restrictScalarsEquiv_vertexSpan,
    map_tensorEquiv_vertexSpan]

local notation "C" => (F) ≪≫ₗ (φ)

/-- Crossing edges extend to the crossing edges of the new presentation. -/
@[simp] theorem map_tensorEquiv_restrictScalars_cutSpan (U : Set V) :
    (((B U).restrictScalars R).baseChange S).map (C).toLinearMap =
      cutSpan T s t L₁ D₁ U := by
  change Submodule.map ((φ).toLinearMap.comp
    ((restrictScalarsEquiv R H s t l r).toLinearMap.baseChange S)) _ = _
  rw [Submodule.map_comp, ← baseChange_map, map_restrictScalarsEquiv_cutSpan,
    map_tensorEquiv_cutSpan]

end QPainleve.DirectSum.Gluing
