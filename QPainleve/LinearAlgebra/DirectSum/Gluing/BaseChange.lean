/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Tensor
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Cut
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Vertex spans and cuts after arbitrary base change -/

public noncomputable section

open TensorProduct LinearMap Submodule
open scoped DirectSum

namespace QPainleve.DirectSum.Gluing

variable {R : Type*} [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

local notation "W" => Gluing H s t l r
local notation "ι" => vertex H s t l r
local notation "T" => (fun i ↦ S ⊗[R] H i)
local notation "L" => (fun e ↦ LinearMap.baseChange S (l e))
local notation "D" => (fun e ↦ LinearMap.baseChange S (r e))
local notation "v" => vertex T s t L D
local notation "P" => vertexSpan H s t l r
local notation "B" => cutSpan H s t l r

/-- Base change carries the presentation to the gluing of the extended edge maps. -/
def baseChangeEquiv : S ⊗[R] W ≃ₗ[S] Gluing T s t L D :=
  tensorEquiv S S H s t l r

/-- Base change is the tensor comparison with the coefficient algebra as tensor factor. -/
theorem baseChangeEquiv_def :
    baseChangeEquiv S H s t l r = tensorEquiv S S H s t l r := (rfl)

local notation "φ" => baseChangeEquiv S H s t l r

@[simp] theorem baseChangeEquiv_tmul_mk (a : S) (z : ⨁ i, H i) :
    φ (a ⊗ₜ[R] (Submodule.Quotient.mk z : W)) =
      Submodule.Quotient.mk (_root_.DirectSum.lmap (fun i ↦ TensorProduct.mk R S (H i) a) z) :=
  tensorEquiv_tmul_mk S S H s t l r a z

@[simp] theorem baseChangeEquiv_symm_mk (z : ⨁ i, T i) :
    (φ).symm (Submodule.Quotient.mk z) =
      _root_.DirectSum.toModule S V _ (fun i ↦ LinearMap.baseChange S (ι i)) z :=
  tensorEquiv_symm_mk S S H s t l r z

@[simp] theorem baseChangeEquiv_tmul_vertex (i : V) (a : S) (x : H i) :
    φ (a ⊗ₜ[R] ι i x) = v i (a ⊗ₜ[R] x) :=
  tensorEquiv_tmul_vertex S S H s t l r i a x

@[simp] theorem baseChangeEquiv_symm_vertex (i : V) (x : S ⊗[R] H i) :
    (φ).symm (v i x) = (ι i).baseChange S x :=
  tensorEquiv_symm_vertex S S H s t l r i x

/-- A span indexed by any set of vertices goes to the same span after base change. -/
theorem map_baseChangeEquiv_vertexSpan (U : Set V) :
    ((P U).baseChange S).map (φ).toLinearMap = vertexSpan T s t L D U := by
  simp only [vertexSpan_def, baseChange_iSup, Submodule.map_iSup, ← range_baseChange,
    ← LinearMap.range_comp]
  exact iSup_congr fun i ↦ iSup_congr fun _ ↦ congrArg LinearMap.range
    (tensorEquiv_comp_lTensor_vertex S S H s t l r i)

/-- The submodule spanned by the crossing edges extends to the new cut span. -/
theorem map_baseChangeEquiv_cutSpan (U : Set V) :
    ((B U).baseChange S).map (φ).toLinearMap = cutSpan T s t L D U := by
  simp only [cutSpan_def, baseChange_iSup, Submodule.map_iSup, ← range_baseChange,
    ← LinearMap.range_comp]
  exact iSup_congr fun e ↦ iSup_congr fun _ ↦ congrArg LinearMap.range
    (tensorEquiv_comp_lTensor_edge S S H s t l r e)

end QPainleve.DirectSum.Gluing
