/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Tensor
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Cut
public import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Vertex spans and cuts after arbitrary base change

With `QPainleve.DirectSum.Gluing` open, `simp` rewrites `LinearMap.baseChange` to
`TensorProduct.AlgebraTensorModule.lTensor` so the general tensor rules apply.
-/

public noncomputable section

open TensorProduct LinearMap Submodule

namespace QPainleve.DirectSum.Gluing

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

-- The reverse of AlgebraTensorModule.lTensor_eq_baseChange needs a definitional
-- proof so simp can rewrite legs on which the type of the gluing depends.
@[scoped simp] private theorem baseChange_eq_lTensor {R : Type*} (A : Type*)
    [CommSemiring R] [Semiring A] [Algebra R A] {M N : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    f.baseChange A = AlgebraTensorModule.lTensor A A f := rfl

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

end QPainleve.DirectSum.Gluing
