/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Cut

/-!
# Restricting scalars on a gluing

When the vertex and edge modules carry an action of an auxiliary ring,
one can forget it before or after identifying the endpoints. This permits
base change over the coefficient ring even when the original presentation
is linear over a larger ring.
-/

public noncomputable section

open LinearMap
open scoped DirectSum

namespace QPainleve.DirectSum

variable (R : Type*) [Ring R] {A : Type*} [Ring A] [SMul R A]
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
    [∀ i, Module R (H i)] [∀ i, IsScalarTower R A (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module A (K e)]
    [∀ e, Module R (K e)] [∀ e, IsScalarTower R A (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[A] H (s e)) (r : ∀ e, K e →ₗ[A] H (t e))

local notation "L" => (fun e ↦ LinearMap.restrictScalars R (l e))
local notation "D" => (fun e ↦ LinearMap.restrictScalars R (r e))

theorem restrictScalars_gluingBoundary :
    (gluingBoundary H s t l r).restrictScalars R = gluingBoundary H s t L D := by
  apply _root_.DirectSum.linearMap_ext R
  intro e
  apply LinearMap.ext
  intro x
  rw [comp_apply, restrictScalars_apply, comp_apply, gluingBoundary_lof]
  exact gluingBoundary_lof H s t l r e x

namespace Gluing

local notation "W" => Gluing H s t l r
local notation "W₀" => Gluing H s t L D
local notation "ι" => vertex H s t l r
local notation "v" => vertex H s t L D

/-- Identify the original gluing with the one formed from the restricted legs. -/
def restrictScalarsEquiv : W ≃ₗ[R] W₀ :=
  Submodule.quotEquivOfEq ((gluingBoundary H s t l r).range.restrictScalars R)
    (gluingBoundary H s t L D).range (by
      rw [← restrictScalars_gluingBoundary]
      rfl)

/-- The comparison is the quotient equivalence induced by equality of the boundary images. -/
theorem restrictScalarsEquiv_def :
    restrictScalarsEquiv R H s t l r =
      Submodule.quotEquivOfEq ((gluingBoundary H s t l r).range.restrictScalars R)
        (gluingBoundary H s t L D).range (by
          rw [← restrictScalars_gluingBoundary]
          rfl) := (rfl)

local notation "φ" => restrictScalarsEquiv R H s t l r

@[simp] theorem restrictScalarsEquiv_mk (z : ⨁ i, H i) :
    φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk z := by rfl

@[simp] theorem restrictScalarsEquiv_symm_mk (z : ⨁ i, H i) :
    (φ).symm (Submodule.Quotient.mk z) = Submodule.Quotient.mk z := by rfl

@[simp] theorem restrictScalarsEquiv_vertex (i : V) (x : H i) :
    φ (ι i x) = v i x := by
  rw [← mkQ_lof, ← mkQ_lof]
  rfl

@[simp] theorem restrictScalarsEquiv_symm_vertex (i : V) (x : H i) :
    (φ).symm (v i x) = ι i x :=
  (φ).symm_apply_eq.mpr (restrictScalarsEquiv_vertex R H s t l r i x).symm

/-- Forgetting the auxiliary scalars preserves every span of vertices. -/
@[simp] theorem map_restrictScalarsEquiv_vertexSpan (U : Set V) :
    ((vertexSpan H s t l r U).restrictScalars R).map (φ).toLinearMap =
      vertexSpan H s t L D U := by
  simp only [vertexSpan_def, Submodule.restrictScalars_iSup, Submodule.map_iSup,
    ← range_restrictScalars, ← LinearMap.range_comp]
  refine iSup_congr fun i ↦ iSup_congr fun _ ↦ congrArg LinearMap.range ?_
  exact LinearMap.ext (restrictScalarsEquiv_vertex R H s t l r i)

/-- The identification also preserves the submodule of crossing edges. -/
@[simp] theorem map_restrictScalarsEquiv_cutSpan (U : Set V) :
    ((cutSpan H s t l r U).restrictScalars R).map (φ).toLinearMap =
      cutSpan H s t L D U := by
  rw [← vertexSpan_inf_vertexSpan_compl, Submodule.restrictScalars_inf,
    Submodule.map_inf _ (φ).injective, map_restrictScalarsEquiv_vertexSpan,
    map_restrictScalarsEquiv_vertexSpan, vertexSpan_inf_vertexSpan_compl]

end Gluing

end QPainleve.DirectSum
