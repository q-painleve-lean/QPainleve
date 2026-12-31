/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Tensoring a gluing of modules

Tensoring by a module commutes with identifying the two images of every
edge. The tensor factor may carry an action by a larger scalar ring.
No flatness of the tensor factor or injectivity of the edge maps is required.
-/

public noncomputable section

open TensorProduct LinearMap
open scoped TensorProduct DirectSum

namespace QPainleve.DirectSum.Gluing

section

variable {R : Type*} [CommSemiring R] (S M : Type*) [Semiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    {V E : Type*}
    (H : V → Type*) [∀ i, AddCommMonoid (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommMonoid (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

variable {N : Type*} [AddCommMonoid N] [Module R N]
    (f : ∀ i, H i →ₗ[R] N)
    (hf : ∀ e x, f (s e) (l e x) = f (t e) (r e x))

include hf in
/-- Tensoring a compatible family preserves the edge equations. -/
theorem lTensor_left_eq_lTensor_right (e : E) (x : M ⊗[R] K e) :
    AlgebraTensorModule.lTensor S M (f (s e)) (AlgebraTensorModule.lTensor S M (l e) x) =
      AlgebraTensorModule.lTensor S M (f (t e)) (AlgebraTensorModule.lTensor S M (r e) x) := by
  have h : (f (s e)).comp (l e) = (f (t e)).comp (r e) := LinearMap.ext (hf e)
  rw [← comp_apply, ← comp_apply, ← AlgebraTensorModule.lTensor_comp,
    ← AlgebraTensorModule.lTensor_comp, h]

end

variable {R : Type*} [CommRing R] (S M : Type*) [Ring S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

local notation "W" => Gluing H s t l r
local notation "ι" => vertex H s t l r
local notation "T" => (fun i ↦ M ⊗[R] H i)
local notation "L" => (fun e ↦ AlgebraTensorModule.lTensor S M (l e))
local notation "D" => (fun e ↦ AlgebraTensorModule.lTensor S M (r e))
local notation "G" => Gluing T s t L D
local notation "v" => vertex T s t L D

variable {N : Type*} [AddCommGroup N] [Module R N]
    (f : ∀ i, H i →ₗ[R] N)
    (hf : ∀ e x, f (s e) (l e x) = f (t e) (r e x))

private def toTensor : G →ₗ[S] M ⊗[R] W :=
  lift T s t L D (fun i ↦ AlgebraTensorModule.lTensor S M (ι i))
    (lTensor_left_eq_lTensor_right S M H s t l r (ι) (vertex_left_eq_vertex_right H s t l r))

private def tensorVertex : W →ₗ[R] M →ₗ[S] G :=
  lift H s t l r (fun i ↦ ((AlgebraTensorModule.mk R S M (H i)).compr₂ (v i)).flip)
    (fun e x ↦ LinearMap.ext fun m ↦ vertex_left_eq_vertex_right T s t L D e (m ⊗ₜ[R] x))

private def fromTensor : M ⊗[R] W →ₗ[S] G :=
  AlgebraTensorModule.lift (tensorVertex S M H s t l r).flip

private theorem fromTensor_tmul_vertex (i : V) (m : M) (x : H i) :
    fromTensor S M H s t l r (m ⊗ₜ[R] ι i x) = v i (m ⊗ₜ[R] x) := by
  change tensorVertex S M H s t l r (ι i x) m = _
  unfold tensorVertex
  erw [lift_vertex]
  rfl

private theorem toTensor_vertex (i : V) (x : M ⊗[R] H i) :
    toTensor S M H s t l r (v i x) = AlgebraTensorModule.lTensor S M (ι i) x := by
  simp [toTensor]

/-- Tensor product of a gluing as the gluing of the tensor products. -/
def tensorEquiv : M ⊗[R] W ≃ₗ[S] G :=
  LinearEquiv.ofLinearMap (fromTensor S M H s t l r) (toTensor S M H s t l r)
    (by
      apply hom_ext
      intro i x
      induction x with
      | tmul m y => rw [comp_apply, toTensor_vertex, AlgebraTensorModule.lTensor_tmul,
          fromTensor_tmul_vertex, id_apply]
      | add _ _ h h' => simp only [map_add, h, h'])
    (by
      apply AlgebraTensorModule.ext
      intro m y
      let g := TensorProduct.mk R M (W) m
      have he : (((toTensor S M H s t l r).comp
          (fromTensor S M H s t l r)).restrictScalars R).comp g = g := by
        apply hom_ext
        intro i x
        simp only [g, comp_apply, restrictScalars_apply, mk_apply, fromTensor_tmul_vertex,
          toTensor_vertex, AlgebraTensorModule.lTensor_tmul]
      exact DFunLike.congr_fun he y)

local notation "φ" => tensorEquiv S M H s t l r

/-- The forward map is the tensor lift of the vertex maps into the extended gluing. -/
theorem tensorEquiv_toLinearMap_def :
    (φ).toLinearMap = AlgebraTensorModule.lift
      (lift H s t l r (fun i ↦ ((AlgebraTensorModule.mk R S M (H i)).compr₂ (v i)).flip)
        (fun e x ↦ LinearMap.ext fun m ↦ vertex_left_eq_vertex_right T s t L D e
          (m ⊗ₜ[R] x))).flip := (rfl)

/-- The inverse is the gluing lift of the tensor extensions of the original vertex maps. -/
theorem tensorEquiv_symm_toLinearMap_def :
    (φ).symm.toLinearMap = lift T s t L D (fun i ↦ AlgebraTensorModule.lTensor S M (ι i))
      (lTensor_left_eq_lTensor_right S M H s t l r (ι)
        (vertex_left_eq_vertex_right H s t l r)) := (rfl)

/-- On a representative, tensor every component with the same element. -/
@[simp] theorem tensorEquiv_tmul_mk (m : M) (z : ⨁ i, H i) :
    φ (m ⊗ₜ[R] (Submodule.Quotient.mk z : W)) =
      Submodule.Quotient.mk (_root_.DirectSum.lmap (fun i ↦ TensorProduct.mk R M (H i) m) z) := by
  exact map_mk_eq_mk_lmap (((φ).toLinearMap.restrictScalars R).comp (TensorProduct.mk R M (W) m))
    (fun i ↦ TensorProduct.mk R M (H i) m)
    (fun i x ↦ fromTensor_tmul_vertex S M H s t l r i m x) z

@[simp] theorem tensorEquiv_symm_mk (z : ⨁ i, T i) :
    (φ).symm (Submodule.Quotient.mk z) =
      _root_.DirectSum.toModule S V _ (fun i ↦ AlgebraTensorModule.lTensor S M (ι i)) z :=
  lift_mk T s t L D _ (lTensor_left_eq_lTensor_right S M H s t l r (ι)
    (vertex_left_eq_vertex_right H s t l r)) z

@[simp] theorem tensorEquiv_tmul_vertex (i : V) (m : M) (x : H i) :
    φ (m ⊗ₜ[R] ι i x) = v i (m ⊗ₜ[R] x) :=
  fromTensor_tmul_vertex S M H s t l r i m x

@[simp] theorem tensorEquiv_symm_vertex (i : V) (x : M ⊗[R] H i) :
    (φ).symm (v i x) = AlgebraTensorModule.lTensor S M (ι i) x :=
  toTensor_vertex S M H s t l r i x

/-- The tensor comparison identifies the complete vertex maps. -/
@[simp] theorem tensorEquiv_comp_lTensor_vertex (i : V) :
    (φ).toLinearMap.comp (AlgebraTensorModule.lTensor S M (ι i)) = v i := by
  rw [← LinearEquiv.eq_toLinearMap_symm_comp]
  exact LinearMap.ext fun x ↦ (tensorEquiv_symm_vertex S M H s t l r i x).symm

/-- The tensor comparison identifies the common maps from the edges. -/
@[simp] theorem tensorEquiv_comp_lTensor_edge (e : E) :
    (φ).toLinearMap.comp (AlgebraTensorModule.lTensor S M (edge H s t l r e)) =
      edge T s t L D e := by
  rw [edge_eq_vertex_comp_left, AlgebraTensorModule.lTensor_comp, ← LinearMap.comp_assoc,
    tensorEquiv_comp_lTensor_vertex, edge_eq_vertex_comp_left]

/-- The extension of a compatible family commutes with tensoring. -/
theorem lift_comp_tensorEquiv :
    (lift T s t L D (fun i ↦ AlgebraTensorModule.lTensor S M (f i))
      (lTensor_left_eq_lTensor_right S M H s t l r f hf)).comp (φ).toLinearMap =
        AlgebraTensorModule.lTensor S M (lift H s t l r f hf) := by
  rw [← LinearEquiv.eq_comp_toLinearMap_symm]
  apply hom_ext
  intro i x
  rw [comp_apply, LinearEquiv.coe_toLinearMap, tensorEquiv_symm_vertex, lift_vertex]
  have h : (lift H s t l r f hf).comp (ι i) = f i :=
    LinearMap.ext (lift_vertex H s t l r f hf i)
  rw [← comp_apply, ← AlgebraTensorModule.lTensor_comp, h]

end QPainleve.DirectSum.Gluing
