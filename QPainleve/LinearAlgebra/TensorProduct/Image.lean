/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Module.Projective
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-! # Tensor products acting on submodules -/

public noncomputable section

open Submodule LinearMap

namespace TensorProduct

variable {R L M N : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (a : L →ₗ[R] M →ₗ[R] N)

/-- If every contraction in a projective factor can be read off from a
bilinear map, its linearization is injective. -/
theorem injective_lift_of_forall_dual [Module.Projective R L]
    (h : ∀ φ : L →ₗ[R] R, ∃ b : N →ₗ[R] M, ∀ l x, b (a l x) = φ l • x) :
    Function.Injective (lift a) := by
  intro x y he
  apply (TensorProduct.comm R L M).injective
  apply tensor_eq_of_forall_tensorComponent_eq
  intro φ
  obtain ⟨b, hb⟩ := h φ
  have H : (LinearMap.tensorComponent φ) ∘ₗ (TensorProduct.comm R L M).toLinearMap =
      b ∘ₗ lift a := by
    apply TensorProduct.ext'
    intro l z
    simp [hb]
  change (LinearMap.tensorComponent φ ∘ₗ (TensorProduct.comm R L M).toLinearMap) x =
    (LinearMap.tensorComponent φ ∘ₗ (TensorProduct.comm R L M).toLinearMap) y
  rw [H]
  exact congrArg b he

/-- Full bilinear image on a submodule as the image of its tensor product. -/
theorem range_lift_comp_lTensor_subtype (P : Submodule R M) :
    range (lift a ∘ₗ P.subtype.lTensor L) = Submodule.map₂ a ⊤ P := by
  rw [range_comp, lTensor_def, range_map, range_id, range_subtype, Submodule.map_map₂]
  rfl

variable {P : Submodule R M} {P' : Submodule R N}
    (hi : Function.Injective (lift a ∘ₗ P.subtype.lTensor L)) (hp : Submodule.map₂ a ⊤ P = P')

/-- Identify the tensor product of a submodule with its full bilinear image
under an injective restricted action. -/
def imageEquiv : L ⊗[R] P ≃ₗ[R] P' :=
  LinearEquiv.ofInjective _ hi ≪≫ₗ
    LinearEquiv.ofEq _ _ ((range_lift_comp_lTensor_subtype a P).trans hp)

@[simp] theorem coe_imageEquiv_apply (x : L ⊗[R] P) :
    (imageEquiv a hi hp x : N) = lift a (P.subtype.lTensor L x) := by rfl

@[simp] theorem imageEquiv_tmul (l : L) (x : P) :
    imageEquiv a hi hp (l ⊗ₜ[R] x) =
      ⟨a l x, map₂_le.mp hp.le l trivial x x.property⟩ := by
  ext
  simp

end TensorProduct
