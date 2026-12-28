/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Image
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Bilinear actions on subquotients

An action that identifies a tensor product with the numerator of a
subquotient and maps onto its denominator induces an equivalence on
the subquotient. The denominator need not stay embedded after tensoring.
-/

public noncomputable section

open TensorProduct LinearMap

namespace Submodule.Subquotient

variable {R L M N : Type*} [CommRing R] [AddCommMonoid L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (a : L →ₗ[R] M →ₗ[R] N)
    {P Q : Submodule R M} {P' Q' : Submodule R N}
    (hi : Function.Injective (TensorProduct.lift a ∘ₗ P.subtype.lTensor L))
    (hp : Submodule.map₂ a ⊤ P = P') (hq : Submodule.map₂ a ⊤ Q = Q') (h : Q ≤ P)

include hq h in
private theorem imageEquiv_denominator :
    (range ((Q.comap P.subtype).subtype.lTensor L)).map (imageEquiv a hi hp).toLinearMap =
      Q'.comap P'.subtype := by
  have h' : Q' ≤ P' := by rw [← hq, ← hp]; exact map₂_le_map₂_right h
  have hc : P'.subtype ∘ₗ (imageEquiv a hi hp).toLinearMap =
      TensorProduct.lift a ∘ₗ P.subtype.lTensor L :=
    LinearMap.ext (coe_imageEquiv_apply a hi hp)
  apply map_injective_of_injective P'.injective_subtype
  rw [← Submodule.map_comp, hc, map_comap_subtype, inf_eq_right.mpr h', ← range_comp,
    LinearMap.comp_assoc, ← lTensor_comp, range_comp, lTensor_range, range_comp, range_subtype,
    map_comap_subtype, inf_eq_right.mpr h, ← range_comp, range_lift_comp_lTensor_subtype, hq]

/-- The subquotient of two bilinear images as the tensor product of the
source subquotient. Only injectivity on the tensor of the numerator is used. -/
def tensorImageEquiv :
    L ⊗[R] P.Subquotient Q ≃ₗ[R] P'.Subquotient Q' := by
  letI : AddCommGroup L := Module.addCommMonoidToAddCommGroup R
  exact tensorQuotientEquiv L (Q.comap P.subtype) ≪≫ₗ
    Submodule.Quotient.equiv _ _ (imageEquiv a hi hp) (imageEquiv_denominator a hi hp hq h)

@[simp] theorem tensorImageEquiv_tmul_mk (l : L) (x : P) :
    tensorImageEquiv a hi hp hq h (l ⊗ₜ[R] Quotient.mk x) =
      Quotient.mk (⟨a l x, map₂_le.mp hp.le l trivial x x.property⟩ : P') := by
  let : AddCommGroup L := Module.addCommMonoidToAddCommGroup R
  rw [tensorImageEquiv, LinearEquiv.trans_apply, tensorQuotientEquiv_apply_mk_tmul]
  change Quotient.mk (imageEquiv a hi hp (l ⊗ₜ[R] x)) = _
  rw [imageEquiv_tmul]

/-- Fixing the first argument recovers the induced linear map of subquotients. -/
@[simp low] theorem tensorImageEquiv_tmul (l : L) (x : P.Subquotient Q) :
    tensorImageEquiv a hi hp hq h (l ⊗ₜ[R] x) =
      Subquotient.map (a l) (fun _ hx ↦ map₂_le.mp hp.le l trivial _ hx)
        (fun _ hx ↦ map₂_le.mp hq.le l trivial _ hx) x := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  rw [tensorImageEquiv_tmul_mk, Subquotient.map_mk]

end Submodule.Subquotient
