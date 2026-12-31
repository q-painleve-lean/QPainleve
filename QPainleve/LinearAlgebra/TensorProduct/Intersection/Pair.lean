/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Pair
import QPainleve.RingTheory.Pure.Subquotient
import TauCeti.LinearAlgebra.LinearMap.DomRestrict
import TauCeti.LinearAlgebra.Submodule.Transversality

/-! # Pullback of a spanning pair with one flat quotient -/

public noncomputable section

open LinearMap TensorProduct Function

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {P Q : Submodule R M}
    (h : P ⊔ Q = ⊤)

variable [Module.Flat R (M ⧸ Q)]

include h in
/-- When the rows span and the second quotient is flat, tensor
injectivity on the first row descends to the intersection. -/
theorem injective_lTensor_subtype_inf_of_sup_eq_top {A : Type*} [AddCommGroup A] [Module R A]
    (hp : Injective (P.subtype.lTensor A)) : Injective ((P ⊓ Q).subtype.lTensor A) := by
  have hf := (surjective_mkQ_comp_subtype_iff Q P).mpr (codisjoint_iff.mpr (sup_comm P Q ▸ h))
  have he := exact_inclusion_inf_ker_domRestrict P Q.mkQ
  rw [ker_mkQ] at he
  exact injective_lTensor_subtype_of_isPure_inclusion
    (LinearMap.isPure_of_exact_of_flat (inclusion_injective _) he hf) hp

variable (S : Type*) [Ring S] [Algebra R S] (hp : Injective (P.subtype.lTensor S))

/-- The canonical map to the recomputed intersection is an equivalence
as soon as the first row stays embedded under this particular extension. -/
def infBaseChangeEquivOfSupEqTop :
    S ⊗[R] ↥(P ⊓ Q) ≃ₗ[S] ↥(P.baseChange S ⊓ Q.baseChange S) :=
  ((P ⊓ Q).baseChangeEquivOfInjective
    (injective_lTensor_subtype_inf_of_sup_eq_top h hp)).trans
    (LinearEquiv.ofEq _ _ (baseChange_inf_of_sup_eq_top h S))

local notation "e" => infBaseChangeEquivOfSupEqTop h S hp

@[simp] theorem coe_infBaseChangeEquivOfSupEqTop (x : S ⊗[R] ↥(P ⊓ Q)) :
    (e x).val = (P ⊓ Q).subtype.baseChange S x := by
  simp [infBaseChangeEquivOfSupEqTop, toBaseChange]
  rfl

@[simp] theorem subtype_baseChange_infBaseChangeEquivOfSupEqTop_symm
    (x : ↥(P.baseChange S ⊓ Q.baseChange S)) :
    (P ⊓ Q).subtype.baseChange S ((e).symm x) = x.val :=
  by rw [← coe_infBaseChangeEquivOfSupEqTop h S hp, LinearEquiv.apply_symm_apply]

@[simp] theorem infBaseChangeEquivOfSupEqTop_symm_tmul (s : S) (x : ↥(P ⊓ Q)) :
    (e).symm ⟨s ⊗ₜ[R] x.val, tmul_mem_baseChange_of_mem s x.property.1,
      tmul_mem_baseChange_of_mem s x.property.2⟩ = s ⊗ₜ[R] x :=
  (e).symm_apply_eq.mpr (Subtype.ext (by rw [coe_infBaseChangeEquivOfSupEqTop, baseChange_tmul,
    subtype_apply]))

include h in
/-- Over a commutative test algebra, the map to the recomputed intersection
exhibits it as the extension of scalars. -/
theorem isBaseChange_toBaseChangeInf {A : Type*} [CommRing A] [Algebra R A]
    (hi : Injective (P.subtype.lTensor A)) : IsBaseChange A (toBaseChangeInf A P Q) := by
  refine IsBaseChange.of_equiv (infBaseChangeEquivOfSupEqTop h A hi) fun x ↦ Subtype.ext ?_
  rw [coe_infBaseChangeEquivOfSupEqTop, baseChange_tmul, subtype_apply, coe_toBaseChangeInf]

end Submodule
