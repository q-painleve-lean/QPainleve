/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
import QPainleve.RingTheory.Pure.Subquotient
import TauCeti.LinearAlgebra.LinearMap.DomRestrict
import TauCeti.LinearAlgebra.Submodule.Transversality
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Pullback of a spanning pair with one flat quotient -/

public noncomputable section

open LinearMap TensorProduct Function

namespace Submodule

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S] (P Q : Submodule R M)

/-- Send a common element to the intersection of the extended images. -/
def toBaseChangeInf : ↥(P ⊓ Q) →ₗ[R] ↥(P.baseChange S ⊓ Q.baseChange S) :=
  ((TensorProduct.mk R S M 1).comp (P ⊓ Q).subtype).codRestrict
    ((P.baseChange S ⊓ Q.baseChange S).restrictScalars R) fun x ↦
      ⟨tmul_mem_baseChange_of_mem 1 x.property.1, tmul_mem_baseChange_of_mem 1 x.property.2⟩

@[simp] theorem coe_toBaseChangeInf (x : ↥(P ⊓ Q)) :
    (toBaseChangeInf S P Q x).val = (1 : S) ⊗ₜ[R] x.val := by rfl

end

end Submodule

open Submodule

namespace IsBaseChange

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {S : Type*} [CommSemiring S] [Algebra R S] {P Q : Submodule R M}
    (h : IsBaseChange S (toBaseChangeInf S P Q))

/-- The comparison given by the universal property agrees on every
tensor with the ambient extended inclusion. -/
@[simp] theorem coe_equiv_toBaseChangeInf (x : S ⊗[R] ↥(P ⊓ Q)) :
    (h.equiv x).val = (P ⊓ Q).subtype.baseChange S x := by
  have he : (P.baseChange S ⊓ Q.baseChange S).subtype.comp h.equiv.toLinearMap =
      (P ⊓ Q).subtype.baseChange S := by
    refine LinearMap.ext_one_tmul fun y ↦ ?_
    simp [IsBaseChange.equiv_tmul]
  exact LinearMap.congr_fun he x

/-- For a linear map preserving intersections the comparison intertwines
the tensor of the restriction with the extended ambient map. -/
theorem coe_equiv_toBaseChangeInf_map {N : Type*} [AddCommMonoid N] [Module R N]
    {P' Q' : Submodule R N} (h' : IsBaseChange S (toBaseChangeInf S P' Q'))
    (f : M →ₗ[R] N) (hf : ∀ x ∈ P ⊓ Q, f x ∈ P' ⊓ Q') (x : S ⊗[R] ↥(P ⊓ Q)) :
    (h'.equiv ((f.restrict hf).baseChange S x)).val = f.baseChange S (h.equiv x).val := by
  rw [h'.coe_equiv_toBaseChangeInf, h.coe_equiv_toBaseChangeInf, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← baseChange_comp, ← baseChange_comp]
  rfl

end IsBaseChange

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {P Q : Submodule R M}
    (h : P ⊔ Q = ⊤)

include h in
/-- Extension of scalars preserves the intersection of two submodules that span. -/
theorem baseChange_inf_of_sup_eq_top (S : Type*) [Ring S] [Algebra R S] :
    (P ⊓ Q).baseChange S = P.baseChange S ⊓ Q.baseChange S := by
  rw [← ker_baseChange_mkQ_prod_mkQ, ker_baseChange_of_surjective S _
    ((surjective_prod_mkQ_iff P Q).mpr h), ker_prod, ker_mkQ, ker_mkQ]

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
