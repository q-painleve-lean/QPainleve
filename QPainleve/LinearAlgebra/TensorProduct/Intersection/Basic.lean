/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Pure.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import QPainleve.LinearAlgebra.TensorProduct.Preimage
import TauCeti.LinearAlgebra.Submodule.Transversality
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Recomputed intersections under base change

The canonical comparison for a pair of submodules is natural in the ambient module.
Cancellation of a scalar extension transports the intersection of the new
submodules, even when the original intersection does not commute with extension.
Vanishing can therefore be tested after a pure extension, including
for infinitely many submodules.
-/

public section

open TensorProduct

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S] (P Q : Submodule R M)

/-- Send a common element to the intersection of the extended images. -/
noncomputable def toBaseChangeInf : ↥(P ⊓ Q) →ₗ[R] ↥(P.baseChange S ⊓ Q.baseChange S) :=
  ((TensorProduct.mk R S M 1).comp (P ⊓ Q).subtype).codRestrict
    ((P.baseChange S ⊓ Q.baseChange S).restrictScalars R) fun x ↦
      ⟨tmul_mem_baseChange_of_mem 1 x.property.1, tmul_mem_baseChange_of_mem 1 x.property.2⟩

@[simp] theorem coe_toBaseChangeInf (x : ↥(P ⊓ Q)) :
    (toBaseChangeInf S P Q x).val = (1 : S) ⊗ₜ[R] x.val := by rfl

end Submodule

open Submodule LinearMap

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

section

variable {ι : Sort*} {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S] {P : ι → Submodule R M}

/-- An intersection formula for tensor images over the original ring
also computes the intersection of the extended submodules. -/
theorem baseChange_eq_iInf_of_range_lTensor_eq_iInf {ι : Sort*} {R W S : Type*}
    [CommSemiring R] [AddCommMonoid W] [Module R W] [Semiring S] [Algebra R S]
    {Q : Submodule R W} {P : ι → Submodule R W}
    (h : range (Q.subtype.lTensor S) = ⨅ i, range ((P i).subtype.lTensor S)) :
    Q.baseChange S = ⨅ i, (P i).baseChange S := by
  ext x
  simpa only [Submodule.baseChange, mem_iInf, mem_range, LinearMap.baseChange_eq_lTensor] using
    SetLike.ext_iff.mp h x

local notation "L" => (⨅ i, P i)

/-- The tensor of an embedded intersection is the recomputed intersection
whenever the two image submodules agree. -/
noncomputable def iInfEquivOfEq (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) :
    S ⊗[R] ↥L ≃ₗ[S] ↥(⨅ i, (P i).baseChange S) :=
  ((L).baseChangeEquivOfInjective hi).trans (LinearEquiv.ofEq _ _ he)

@[simp] theorem iInfEquivOfEq_tmul (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) (s : S) (x : ↥L) :
    (iInfEquivOfEq S he hi (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val := by
  simp [iInfEquivOfEq]

/-- Tensors with first factor one determine the intersection comparison. -/
theorem eq_iInfEquivOfEq (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S))
    (e : S ⊗[R] ↥L ≃ₗ[S] ↥(⨅ i, (P i).baseChange S))
    (h : ∀ x, (e ((1 : S) ⊗ₜ[R] x)).val = (1 : S) ⊗ₜ[R] x.val) :
    e = iInfEquivOfEq S he hi := by
  apply LinearEquiv.toLinearMap_injective
  ext x
  simp [h]

@[simp] theorem subtype_comp_iInfEquivOfEq (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) :
    (⨅ i, (P i).baseChange S).subtype ∘ₗ (iInfEquivOfEq S he hi).toLinearMap =
      (L).subtype.baseChange S := by
  ext x
  simp

open Module

variable (he : (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S)

include he

/-- Finite generation passes to the intersection as an image, even if tensoring
does not preserve its inclusion. -/
theorem finite_iInf_baseChange_of_eq [Module.Finite R (⨅ i, P i : Submodule R M)] :
    Module.Finite S ↥(⨅ i, (P i).baseChange S) := by
  rw [← he]
  exact Module.Finite.range ((⨅ i, P i).subtype.baseChange S)

/-- Projectivity passes to the intersection if its inclusion stays injective. -/
theorem projective_iInf_baseChange_of_eq
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S))
    [Projective R (⨅ i, P i : Submodule R M)] :
    Projective S ↥(⨅ i, (P i).baseChange S) :=
  Projective.of_equiv (iInfEquivOfEq S he hi)

end

section

open LinearMap Function

variable {ι : Sort*} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → Submodule R M} (S : Type*) [Ring S] [Algebra R S]

local notation "H" => (⨅ i, P i)
local notation "U" => (⨅ i, Submodule.baseChange S (P i))

/-- The canonical identification with the recomputed intersection carries
every further condition transverse to the original intersection to its
restriction after scalar extension. The coefficient algebra need not be flat. -/
theorem comap_iInfEquivOfEq_of_sup_eq_top
    (he : (H).baseChange S = U) (hi : Injective ((H).subtype.lTensor S))
    {W : Submodule R M} (h : (H) ⊔ W = ⊤) :
    ((W.baseChange S).comap (U).subtype).comap (iInfEquivOfEq S he hi).toLinearMap =
      (W.comap (H).subtype).baseChange S := by
  rw [← comap_comp, subtype_comp_iInfEquivOfEq,
    baseChange_comap_of_surjective_mkQ_comp S W _ (by
    rw [surjective_mkQ_comp_subtype_iff, codisjoint_iff, sup_comm]
    exact h)]

end

section

variable {ι : Sort*} {R S T M : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [AddCommMonoid M] [Module R M] [Algebra R S] [Algebra S T] [Algebra R T]
  [IsScalarTower R S T]

/-- Recomputing an intersection after two extensions agrees with recomputing
it after the composite. No preservation of the original intersection is needed. -/
theorem map_cancelBaseChange_iInf_baseChange (U : ι → Submodule R M) :
    (⨅ i, ((U i).baseChange S).baseChange T).map
      (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap =
      ⨅ i, (U i).baseChange T := by
  let e := AlgebraTensorModule.cancelBaseChange R S T T M
  refine ((orderIsoMapComap e).map_iInf _).trans ?_
  exact iInf_congr fun i ↦ map_cancelBaseChange_baseChange_baseChange (U i) T

end

variable {R S T M : Type*} [CommSemiring R] [CommRing S] [CommRing T] [AddCommMonoid M]
    [Module R M] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- A pure extension detects containment of a recomputed intersection in an
extended submodule. The family need not be finite. -/
theorem iInf_baseChange_le_of_tower {ι : Sort*} (hp : (Algebra.linearMap S T).IsPure)
    {U : ι → Submodule R M} {W : Submodule R M}
    (h : (⨅ i, (U i).baseChange T) ≤ W.baseChange T) :
    (⨅ i, (U i).baseChange S) ≤ W.baseChange S := by
  have he : (⨅ i, ((U i).baseChange S).baseChange T) ≤ (W.baseChange S).baseChange T := by
    apply (map_le_map_iff_of_injective
      (AlgebraTensorModule.cancelBaseChange R S T T M).injective _ _).mp
    rw [map_cancelBaseChange_iInf_baseChange, map_cancelBaseChange_baseChange_baseChange]
    exact h
  intro x hx
  apply (one_tmul_mem_baseChange_iff_of_isPure hp _ x).mp
  exact he ((mem_iInf _).mpr fun i ↦ tmul_mem_baseChange_of_mem 1 ((mem_iInf _).mp hx i))

/-- If the intersection vanishes over a pure extension of S, then
it already vanishes over S. The index set can be infinite. -/
theorem iInf_baseChange_eq_bot_of_tower {ι : Sort*}
    (hp : (Algebra.linearMap S T).IsPure)
    {U : ι → Submodule R M} (h : (⨅ i, (U i).baseChange T) = ⊥) :
    (⨅ i, (U i).baseChange S) = ⊥ := by
  apply eq_bot_iff.mpr
  rw [← baseChange_bot (R := R) (M := M) S]
  apply iInf_baseChange_le_of_tower hp
  rw [baseChange_bot, h]

/-- Compatibility of a finite intersection with extension to S may be
checked after any faithfully flat extension of S. -/
theorem baseChange_iInf_eq_iff_of_tower {ι : Type*} [Finite ι] [Module.FaithfullyFlat S T]
    (U : ι → Submodule R M) :
    (⨅ i, U i).baseChange S = ⨅ i, (U i).baseChange S ↔
      (⨅ i, U i).baseChange T = ⨅ i, (U i).baseChange T := by
  constructor
  · intro h
    have he := congrArg (Submodule.baseChange T) h
    rw [baseChange_iInf_of_flat T] at he
    rw [← map_cancelBaseChange_baseChange_baseChange (K := S),
      ← map_cancelBaseChange_iInf_baseChange (S := S), he]
  · intro h
    exact le_antisymm (le_iInf fun i ↦ baseChange_mono S (iInf_le _ i))
      (iInf_baseChange_le_of_tower (Module.FaithfullyFlat.isPure_linearMap S T) h.ge)

end Submodule
