/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.ModuleDescent.Hom
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-! # Maps between modules with canonical descent data -/

public section

open TensorProduct

namespace QPainleve.ModuleDescent

section

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N]

/-- An extended linear map commutes with the canonical coactions. -/
@[simp]
theorem compatibleHom_baseChange (S : Type*) [CommSemiring S] [Algebra R S] (f : M →ₗ[R] N) :
    (baseChange R S M).CompatibleHom (baseChange R S N) (f.baseChange S) := by
  rw [compatibleHom_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, baseChange_coaction_tmul, baseChange_coaction_tmul,
      LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module.FaithfullyFlat R S]

/-- Invertibility descends with the map. No finiteness of either module is
needed for the lifted equivalence. -/
theorem CompatibleHom.existsUnique_linearEquiv_baseChange_eq
    {g : S ⊗[R] M ≃ₗ[S] S ⊗[R] N}
    (hg : (baseChange R S M).CompatibleHom (baseChange R S N) g.toLinearMap) :
    ∃! f : M ≃ₗ[R] N, f.baseChange R S M N = g := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  let eM := equivDescendedBaseChange R S M
  let eN := equivDescendedBaseChange R S N
  let f : M ≃ₗ[R] N := eM.trans (hg.descendEquiv.trans eN.symm)
  have hf : f.baseChange R S M N = g := by
    rw [← hg.extendEquiv_descendEquiv]
    apply LinearEquiv.toLinearMap_injective
    refine (TensorProduct.isBaseChange R M S).algHom_ext _ _ fun m ↦ ?_
    rw [TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.baseChange_tmul, ← coe_equivDescendedBaseChange_apply R S M m, extendEquiv_coe]
    exact (coe_equivDescendedBaseChange_apply R S N (f m)).symm.trans
      (congrArg Subtype.val (eN.apply_symm_apply _))
  refine ⟨f, hf, fun e he ↦ LinearEquiv.toLinearMap_injective (LinearMap.baseChange_injective
    (by simpa only [← LinearEquiv.coe_baseChange] using
      congrArg LinearEquiv.toLinearMap (he.trans hf.symm)))⟩

end QPainleve.ModuleDescent
