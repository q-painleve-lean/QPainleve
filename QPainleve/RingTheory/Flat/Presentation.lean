/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Testing flatness of a finitely presented quotient on one field -/

public section

open IsLocalRing

variable {R M N P : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- For a local map to a field, testing injectivity after extension
to the field is equivalent to testing on the closed fibre. -/
theorem LinearMap.injective_lTensor_iff_residueField (f : M →ₗ[R] N)
    (K : Type*) [Field K] [Algebra R K] [IsLocalHom (algebraMap R K)] :
    Function.Injective (f.lTensor K) ↔ Function.Injective (f.lTensor (ResidueField R)) := by
  let : Algebra (ResidueField R) K := (ResidueField.lift (algebraMap R K)).toAlgebra
  have : IsScalarTower R (ResidueField R) K :=
    IsScalarTower.of_algebraMap_eq' (ResidueField.lift_comp_residue _).symm
  rw [← f.injective_lTensor_baseChange_iff (ResidueField R) K,
    Module.FaithfullyFlat.lTensor_injective_iff_injective, LinearMap.baseChange_eq_lTensor]

/-- A presentation with flat middle term and finitely presented quotient
need not have finitely many generators or relations in this presentation.
Injectivity on one extension of the residue field still forces freeness. -/
theorem Function.Exact.free_of_injective_lTensor [Module.Flat R N]
    [Module.FinitePresentation R P] (h : Function.Exact f g) (hg : Function.Surjective g)
    (K : Type*) [Field K] [Algebra R K] [IsLocalHom (algebraMap R K)]
    (hf : Function.Injective (f.lTensor K)) :
    Module.Free R P := by
  apply Module.free_of_maximalIdeal_rTensor_injective
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  exact lTensor_injective_of_exact_of_exact_of_rTensor_injective
    h hg (LinearMap.exact_subtype_mkQ (maximalIdeal R)) (Submodule.mkQ_surjective _)
    ((f.lTensor_inj_iff_rTensor_inj _).mp ((f.injective_lTensor_iff_residueField K).mp hf))
    (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
