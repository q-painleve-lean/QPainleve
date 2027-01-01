/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Basic
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Unimodular transport of relations

A lattice isomorphism transports the charges and their integral relations.
The induced map preserves the form for any choice of bases on the two lattices.
-/

public noncomputable section

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)
  [Fintype ι] (v : ι → N)

variable {N' : Type*} [AddCommGroup N']

/-- Unimodular transport of all charges identifies the relation lattices
isometrically. In particular reflecting the rays as in duality for toric difference
connections preserves the index with the original multiplicity labels. -/
def relationNormEquiv (e : N ≃ₗ[ℤ] N') (c : Module.Basis (Fin 2) ℤ N') :
    (relationNorm b v).IsometryEquiv (relationNorm c (e ∘ v)) where
  toLinearEquiv := LinearEquiv.ofEq _ _ (by
    have hh : Fintype.linearCombination ℤ (e ∘ v) =
        e.toLinearMap.comp (Fintype.linearCombination ℤ v) :=
      (e.toLinearMap.comp_fintypeLinearCombination v).symm
    rw [hh, e.ker_comp])
  map_app' x := by
    rw [relationNorm_eq (b.map e) _ c, relationNorm_apply, relationNorm_apply]
    simp only [chargeNorm_apply, Function.comp_apply, chargeAngle_map,
      Module.Basis.detDualEquiv_map]
    rfl

@[simp] theorem relationNormEquiv_apply (e : N ≃ₗ[ℤ] N') (c : Module.Basis (Fin 2) ℤ N')
    (x : (Fintype.linearCombination ℤ v).ker) : (relationNormEquiv b v e c x).val = x.val := by
  rfl

@[simp] theorem relationNormEquiv_symm_apply (e : N ≃ₗ[ℤ] N') (c : Module.Basis (Fin 2) ℤ N')
    (x : (Fintype.linearCombination ℤ (e ∘ v)).ker) :
    ((relationNormEquiv b v e c).symm x).val = x.val := by
  rfl

end QPainleve.Toric
