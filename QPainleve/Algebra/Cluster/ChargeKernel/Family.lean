/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Cluster.ChargeKernel.Basic
import TauCeti.LinearAlgebra.Pi

/-!
# Mutation of a family of charges

The change of basis identifies the old and new kernels of the charge maps.
It fixes the coordinates away from the pivot, and at the pivot it subtracts
the old coordinate from the total positive transverse degree.
-/

public noncomputable section

open scoped Int

namespace QPainleve.Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : Type*} [AddCommGroup N] (ω : LinearMap.BilinForm ℤ N) (v : ι → N) (k : ι)

local notation "L" => Fintype.linearCombination ℤ v
local notation "M" => chargeMutationEquiv (chargeExchangeMatrix ω L) k

/-- The mutated list of charges, read on the standard generators. -/
def mutatedCharges (i : ι) : N :=
  chargeMutation ω L k (Pi.single i 1)

theorem mutatedCharges_def (i : ι) :
    mutatedCharges ω v k i = chargeMutation ω L k (Pi.single i 1) := by
  rw [mutatedCharges]

@[simp] theorem mutatedCharges_self : mutatedCharges ω v k k = -v k := by
  simp [mutatedCharges_def, chargeMutation_single_self]

theorem mutatedCharges_of_ne (hω : ω.IsAlt) {i : ι} (hi : i ≠ k) :
    mutatedCharges ω v k i = v i + (ω (v i) (v k))⁺ • v k := by
  simp [mutatedCharges_def, chargeMutation_single_of_ne ω hω _ hi, chargeExchangeMatrix_apply]

@[simp] theorem linearCombination_mutatedCharges :
    Fintype.linearCombination ℤ (mutatedCharges ω v k) = chargeMutation ω L k :=
  (LinearMap.eq_fintypeLinearCombination_single _).symm

/-- Identify the new relation lattice with the old one via the change of marking. -/
def mutationRelations :
    (Fintype.linearCombination ℤ (mutatedCharges ω v k)).ker ≃ₗ[ℤ] (L).ker :=
  (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (linearCombination_mutatedCharges ω v k))).trans
    (chargeKernelMutation ω L k)

variable (d : (Fintype.linearCombination ℤ v).ker)

@[simp] theorem coe_mutationRelations
    (x : (Fintype.linearCombination ℤ (mutatedCharges ω v k)).ker) :
    (mutationRelations ω v k x).val = M x.val := by
  rw [mutationRelations, LinearEquiv.trans_apply, coe_chargeKernelMutation_apply,
    LinearEquiv.coe_ofEq_apply]

@[simp] theorem coe_mutationRelations_symm :
    ((mutationRelations ω v k).symm d).val = M d.val := by
  rw [mutationRelations, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, coe_chargeKernelMutation_symm_apply]

/-- Pairing the transported shift with a transported relation recovers the original pairing. -/
@[simp↓] theorem dotProduct_mutationRelations_symm (h : ι → ℤ) :
    (M).symm.dotProductContragredient h ⬝ᵥ ((mutationRelations ω v k).symm d).val = h ⬝ᵥ d.val := by
  rw [coe_mutationRelations_symm]
  exact LinearEquiv.dotProductContragredient_apply_dotProduct_apply _ _ _

/-- At the chosen label the new weight is the positive transverse degree
minus the old weight. -/
@[simp↓] theorem mutationRelations_symm_apply_self (hω : ω.IsAlt) :
    ((mutationRelations ω v k).symm d).val k =
      (∑ i, (ω (v i) (v k))⁺ * d.val i) - d.val k := by
  rw [coe_mutationRelations_symm, chargeMutationEquiv_apply_self, sub_eq_neg_add,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp [chargeExchangeMatrix_apply, hω.self_eq_zero, hω.neg_eq]

end QPainleve.Cluster
