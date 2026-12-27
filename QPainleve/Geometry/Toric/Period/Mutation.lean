/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Period.Transport
public import QPainleve.Algebra.Cluster.ChargeKernel.Basic
public import QPainleve.Geometry.Toric.CharacterTorus.PeriodLocalization
import TauCeti.LinearAlgebra.Pi

/-! # The elementary mutation of marked parameters -/

public noncomputable section

open Multiplicative TauCeti TauCeti.SplitTorus QPainleve.Cluster
open scoped Int

namespace QPainleve.Toric

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  (E : Matrix ι ι ℤ) (k : ι) (t : ι → Rˣ) (h : ι → ℤ)

local notation "B" => chargeMutationEquiv E k

@[simp] theorem transportCenters_mutation_self :
    transportCenters B t k = (t k)⁻¹ := by
  rw [transportCenters_apply, chargeMutationEquiv_single_self, torusCharacter_neg,
    torusCharacter_single, zpow_one, Pi.neg_apply]
  change -(-(t k)⁻¹) = _
  rw [neg_neg]

theorem transportCenters_mutation_of_ne {i : ι} (hi : i ≠ k) :
    transportCenters B t i = t i * (-t k) ^ (-E k i)⁺ := by
  rw [transportCenters_apply, chargeMutationEquiv_single_of_ne _ _ hi, torusCharacter_add,
    torusCharacter_zsmul, torusCharacter_single, torusCharacter_single, zpow_one, zpow_one,
    Pi.neg_apply,
    Pi.neg_apply, neg_mul, neg_neg]

@[simp] theorem transportShift_mutation_self :
    transportShift B h k = -h k := by
  simp [transportShift_apply, dotProduct_neg]

theorem transportShift_mutation_of_ne {i : ι} (hi : i ≠ k) :
    transportShift B h i = h i + (-E k i)⁺ * h k := by
  rw [transportShift_apply, chargeMutationEquiv_single_of_ne _ _ hi, dotProduct_add,
    dotProduct_smul, dotProduct_single, dotProduct_single, mul_one, mul_one, smul_eq_mul]

variable {N : Type*} [AddCommGroup N] (ω : LinearMap.BilinForm ℤ N) (v : ι → N)

local notation "L" => Fintype.linearCombination ℤ v
local notation "M" => chargeMutationEquiv (chargeExchangeMatrix ω L) k

/-- The mutated list of charges, read on the standard generators. -/
def mutatedCharges (k i : ι) : N :=
  chargeMutation ω L k (Pi.single i 1)

@[simp] theorem mutatedCharges_self : mutatedCharges ω v k k = -v k := by
  simp [mutatedCharges, chargeMutation_single_self]

theorem mutatedCharges_of_ne (hω : ω.IsAlt) {i : ι} (hi : i ≠ k) :
    mutatedCharges ω v k i = v i + (ω (v i) (v k))⁺ • v k := by
  simp [mutatedCharges, chargeMutation_single_of_ne ω hω _ hi, chargeExchangeMatrix_apply]

@[simp] theorem linearCombination_mutatedCharges :
    Fintype.linearCombination ℤ (mutatedCharges ω v k) = chargeMutation ω L k :=
  (LinearMap.eq_fintypeLinearCombination_single _).symm

/-- Identify the new relation lattice with the old one via the change of marking. -/
def mutationRelations (k : ι) :
    (Fintype.linearCombination ℤ (mutatedCharges ω v k)).ker ≃ₗ[ℤ] (L).ker :=
  (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (linearCombination_mutatedCharges k ω v))).trans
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

/-- Mutation preserves the signed period, hence also the multiplier at the
distinguished weight. -/
@[simp↓] theorem periodMap_mutation :
    periodMap (mutatedCharges ω v k) (transportCenters M t)
      (ofAdd ((mutationRelations ω v k).symm d)) = periodMap v t (ofAdd d) :=
  periodMap_transportCenters M t ((mutationRelations ω v k).symm d) d (by
    rw [← coe_mutationRelations, LinearEquiv.apply_symm_apply])

@[simp↓] theorem transportShift_dotProduct_mutation :
    transportShift M h ⬝ᵥ ((mutationRelations ω v k).symm d).val = h ⬝ᵥ d.val := by
  rw [transportShift_dotProduct, ← coe_mutationRelations, LinearEquiv.apply_symm_apply]

theorem mutationRelations_symm_apply_of_ne {i : ι} (hi : i ≠ k) :
    ((mutationRelations ω v k).symm d).val i = d.val i := by
  rw [coe_mutationRelations_symm, chargeMutationEquiv_apply_of_ne _ hi]

/-- At the chosen label the new weight is the positive transverse degree
minus the old weight. -/
@[simp] theorem mutationRelations_symm_apply_self (hω : ω.IsAlt) :
    ((mutationRelations ω v k).symm d).val k =
      (∑ i, (ω (v i) (v k))⁺ * d.val i) - d.val k := by
  rw [coe_mutationRelations_symm, chargeMutationEquiv_apply_self, sub_eq_neg_add,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp [chargeExchangeMatrix_apply, hω.self_eq_zero, hω.neg_eq]

/-- Changing the torus origin acts by the same character after mutation. -/
theorem transportCenters_mutation_translate (γ : Multiplicative N →* Rˣ) :
    transportCenters M ((fun i ↦ γ (ofAdd (v i))) * t) =
      (fun i ↦ γ (ofAdd (mutatedCharges ω v k i))) * transportCenters M t := by
  let χ := γ.comp (L).toAddMonoidHom.toMultiplicative
  have he : (fun i ↦ γ (ofAdd (v i))) = freeAbelianPiCharEquiv χ := by
    funext i
    rw [freeAbelianPiCharEquiv_apply]
    change _ = γ (ofAdd (L (Pi.single i 1)))
    simp
  funext i
  rw [he, transportCenters_apply, ← mul_neg, torusCharacter_mul,
    torusCharacter_def, ← freeAbelianPiCharEquiv_symm_apply_ofAdd,
    MulEquiv.symm_apply_apply, Pi.mul_apply, transportCenters_apply, mul_neg,
    mutatedCharges, chargeMutation_apply]
  rfl

open QPainleve.CharacterTorus.Period in
/-- Admissibility is invariant for any root set transported by the marking. -/
theorem admissible_mutation_iff (roots : Set (Fintype.linearCombination ℤ v).ker) :
    Admissible ((mutationRelations ω v k).symm d)
      ((mutationRelations ω v k).symm '' roots)
      (periodMap (mutatedCharges ω v k) (transportCenters M t)) ↔
      Admissible d roots (periodMap v t) := by
  simp only [admissible_iff_isUnit_sub, Set.forall_mem_image, periodMap_mutation]

end QPainleve.Toric
