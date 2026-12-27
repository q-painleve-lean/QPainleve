/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Period.Transport
public import QPainleve.Algebra.Cluster.ChargeKernel.Family
public import QPainleve.Geometry.Toric.CharacterTorus.PeriodLocalization
import QPainleve.LinearAlgebra.Basis.DiagonalTorus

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

@[simp↓] theorem transportShift_mutation_self :
    (B).symm.dotProductContragredient h k = -h k := by
  rw [transportShift_apply]
  simp [dotProduct_neg]

theorem transportShift_mutation_of_ne {i : ι} (hi : i ≠ k) :
    (B).symm.dotProductContragredient h i = h i + (-E k i)⁺ * h k := by
  rw [transportShift_apply, chargeMutationEquiv_single_of_ne _ _ hi, dotProduct_add,
    dotProduct_smul, dotProduct_single, dotProduct_single, mul_one, mul_one, smul_eq_mul]

variable {N : Type*} [AddCommGroup N] (ω : LinearMap.BilinForm ℤ N) (v : ι → N)

local notation "L" => Fintype.linearCombination ℤ v
local notation "M" => chargeMutationEquiv (chargeExchangeMatrix ω L) k

variable (d : (Fintype.linearCombination ℤ v).ker)

/-- Mutation preserves the signed period, hence also the multiplier at the
distinguished weight. -/
@[simp↓] theorem periodMap_mutation :
    periodMap (mutatedCharges ω v k) (transportCenters M t)
      (ofAdd ((mutationRelations ω v k).symm d)) = periodMap v t (ofAdd d) :=
  periodMap_transportCenters M t ((mutationRelations ω v k).symm d) d (by
    rw [← coe_mutationRelations, LinearEquiv.apply_symm_apply])

@[simp↓] theorem transportShift_dotProduct_mutation :
    (M).symm.dotProductContragredient h ⬝ᵥ ((mutationRelations ω v k).symm d).val = h ⬝ᵥ d.val := by
  rw [LinearEquiv.dotProductContragredient_apply_dotProduct, LinearEquiv.symm_symm,
    ← coe_mutationRelations, LinearEquiv.apply_symm_apply]

/-- Changing the torus origin acts by the same character after mutation. -/
theorem transportCenters_mutation_translate (γ : Multiplicative N →* Rˣ) :
    transportCenters M ((fun i ↦ γ (ofAdd (v i))) * t) =
      (fun i ↦ γ (ofAdd (mutatedCharges ω v k i))) * transportCenters M t := by
  let χ := γ.comp (L).toAddMonoidHom.toMultiplicative
  rw [transportCenters_mul]
  congr 1
  funext i
  have he := torusCharacter_of_pi_single χ (M (Pi.single i 1))
  simpa [χ, ← chargeMutation_apply, ← linearCombination_mutatedCharges,
    Fintype.linearCombination_apply_single] using he

open QPainleve.CharacterTorus.Period in
/-- Admissibility is invariant for any root set transported by the marking. -/
theorem admissible_mutation_iff (roots : Set (Fintype.linearCombination ℤ v).ker) :
    Admissible ((mutationRelations ω v k).symm d)
      ((mutationRelations ω v k).symm '' roots)
      (periodMap (mutatedCharges ω v k) (transportCenters M t)) ↔
      Admissible d roots (periodMap v t) := by
  simp only [admissible_iff_isUnit_sub, Set.forall_mem_image, periodMap_mutation]

end QPainleve.Toric
