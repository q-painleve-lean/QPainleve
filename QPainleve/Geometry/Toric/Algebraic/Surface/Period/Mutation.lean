/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Period.Transport
public import QPainleve.Algebra.Cluster.ChargeKernel.Family
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Period.Localization

/-!
# The elementary mutation of marked parameters

Transports boundary center parameters across an elementary toric mutation and verifies
compatibility with torus translations and admissibility of the resulting period characters.
-/

public noncomputable section

open Multiplicative TauCeti TauCeti.SplitTorus QPainleve.Cluster
open scoped Int

namespace QPainleve.Toric

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  (E : Matrix ι ι ℤ) (k : ι) (t : ι → Rˣ)

local notation "B" => chargeMutationEquiv E k

@[simp] theorem transportCenters_mutation_self :
    transportCenters (B).toLinearMap t k = (t k)⁻¹ := by
  rw [transportCenters_apply, LinearEquiv.coe_toLinearMap, chargeMutationEquiv_single_self,
    torusCharacter_neg, torusCharacter_single, zpow_one, Pi.neg_apply]
  change -(-(t k)⁻¹) = _
  rw [neg_neg]

theorem transportCenters_mutation_of_ne {i : ι} (hi : i ≠ k) :
    transportCenters (B).toLinearMap t i = t i * (-t k) ^ (-E k i)⁺ := by
  rw [transportCenters_apply, LinearEquiv.coe_toLinearMap, chargeMutationEquiv_single_of_ne _ _ hi,
    torusCharacter_add, torusCharacter_zsmul, torusCharacter_single, torusCharacter_single,
    zpow_one, zpow_one, Pi.neg_apply, Pi.neg_apply, neg_mul, neg_neg]

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  {N : Type*} [AddCommGroup N] (ω : LinearMap.BilinForm ℤ N) (v : ι → N)
  (k : ι) (t : ι → Rˣ)

local notation "L" => Fintype.linearCombination ℤ v
local notation "M" => chargeMutationEquiv (chargeExchangeMatrix ω L) k

variable (d : (Fintype.linearCombination ℤ v).ker)

/-- Mutation preserves the signed period, hence also the multiplier at the
distinguished weight. -/
@[simp↓] theorem periodMap_mutation :
    periodMap (mutatedCharges ω v k) (transportCenters (M).toLinearMap t)
      (ofAdd ((mutationRelations ω v k).symm d)) = periodMap v t (ofAdd d) :=
  periodMap_transportCenters (M).toLinearMap t ((mutationRelations ω v k).symm d) d (by
    rw [LinearEquiv.coe_toLinearMap, ← coe_mutationRelations, LinearEquiv.apply_symm_apply])

/-- Changing the torus origin acts by the same character after mutation. -/
theorem transportCenters_mutation_translate (γ : Multiplicative N →* Rˣ) :
    transportCenters (M).toLinearMap ((fun i ↦ γ (ofAdd (v i))) * t) =
      (fun i ↦ γ (ofAdd (mutatedCharges ω v k i))) * transportCenters (M).toLinearMap t := by
  simpa only [mutatedCharges_def, chargeMutation_apply, LinearEquiv.coe_toLinearMap] using
    transportCenters_translate (M).toLinearMap t v γ

open QPainleve.CharacterTorus.Period in
/-- Admissibility is invariant for any root set transported by the marking. -/
theorem admissible_mutation_iff (roots : Set (Fintype.linearCombination ℤ v).ker) :
    Admissible ((mutationRelations ω v k).symm d)
      ((mutationRelations ω v k).symm '' roots)
      (periodMap (mutatedCharges ω v k) (transportCenters (M).toLinearMap t)) ↔
      Admissible d roots (periodMap v t) :=
  admissible_image_iff (periodMap_mutation ω v k t)

end

end QPainleve.Toric
