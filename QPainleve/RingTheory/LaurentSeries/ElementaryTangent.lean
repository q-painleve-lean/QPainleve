/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleOrbit.Elementary
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Finite-point contributions to the tangent calculation

In local Smith coordinates, the finite-site condition is elementary at a zero
or at a pole. The power-series lattice of regular frame changes sits inside
the space of admissible perturbations from the two formal frames. We compute
the quotient of these spaces, allowing a common scalar shift of the exponents.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.LaurentSeries

variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
    (s : Set n) (d : n → K⸨X⸩ˣ) {z : K⸨X⸩ˣ}
    (h₁ : ∀ i ∈ s, d i = z * unitX) (h₀ : ∀ i ∉ s, d i = z)

local notation "ι" => IsScalarTower.toAlgHom K K⟦X⟧ K⸨X⸩
local notation "D" => GeneralLinearGroup.diagonal d

include h₁ h₀

/-- At a finite site, the polar class of an admissible variation consists of
a rectangular matrix of scalars. At a pole take `z = unitX⁻¹` and use the
complement of the polar rows for `s`. -/
def finiteTangentQuotientEquiv :
    ((doubleOrbitTangent ι D) ⧸ regularInDoubleOrbit ι D) ≃ₗ[K] Matrix s ↥(sᶜ) K := by
  refine elementaryTangentQuotientEquiv ι s d (PowerSeries.constantCoeffAlgHom K).toLinearMap
    ?_ (t := PowerSeries.X) ?_ h₀ ?_ ?_
  · intro x hx
    rw [HahnSeries.ofPowerSeries_injective (hx.trans (map_zero ι).symm)]
    exact dvd_zero _
  · intro i hi
    rw [h₁ i hi, Units.val_mul, val_unitX]
    exact congrArg (fun y ↦ z.val * y) PowerSeries.coe_X.symm
  · simpa only [Function.Surjective, AlgHom.toLinearMap_apply,
      PowerSeries.constantCoeffAlgHom_apply] using (PowerSeries.constantCoeff_surj (R := K))
  · intro a
    simp [PowerSeries.X_dvd_iff]

/-- In Smith coordinates the allowed off-diagonal principal parts are the
constant terms of the corresponding left-frame entries. -/
@[simp]
theorem finiteTangentQuotientEquiv_leftFrameClass (U : Matrix n n K⟦X⟧) (i : s) (j : ↥(sᶜ)) :
    finiteTangentQuotientEquiv s d h₁ h₀ (leftFrameClass ι D U) i j =
      PowerSeries.constantCoeff (U i j) := by
  erw [finiteTangentQuotientEquiv, elementaryTangentQuotientEquiv_leftFrameClass]
  simp

/-- The finite-site contribution to the tangent length for a block of
multiplicity `w = #s` in rank `r` is `w (r − w)`. -/
theorem finrank_finiteTangentQuotient [Nontrivial K] :
    Module.finrank K ((doubleOrbitTangent ι D) ⧸ regularInDoubleOrbit ι D) =
      Nat.card s * (Fintype.card n - Nat.card s) := by
  classical
  rw [(finiteTangentQuotientEquiv s d h₁ h₀).finrank_eq, Module.finrank_matrix,
    Module.finrank_self, mul_one, Fintype.card_compl_set, Nat.card_eq_fintype_card]

end TauCeti.LaurentSeries
