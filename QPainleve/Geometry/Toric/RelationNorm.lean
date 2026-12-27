/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.ChargeNorm
public import QPainleve.Analysis.SpecialFunctions.Trigonometric.PolarAngle

/-!
# The oriented relation norm of a charge family

The chosen lattice basis fixes the orientation. The polar angle gives a canonical
positive cut before a fan is chosen, with repeated labels at the same position.
-/

public noncomputable section

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)

local notation "coord" x => (Int.castRingHom ℝ) ∘ b.equivFun x

/-- Polar angle in an oriented integral basis. -/
def chargeAngle (x : N) : ℝ := polarAngle (coord x)

/-- Real coordinates used to take the polar angle. -/
theorem chargeAngle_def (x : N) : chargeAngle b x = polarAngle (coord x) := (rfl)

/-- A pair of coordinates has the same determinant as in the marked lattice. -/
theorem detDualEquiv_realCoords (x y : N) :
    (Pi.basisFun ℝ (Fin 2)).detDualEquiv (coord x) (coord y) = b.detDualEquiv x y := by
  rw [(Int.castRingHom ℝ).map_detDualEquiv_pi_basisFun,
    ← b.detDualEquiv_map b.equivFun]
  have hb : b.map b.equivFun = Pi.basisFun ℤ (Fin 2) := by
    ext i
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [hb]
  rfl

variable [Fintype ι] (v : ι → N)

/-- The norm on the charge kernel, with positive angular order determined by the basis. -/
def relationNorm : QuadraticForm ℤ (Fintype.linearCombination ℤ v).ker :=
  orderedRelationNorm b v (chargeAngle b ∘ v)

/-- The intrinsic relation form is the restriction in positive angular order. -/
theorem relationNorm_def :
    relationNorm b v = orderedRelationNorm b v (chargeAngle b ∘ v) := (rfl)

/-- Evaluate the relation norm using the angular positions of the charges. -/
@[simp] theorem relationNorm_apply (x : (Fintype.linearCombination ℤ v).ker) :
    relationNorm b v x = chargeNorm b v (chargeAngle b ∘ v) x.val :=
  orderedRelationNorm_apply b v _ x

end QPainleve.Toric
