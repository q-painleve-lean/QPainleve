/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic

/-!
# Restriction to total exceptional divisors and their differences

The formulas compute the Euler characteristic and degree on the closed
subscheme, with no reducedness or irreducibility condition on the divisor.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
  (k : Type u) [Field k] [X.Over (Spec (.of k))]

local notation "Pic" Z:arg => Additive (LineBundleClass Z)

variable [IsProper (X ↘ Spec (.of k))] (hT : IsRegularPointTower X T)
  [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
  {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier) [I.subscheme.IsProjectiveOver k]
  (hdim : topologicalKrullDim I.subscheme < 2)

include hdim

/-- Euler characteristic of the restriction to a total exceptional divisor. -/
theorem eulerCharBelow_pullback_of_exceptionalClass {i : Fin n}
    (hi : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i)
    (a : Pic X × (Fin n → ℤ)) :
    eulerCharBelow k (pullback I.subschemeι (T.picardHom a).toMul) 2 =
      (hT.centreResidueDegree k i : ℤ) * (1 - a.2 i) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  rw [← hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k (n := 2) hdim,
    ← hT.eulerCharBelow_sub_div_exceptionalClass k a i (N := 3) le_rfl, ← hi, div_inv_eq_mul]

/-- Euler characteristic of the restriction to a difference of total exceptional classes. -/
theorem eulerCharBelow_pullback_of_exceptionalClass_div {i j : Fin n}
    (hne : i ≠ j)
    (hi : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i / T.exceptionalClass j)
    (a : Pic X × (Fin n → ℤ)) :
    eulerCharBelow k (pullback I.subschemeι (T.picardHom a).toMul) 2 =
      (hT.centreResidueDegree k i : ℤ) * (1 - a.2 i) +
      (hT.centreResidueDegree k j : ℤ) * a.2 j := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  rw [← hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k (n := 2) hdim,
    ← hT.eulerCharBelow_sub_div_exceptionalClass_div k a hne (N := 3) le_rfl,
    ← hi, div_inv_eq_mul]

/-- The degree on the total transform reads a single exceptional coefficient. -/
theorem intersectionNumber_of_exceptionalClass {i : Fin n}
    (hi : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i)
    (a : Pic X × (Fin n → ℤ)) :
    intersectionNumber k I.subschemeι (T.picardHom a).toMul =
      -(hT.centreResidueDegree k i : ℤ) * a.2 i := by
  have he := hT.eulerCharBelow_pullback_of_exceptionalClass k hI hdim hi
  have hz := he 0
  simp only [map_zero, toMul_zero, pullback_one, Prod.snd_zero, Pi.zero_apply] at hz
  rw [intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub, he, hz]
  ring

/-- On a difference of two total transforms, degree is the corresponding
difference of the two weighted degrees. -/
theorem intersectionNumber_of_exceptionalClass_div {i j : Fin n}
    (hne : i ≠ j)
    (hi : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i / T.exceptionalClass j)
    (a : Pic X × (Fin n → ℤ)) :
    intersectionNumber k I.subschemeι (T.picardHom a).toMul =
      (hT.centreResidueDegree k j : ℤ) * a.2 j -
      (hT.centreResidueDegree k i : ℤ) * a.2 i := by
  have he := hT.eulerCharBelow_pullback_of_exceptionalClass_div k hI hdim hne hi
  have hz := he 0
  simp only [map_zero, toMul_zero, pullback_one, Prod.snd_zero, Pi.zero_apply] at hz
  rw [intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub, he, hz]
  ring

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
