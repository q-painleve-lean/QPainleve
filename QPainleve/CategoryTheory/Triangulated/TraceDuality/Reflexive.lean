/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Shift
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The covariant side of a reflexive trace pairing -/

public noncomputable section

namespace CategoryTheory.Linear.hasTraceDuality

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    {R : Type*} [CommSemiring R] [Linear R C] {P E X Y : C} {d : ℤ}
    {τ : (P ⟶ E⟦d⟧) →ₗ[R] R} (hX : hasTraceDuality τ X) (n : ℤ)
    [(shiftFunctor C (d - n)).Additive] [(shiftFunctor C (d - n)).Linear R]
    [Module.IsReflexive R (P ⟶ X⟦d - n⟧)]

/-- Transpose the trace pairing in complementary degrees. -/
def covariantHomShiftEquivDual : (P ⟶ X⟦d - n⟧) ≃ₗ[R] Module.Dual R (X ⟶ E⟦n⟧) :=
  (Module.evalEquiv R _).trans (hX.homShiftEquivDual n).dualMap

@[simp] theorem covariantHomShiftEquivDual_apply (a : P ⟶ X⟦d - n⟧) (b : X ⟶ E⟦n⟧) :
    hX.covariantHomShiftEquivDual n a b =
      τ (a ≫ b⟦d - n⟧' ≫ (shiftFunctorAdd' C n (d - n) d (by lia)).inv.app E) :=
  hX.homShiftEquivDual_apply n b a

@[simp] theorem covariantHomShiftEquivDual_apply_symm_apply (φ : Module.Dual R (X ⟶ E⟦n⟧))
    (b : X ⟶ E⟦n⟧) :
    τ ((hX.covariantHomShiftEquivDual n).symm φ ≫ b⟦d - n⟧' ≫
      (shiftFunctorAdd' C n (d - n) d (by lia)).inv.app E) = φ b := by
  rw [← hX.covariantHomShiftEquivDual_apply, LinearEquiv.apply_symm_apply]

theorem covariantHomShiftEquivDual_naturality [Module.IsReflexive R (P ⟶ Y⟦d - n⟧)]
    (hY : hasTraceDuality τ Y) (f : X ⟶ Y) (a : P ⟶ X⟦d - n⟧) (b : Y ⟶ E⟦n⟧) :
    hY.covariantHomShiftEquivDual n (a ≫ f⟦d - n⟧') b =
      hX.covariantHomShiftEquivDual n a (f ≫ b) := by
  simp

end CategoryTheory.Linear.hasTraceDuality
