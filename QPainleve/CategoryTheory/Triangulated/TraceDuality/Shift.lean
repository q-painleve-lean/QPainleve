/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Basic
public import QPainleve.CategoryTheory.Linear.Shift

/-! # Duality with complementary shifts induced by a trace -/

public noncomputable section

namespace CategoryTheory.Linear.hasTraceDuality

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  {k : Type*} [CommSemiring k] [Linear k C]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor C i).Linear k]
  {E : Type*} [AddCommMonoid E] [Module k E] {P Q X Y : C} {d : ℤ} {τ : (P ⟶ Q⟦d⟧) →ₗ[k] E}
  (hX : hasTraceDuality τ X) (hY : hasTraceDuality τ Y) (n : ℤ)

/-- A trace in degree `d` pairs morphisms in complementary degrees. -/
def homShiftEquivDual : (X ⟶ Q⟦n⟧) ≃ₗ[k] ((P ⟶ X⟦d - n⟧) →ₗ[k] E) :=
  (homShiftSourceEquiv k X Q n (d - n) d (by lia)).trans
    (LinearEquiv.ofBijective _ ((hasTraceDuality_iff τ X).mp hX (d - n)))

@[simp] theorem homShiftEquivDual_apply (f : X ⟶ Q⟦n⟧) (g : P ⟶ X⟦d - n⟧) :
    hX.homShiftEquivDual n f g =
      τ (g ≫ f⟦d - n⟧' ≫ (shiftFunctorAdd' C n (d - n) d (by lia)).inv.app Q) := by
  simp [homShiftEquivDual]

@[simp] theorem homShiftEquivDual_apply_symm_apply (φ : ((P ⟶ X⟦d - n⟧) →ₗ[k] E))
    (g : P ⟶ X⟦d - n⟧) :
    τ (g ≫ ((hX.homShiftEquivDual n).symm φ)⟦d - n⟧' ≫
      (shiftFunctorAdd' C n (d - n) d (by lia)).inv.app Q) = φ g := by
  rw [← hX.homShiftEquivDual_apply, LinearEquiv.apply_symm_apply]

/-- Naturality in the object at which the pairing is evaluated. -/
theorem homShiftEquivDual_comp (u : X ⟶ Y) (f : Y ⟶ Q⟦n⟧) :
    hX.homShiftEquivDual n (u ≫ f) =
      LinearMap.lcomp k E (rightComp k P (u⟦d - n⟧')) (hY.homShiftEquivDual n f) := by
  ext g
  change _ = hY.homShiftEquivDual n f (g ≫ u⟦d - n⟧')
  simp

end CategoryTheory.Linear.hasTraceDuality
