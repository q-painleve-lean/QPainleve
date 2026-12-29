/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Triangle

/-! # The thick subcategory on which a trace pairing gives duality -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped ZeroObject

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  {k : Type*} [CommSemiring k] [Linear k C] {P Q : C}
  (τ : Module.Dual k (P ⟶ Q))

/-- The trace identifies maps from each shift of the object to `Q`
with the dual of maps to that shift from `P`. -/
def hasTraceDuality : ObjectProperty C :=
  fun X ↦ ∀ n : ℤ, Function.Bijective (compPairing τ (X⟦n⟧))

theorem hasTraceDuality_iff (X : C) :
    hasTraceDuality τ X ↔ ∀ n : ℤ, Function.Bijective (compPairing τ (X⟦n⟧)) := Iff.rfl

instance : (hasTraceDuality τ).IsStableUnderRetracts where
  of_retract r h n := bijective_compPairing_of_retract τ (r.map (shiftFunctor C n)) (h n)

instance : (hasTraceDuality τ).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun X h b ↦ bijective_compPairing_of_retract τ
    (((shiftFunctorAdd C a b).app X).symm.retract) (h (a + b))⟩

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]

instance : (hasTraceDuality τ).ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, fun n ↦ ?_⟩
    have hz := (shiftFunctor C n).map_isZero (isZero_zero C)
    have : Subsingleton (P ⟶ (0 : C)⟦n⟧) := ⟨hz.eq_of_tgt⟩
    exact ⟨fun f g _ ↦ hz.eq_of_src f g, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

variable [Pretriangulated C] {l : Type*} [Field l] [Linear l C] (t : Module.Dual l (P ⟶ Q))

instance : (hasTraceDuality t).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ n ↦ by
    have h := Triangle.shift_distinguished _ hT n
    exact bijective_compPairing_of_distTriang t h (h₁ n) (h₃ n)
      (((hasTraceDuality t).le_shift n _ h₁) (1 : ℤ)).surjective
      (((hasTraceDuality t).le_shift n _ h₃) (-1 : ℤ)).injective

instance : (hasTraceDuality t).IsTriangulated where

end CategoryTheory.Linear
