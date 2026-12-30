/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Scalar
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Thick
public import Mathlib.CategoryTheory.Triangulated.Generators

/-! # Testing a trace on the last term of a generating sequence of objects -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Linear

open ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {k : Type*} [CommRing k] [Linear k C]
    {E : Type*} [AddCommGroup E] [Module k E]

/-- At the intermediate objects both graded Hom spaces vanish. Thus it suffices to
test trace duality at the last object to obtain it on the whole thick envelope. -/
theorem triangEnvelope_le_hasTraceDuality_iff_of_consecutive (K : ℤ → C)
    (a : ℤ) (n : ℕ) {d : ℤ} [∀ Y, IsSemisimpleModule k (K (a + n) ⟶ Y)]
    (τ : (K (a + n) ⟶ (K a)⟦d⟧) →ₗ[k] E)
    (hprop : ∀ (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms],
      (∀ m : ℤ, a + 1 ≤ m → m < a + 1 + n → P (K m)) → ∀ m : ℤ, P (K m))
    (horth : ∀ x y : ℤ, x < y → y < x + n → ∀ j : ℤ, Subsingleton (K y ⟶ (K x)⟦j⟧)) :
    (ofObj K).triangEnvelope ≤ hasTraceDuality τ ↔ hasTraceDuality τ (K (a + n)) := by
  rw [triangEnvelope_le_iff, ofObj_le_iff]
  refine ⟨fun h ↦ h _, fun hp ↦ hprop (hasTraceDuality τ) ?_⟩
  intro m hm hm'
  have hm'' : m ≤ a + n := by lia
  rcases hm''.eq_or_lt with rfl | h
  · exact hp
  · exact hasTraceDuality_of_subsingleton τ (horth m _ h (by lia)) (horth a m (by lia) h)

end CategoryTheory.Linear
