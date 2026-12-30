/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Scalar
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Thick

/-! # Testing a trace on the last term of a generating sequence of objects -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Linear

open ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {k : Type*} [CommSemiring k] [Linear k C]
    {E : Type*} [AddCommMonoid E] [Module k E]

/-- If all earlier generators in a consecutive block are orthogonal to the trace source
and target, testing duality on the last one suffices for the whole thick envelope.
Over a commutative ring, the triangulated closure hypothesis follows from semisimplicity
of all Hom modules from the source when the trace takes values in a module. -/
theorem triangEnvelope_le_hasTraceDuality_iff_of_consecutive (K : ℤ → C)
    (a : ℤ) (n : ℕ) {Q : C} (τ : (K (a + n) ⟶ Q) →ₗ[k] E)
    [(hasTraceDuality τ).IsTriangulated]
    (hprop : (∀ m : ℤ, a + 1 ≤ m → m < a + 1 + n → hasTraceDuality τ (K m)) →
      ∀ m : ℤ, hasTraceDuality τ (K m))
    (horth : ∀ m : ℤ, a < m → m < a + n →
      (∀ j : ℤ, Subsingleton (K (a + n) ⟶ (K m)⟦j⟧)) ∧
        ∀ j : ℤ, Subsingleton (K m ⟶ Q⟦j⟧)) :
    (ofObj K).triangEnvelope ≤ hasTraceDuality τ ↔ hasTraceDuality τ (K (a + n)) := by
  rw [triangEnvelope_le_iff, ofObj_le_iff]
  refine ⟨fun h ↦ h _, fun hp ↦ hprop ?_⟩
  intro m hm hm'
  have hm'' : m ≤ a + n := by lia
  rcases hm''.eq_or_lt with rfl | h
  · exact hp
  · obtain ⟨hl, hr⟩ := horth m (by lia) h
    exact hasTraceDuality_of_subsingleton τ hl hr

end CategoryTheory.Linear
