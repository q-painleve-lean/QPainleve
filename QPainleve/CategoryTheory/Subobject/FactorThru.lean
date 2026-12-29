/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.FactorThru

/-! # Subobjects determined by factorization -/

public section

namespace CategoryTheory.Subobject

/-- Two subobjects agree if precisely the same arrows factor through them. -/
theorem eq_of_factors_iff {C : Type*} [Category* C] {Y : C} {P Q : Subobject Y}
    (h : ∀ {T : C} (g : T ⟶ Y), P.Factors g ↔ Q.Factors g) : P = Q :=
  le_antisymm (le_of_factors ((h _).mp (factors_self _)))
    (le_of_factors ((h _).mpr (factors_self _)))

end CategoryTheory.Subobject

namespace CategoryTheory

variable {C : Type*} [Category* C] {S T Y : C}

/-- A test arrow factors through a subobject if and only if the
projection in any cartesian model of the inverse image is invertible. -/
theorem IsPullback.factors_iff_isIso_snd {A : Subobject S} {g : T ⟶ S}
    {p : Y ⟶ (A : C)} {q : Y ⟶ T} (H : IsPullback p q A.arrow g) :
    A.Factors g ↔ IsIso q := by
  constructor
  · intro h
    have := H.mono_snd_of_mono
    have : IsSplitEpi q := .mk' ⟨H.lift (A.factorThru g h) (𝟙 T) (by simp),
      H.lift_snd _ _ _⟩
    exact isIso_of_mono_of_isSplitEpi q
  · intro h
    rw [A.factors_iff]
    exact ⟨inv q ≫ p, by change (inv q ≫ p) ≫ A.arrow = g; simp [H.w]⟩

end CategoryTheory
