/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.FactorThru

/-! # Factorization through a subobject by a cartesian test -/

public section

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

/-- Test the order on a represented subobject by the original mono. -/
theorem Subobject.mk_le_iff_factors {A : Subobject S} (g : T ⟶ S) [Mono g] :
    Subobject.mk g ≤ A ↔ A.Factors g :=
  ⟨fun h ↦ factors_of_le _ h (mk_factors_self g),
    fun h ↦ mk_le_of_comm (A.factorThru g h) (A.factorThru_arrow g h)⟩

end CategoryTheory
