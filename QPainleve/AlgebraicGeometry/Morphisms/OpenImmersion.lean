/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Subobject.FactorThru

/-! # Factoring through an open immersion -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y T : Scheme.{u}}

/-- Factorization through an open immersion is a condition on the image. -/
@[simp high] theorem IsOpenImmersion.mk_factors_iff (i : X ⟶ Y) [IsOpenImmersion i] (g : T ⟶ Y) :
    (Subobject.mk i).Factors g ↔ Set.range g ⊆ Set.range i := by
  change (∃ l : T ⟶ X, l ≫ i = g) ↔ _
  exact ⟨by rintro ⟨l, rfl⟩; exact Set.range_comp_subset_range l i,
    fun h ↦ ⟨IsOpenImmersion.lift _ _ h, IsOpenImmersion.lift_fac _ _ h⟩⟩

end AlgebraicGeometry
