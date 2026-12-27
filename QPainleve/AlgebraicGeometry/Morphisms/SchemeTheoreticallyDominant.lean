/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Comparing schemes by schematically dominant markings

A common schematically dense source detects mutual inverses between separated models.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Two maps of separated schemes over the same base that respect schematically
dominant markings in opposite directions are mutually inverse. -/
theorem isIso_of_isSchemeTheoreticallyDominant_comparisons {U W W' S : Scheme.{u}}
    (a : U ⟶ W) (b : U ⟶ W') [IsSchemeTheoreticallyDominant a] [IsSchemeTheoreticallyDominant b]
    (s : W ⟶ S) (t : W' ⟶ S) [IsSeparated s] [IsSeparated t]
    (f : W ⟶ W') (g : W' ⟶ W) (hf : f ≫ t = s) (hg : g ≫ s = t)
    (h₁ : a ≫ f = b) (h₂ : b ≫ g = a) : IsIso f := by
  refine ⟨g, ?_, ?_⟩
  · apply TauCeti.ext_of_isSchemeTheoreticallyDominant a s
    · rw [Category.assoc, hg, hf, Category.id_comp]
    rw [← Category.assoc, h₁, h₂, Category.comp_id]
  · apply TauCeti.ext_of_isSchemeTheoreticallyDominant b t
    · rw [Category.assoc, hf, hg, Category.id_comp]
    rw [← Category.assoc, h₂, h₁, Category.comp_id]

end AlgebraicGeometry
