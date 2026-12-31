/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic

/-! # Restriction of sections of bundles on integral schemes -/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X]

/-- Restricting a bundle section to any nonempty open detects equality. -/
theorem presheaf_map_injective (E : FiniteLocallyFreeSheaf X)
    {A B : X.Opens} [Nonempty A] (i : A ⟶ B) :
    Function.Injective (E.obj.presheaf.map i.op) := by
  intro s t h
  exact E.section_ext_of_genericFiber B fun _ ↦ by
    rw [← E.sectionsToGenericFiber_restrict i, h, E.sectionsToGenericFiber_restrict]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
