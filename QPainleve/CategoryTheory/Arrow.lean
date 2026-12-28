/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Arrow

import TauCeti.CategoryTheory.Comma.Arrow.Hom

/-!
# Morphisms between arrows over a base

For an arrow with monic underlying map, forgetting the domain component
of a commutative square loses no information.
-/

public section

namespace CategoryTheory.Arrow

variable {C : Type*} [Category* C] {S : C} {A B : Arrow (Over S)}

/-- A morphism to a monomorphism over the base is determined by the ambient map. -/
theorem right_left_injective [Mono B.hom.left] :
    Function.Injective (fun f : A ⟶ B ↦ f.right.left) := by
  let := Over.mono_of_mono_left B.hom
  exact fun _ _ h ↦ Arrow.hom_ext_of_mono_hom (Over.OverMorphism.ext h)

end CategoryTheory.Arrow
