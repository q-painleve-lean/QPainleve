/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Naturality of section maps in a slice category -/

public section

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {X S : C} (f : X ⟶ S)

/-- The structure maps of objects over `X` are natural as arrows to
`Over.mk f` after postcomposition with `f`. -/
@[reassoc] theorem map_comp_homMk {T U : Over X} (a : T ⟶ U) :
    (Over.map f).map a ≫ (Over.homMk U.hom rfl : (Over.map f).obj U ⟶ Over.mk f) =
      Over.homMk T.hom rfl := by
  ext
  exact Over.w a

end CategoryTheory.Over
