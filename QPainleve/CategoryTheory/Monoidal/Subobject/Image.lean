/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Image
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-! # Preservation of image subobjects by invertible tensor factors -/

public section

open CategoryTheory MonoidalCategory Limits

universe v

namespace CategoryTheory.Functor

variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [HasImages C] {L K : C}

/-- Tensoring by an invertible factor preserves image subobjects. -/
theorem preservesImageSubobjects_tensorRight_of_iso
    (e : L ⊗ K ≅ 𝟙_ C) (d : K ⊗ L ≅ 𝟙_ C) :
    (tensorRight L).PreservesImageSubobjects := by
  have : (tensorRight L).IsEquivalence := by
    rw [← tensorRightEquivalenceOfIso_functor e d]
    infer_instance
  infer_instance

end CategoryTheory.Functor
