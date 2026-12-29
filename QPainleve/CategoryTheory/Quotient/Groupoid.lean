/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Quotient

/-! # Quotients of categories in which every morphism is invertible -/

public section

namespace CategoryTheory.Quotient

/-- A quotient inherits invertibility of all arrows without a chosen inverse operation. -/
instance (priority := low) {C : Type*} [Category* C] [IsGroupoid C] (r : HomRel C) :
    IsGroupoid (Quotient r) := by
  let : Groupoid C := Groupoid.ofIsGroupoid
  infer_instance

end CategoryTheory.Quotient
