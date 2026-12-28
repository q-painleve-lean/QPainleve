/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

/-!
# Groupoid fibres of a Grothendieck construction
-/

public noncomputable section

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open CategoryTheory.Functor Fiber Opposite Bicategory

universe u v u₁ v₁

variable {S : Type u} [Category.{v} S] (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{v₁, u₁})

/-- The projection is fibred in groupoids precisely when every original
value is a groupoid. -/
theorem isFiberedInGroupoids_forget_iff :
    (forget F).IsFiberedInGroupoids ↔ ∀ U : S, IsGroupoid (F.obj ⟨op U⟩) := by
  refine ⟨fun h U ↦ ?_, fun _ ↦ inferInstance⟩
  exact isGroupoid_of_reflects_iso (Fiber.inducedFunctor (comp_const F U))

end CategoryTheory.Pseudofunctor.CoGrothendieck
