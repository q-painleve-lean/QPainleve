/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.Faithful
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Tower

/-! # Thin fibres and faithfulness of the projection of a total family -/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Functor.Fiber Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

universe u v u₁ v₁ u₂ v₂

variable {S : Type u} [Category.{v} S]
    (A : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{max v v₁ v₂, max u u₁ u₂})
    (B : LocallyDiscrete (∫ᶜ A)ᵒᵖ ⥤ᵖ Cat.{v₂, u₂})

/-- The projection is faithful on a test object exactly when the category
over each parameter there has at most one arrow between two objects. -/
theorem faithful_totalProjection_app_iff (U : S) :
    ((totalProjection.{u, v, u₁, v₁, u₂, v₂} A B).app ⟨op U⟩).toFunctor.Faithful ↔
      ∀ X : Fiber (forget A) U, Quiver.IsThin (B.obj ⟨op (fiberInclusion.obj X)⟩) := by
  let e := totalProjectionToFiberIso.{u, v, u₁, v₁, u₂, v₂} A B U
  refine Iff.trans ⟨fun _ ↦ Functor.Faithful.of_iso e, fun _ ↦ Functor.Faithful.of_comp_iso e⟩ ?_
  refine (faithful_iff_isThin_fiber (projection (forget B) (forget A) U)).trans ?_
  refine forall_congr' fun X ↦ ?_
  let t := towerFiberEquivalence A B X
  exact ⟨fun h a b ↦ (t.inverse.map_injective (X := a) (Y := b)).subsingleton,
    fun h a b ↦ (t.functor.map_injective (X := a) (Y := b)).subsingleton⟩

/-- Faithfulness on all test objects is equivalent to thinness over every
object of the total category of parameters. -/
theorem faithful_totalProjection_iff :
    (∀ i, ((totalProjection.{u, v, u₁, v₁, u₂, v₂} A B).app i).toFunctor.Faithful) ↔
      ∀ X : ∫ᶜ A, Quiver.IsThin (B.obj ⟨op X⟩) := by
  constructor
  · intro h X
    exact (faithful_totalProjection_app_iff.{u, v, u₁, v₁, u₂, v₂} A B X.base).mp
      (h ⟨op X.base⟩) (Fiber.mk (a := X) rfl)
  · intro h i
    exact (faithful_totalProjection_app_iff.{u, v, u₁, v₁, u₂, v₂} A B i.as.unop).mpr
      fun X ↦ h (fiberInclusion.obj X)

end CategoryTheory.Pseudofunctor.CoGrothendieck
