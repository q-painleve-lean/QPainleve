/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Cleavage
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-!
# The canonical cleavage of a Grothendieck construction
-/

public noncomputable section

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open CategoryTheory.Functor Fiber Opposite Bicategory

universe u v u₁ v₁

variable {S : Type u} [Category.{v} S] (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{v₁, u₁})

/-- The cleavage choosing the given pseudofunctor action for each pullback.
Its source objects reduce on pairs, as needed for the lift formula. -/
@[expose] def cleavage : (forget F).Cleavage where
  obj {U V} f X := by
    obtain ⟨⟨V', x⟩, h⟩ := X
    change V' = V at h
    subst V'
    exact Fiber.mk (p := forget F) (a := domainCartesianLift x f) rfl
  hom {U V} f X := by
    obtain ⟨⟨V', x⟩, h⟩ := X
    change V' = V at h
    subst V'
    exact cartesianLift x f
  isCartesian {U V} f X := by
    obtain ⟨⟨V', x⟩, h⟩ := X
    change V' = V at h
    subst V'
    have := isStronglyCartesian_homCartesianLift x f
    exact inferInstanceAs (IsCartesian (forget F) f (cartesianLift x f))

variable {U V : S} (f : U ⟶ V) (x : F.obj ⟨op V⟩)

local notation "atBase " x:arg => Fiber.mk (p := forget F) (a := ⟨_, x⟩) rfl

/-- On a displayed object the chosen source uses exactly the pullback in the pseudofunctor. -/
@[simp] theorem cleavage_obj :
    fiberInclusion.obj ((cleavage F).obj f (atBase x)) = domainCartesianLift x f := by rfl

/-- The chosen lift has identity fibre component. -/
@[simp] theorem cleavage_hom :
    (cleavage F).hom f (atBase x) = cartesianLift x f := by rfl

end CategoryTheory.Pseudofunctor.CoGrothendieck
