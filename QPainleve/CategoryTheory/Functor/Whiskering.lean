/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Whiskering

/-! # Lifting natural transformations with pointwise Hom conditions -/

public section

namespace CategoryTheory.Functor

variable {J C D : Type*} [Category* J] [Category* C] [Category* D]
    {F G : J ⥤ C} (H : C ⥤ D)

/-- It suffices to detect equality on the Hom sets at matching indices. -/
theorem injective_whiskerRight_of_injective_map
    (hi : ∀ j, Function.Injective (H.map : (F.obj j ⟶ G.obj j) → _)) :
    Function.Injective (fun f : F ⟶ G ↦ whiskerRight f H) := by
  intro f g h
  exact NatTrans.ext (funext fun j ↦ hi j (NatTrans.congr_app h j))

/-- Lift the components independently. To make the lifts natural, injectivity
is only needed on pairs of indices joined by an arrow. -/
theorem surjective_whiskerRight_of_surjective_map
    (hs : ∀ j, Function.Surjective (H.map : (F.obj j ⟶ G.obj j) → _))
    (hi : ∀ ⦃j k⦄, (j ⟶ k) → Function.Injective (H.map : (F.obj j ⟶ G.obj k) → _)) :
    Function.Surjective (fun f : F ⟶ G ↦ whiskerRight f H) := by
  intro f
  choose g hg using fun j ↦ hs j (f.app j)
  refine ⟨⟨g, fun j k u ↦ hi u ?_⟩, NatTrans.ext (funext hg)⟩
  rw [H.map_comp, H.map_comp, hg, hg]
  exact f.naturality u

end CategoryTheory.Functor
