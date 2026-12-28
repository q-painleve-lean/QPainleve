/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-!
# Projection from the total category of torsors with a map
-/

public section

open CategoryTheory Pseudofunctor.CoGrothendieck

universe u v w

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
    (X : MulActionSheaf G) {A B : ∫ᶜ (torsorWithMapPseudofunctor X)}

/-- On total categories the projection keeps exactly the underlying torsor map. -/
@[simp↓] theorem map_torsorWithMapForget_fiber (f : A ⟶ B) :
    ((Pseudofunctor.CoGrothendieck.map (torsorWithMapForget X)).map f).fiber =
      f.fiber.left := by
  erw [Pseudofunctor.CoGrothendieck.map_map_fiber,
    torsorWithMapForget_naturality_hom_toNatTrans_app X f.base.op.toLoc B.fiber]
  exact Category.comp_id _

end CategoryTheory.Sheaf.MulActionSheaf
