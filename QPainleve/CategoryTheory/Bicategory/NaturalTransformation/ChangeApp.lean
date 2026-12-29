/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-! # Replacing the components of a strong transformation by isomorphic 1-cells -/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B C : Type*} [Bicategory B] [Bicategory C] {F G : B ⥤ᵖ C}
  (η : F ⟶ G) (φ : ∀ i, F.obj i ⟶ G.obj i) (e : ∀ i, φ i ≅ η.app i)

/-- Transport the naturality isomorphisms of a strong transformation along
a family of isomorphisms of its components. -/
@[expose, implicit_reducible, simps! app naturality_hom naturality_inv]
def changeApp : F ⟶ G where
  app := φ
  naturality {i j} f :=
    whiskerLeftIso (F.map f) (e j) ≪≫ η.naturality f ≪≫ whiskerRightIso (e i).symm (G.map f)
  naturality_naturality α := by simp [← whisker_exchange_assoc, ← whisker_exchange]
  naturality_id i := by simp [whisker_exchange_assoc, ← whisker_exchange]
  naturality_comp f g := by simp [whisker_exchange_assoc, ← whisker_exchange]

/-- The component isomorphisms assemble into an invertible modification. -/
@[expose, simps! hom_as_app inv_as_app]
def changeAppIso : η.changeApp φ e ≅ η :=
  isoMk e (by intros; simp [changeApp])

end CategoryTheory.Pseudofunctor.StrongTrans
