/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Products.Basic

/-! # Monoid actions by natural automorphisms -/

public section

namespace CategoryTheory.Functor

variable {C D G : Type*} [Category* C] [Category* D] [Monoid G] (F : C ⥤ D)
    (s : ∀ X, G →* Aut (F.obj X))

/-- Assemble natural objectwise actions into an action by automorphisms of a functor. -/
def autMonoidHomOfComponents (h : ∀ {X Y : C} (f : X ⟶ Y) (g : G),
    (s X g).asIso.hom ≫ F.map f = F.map f ≫ (s Y g).asIso.hom) : G →* Aut F where
  toFun g := .of (NatIso.ofComponents (fun X ↦ (s X g).asIso) (fun f ↦ (h f g).symm))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    ext X : 2
    change (s X 1).asIso.hom = 𝟙 _
    simp
  map_mul' g k := by
    apply Aut.ext
    apply Iso.ext
    ext X : 2
    change (s X (g * k)).asIso.hom = (s X k).asIso.hom ≫ (s X g).asIso.hom
    simp

variable (h : ∀ {X Y : C} (f : X ⟶ Y) (g : G),
      (s X g).asIso.hom ≫ F.map f = F.map f ≫ (s Y g).asIso.hom)

@[simp] theorem autMonoidHomOfComponents_hom_app (g : G) (X : C) :
    (F.autMonoidHomOfComponents s h g).asIso.hom.app X = (s X g).asIso.hom := by rfl

@[simp] theorem autMonoidHomOfComponents_inv_app (g : G) (X : C) :
    (F.autMonoidHomOfComponents s h g).asIso.inv.app X = (s X g).asIso.inv := by rfl

/-- Evaluation recovers the original action at each object. -/
@[simp] theorem evaluation_mapAut_comp_autMonoidHomOfComponents (X : C) :
    (((evaluation C D).obj X).mapAut F).comp (F.autMonoidHomOfComponents s h) = s X := by
  rfl

end CategoryTheory.Functor
