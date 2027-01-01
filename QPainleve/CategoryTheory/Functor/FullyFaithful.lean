/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Equivalence with prescribed object lifts

Given a fully faithful functor and a chosen lift of every object together
with an identification, construct the inverse using those lifts. In particular
the counit is the given family of identifications.
-/

public section

open CategoryTheory

namespace CategoryTheory.Functor.FullyFaithful

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    (h : F.FullyFaithful) (G : D → C) (e : ∀ Y, F.obj (G Y) ≅ Y)

/-- Lift maps through a fully faithful functor using the specified objects. -/
@[expose, simps]
def inverseOfObjIso : D ⥤ C where
  obj := G
  map {X Y} f := h.preimage ((e X).hom ≫ f ≫ (e Y).inv)
  map_id X := h.map_injective (by simp)
  map_comp f g := h.map_injective (by simp)

variable {G} in
/-- The given isomorphisms serve as the counit, with unit obtained by
lifting the inverse isomorphisms along the fully faithful functor. -/
@[expose, simps! functor inverse unitIso_hom_app unitIso_inv_app
  counitIso_hom_app counitIso_inv_app]
def equivalenceOfObjIso : C ≌ D where
  functor := F
  inverse := h.inverseOfObjIso G e
  unitIso := NatIso.ofComponents (fun X ↦ h.preimageIso (e (F.obj X)).symm)
    (fun f ↦ h.map_injective (by simp [inverseOfObjIso]))
  counitIso := NatIso.ofComponents e (by simp [inverseOfObjIso])
  functor_unitIso_comp X := by
    change F.map (h.preimage (e (F.obj X)).inv) ≫ (e (F.obj X)).hom = _
    rw [h.map_preimage, Iso.inv_hom_id]

variable {G} in
@[simp] theorem equivalenceOfObjIso_counitIso_app (Y : D) :
    (h.equivalenceOfObjIso e).counitIso.app Y = e Y := by
  apply Iso.ext
  rfl

end CategoryTheory.Functor.FullyFaithful
