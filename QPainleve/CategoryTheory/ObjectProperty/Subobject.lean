/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Functor
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Lifting an ambient subobject to a full subcategory -/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {C : Type*} [Category* C] {P : ObjectProperty C} (X : P.FullSubcategory)
    {Y : C} (i : Y ⟶ X.obj) [Mono i]

/-- A mono in the ambient category whose source lies in the full subcategory. -/
def subobjectOfMono (hY : P Y) : Subobject X :=
  Subobject.mk (homMk i : (⟨Y, hY⟩ : P.FullSubcategory) ⟶ X)

theorem subobjectOfMono_eq (hY : P Y) :
    X.subobjectOfMono i hY = Subobject.mk (homMk i : (⟨Y, hY⟩ : P.FullSubcategory) ⟶ X) := by rfl

@[simp↓] theorem subobjectOrderHom_subobjectOfMono [P.ι.PreservesMonomorphisms] (hY : P Y) :
    P.ι.subobjectOrderHom X (X.subobjectOfMono i hY) = Subobject.mk i := by
  unfold subobjectOfMono
  exact P.ι.subobjectOrderHom_mk _

theorem exists_subobject_iff [P.ι.PreservesMonomorphisms] [P.IsClosedUnderIsomorphisms] :
    (∃ S, P.ι.subobjectOrderHom X S = Subobject.mk i) ↔ P Y := by
  constructor
  · rintro ⟨S, h⟩
    rw [Functor.subobjectOrderHom_apply] at h
    exact P.prop_of_iso (Subobject.isoOfMkEqMk _ _ h) (S : P.FullSubcategory).property
  · exact fun h ↦ ⟨_, X.subobjectOrderHom_subobjectOfMono i h⟩

end CategoryTheory.ObjectProperty.FullSubcategory
