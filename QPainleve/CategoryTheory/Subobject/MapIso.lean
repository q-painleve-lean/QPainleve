/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Subobject.Image

/-!
# Transport of subobjects along an isomorphism
-/

public noncomputable section

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) (U : Subobject X)

/-- Transport along an ambient isomorphism preserves the domain of a subobject
up to canonical isomorphism. -/
def mapIsoToOrderIsoObjIso : (U : C) ≅ (mapIsoToOrderIso e U : C) :=
  isoOfMkEq (U.arrow ≫ e.hom) _ (by rw [← map_mk, mk_arrow]; rfl)

/-- The isomorphism on domains intertwines the inclusions with the ambient isomorphism. -/
@[reassoc (attr := simp)]
theorem mapIsoToOrderIsoObjIso_hom_arrow :
    (mapIsoToOrderIsoObjIso e U).hom ≫ (mapIsoToOrderIso e U).arrow = U.arrow ≫ e.hom := by
  apply ofMkLE_arrow

end CategoryTheory.Subobject

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

/-- Isomorphic arrows have corresponding images under the codomain isomorphism. -/
theorem Subobject.map_imageSubobject_of_iso {C : Type*} [Category* C] {A B X Y : C}
    {f : A ⟶ X} {g : B ⟶ Y} [HasImage f] [HasImage g] (d : A ≅ B) (e : X ≅ Y)
    (h : d.hom ≫ g = f ≫ e.hom) :
    Subobject.mapIsoToOrderIso e (imageSubobject f) = imageSubobject g := by
  let E := Arrow.isoMk' f g d e h
  apply le_antisymm
  · rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.mk_arrow (imageSubobject f),
      Subobject.map_mk]
    exact Subobject.mk_le_of_comm (imageSubobjectMap E.hom) (imageSubobjectMap_arrow E.hom)
  · apply (Subobject.mapIsoToOrderIso e).symm_apply_le.mp
    change (Subobject.map e.inv).obj (imageSubobject g) ≤ _
    rw [← Subobject.mk_arrow (imageSubobject g), Subobject.map_mk]
    exact Subobject.mk_le_of_comm (imageSubobjectMap E.inv) (imageSubobjectMap_arrow E.inv)

/-- A natural isomorphism transports the images of corresponding morphisms. -/
theorem Subobject.map_imageSubobject_of_natIso {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (a : A ⟶ B)
    [HasImage (F.map a)] [HasImage (G.map a)] :
    Subobject.mapIsoToOrderIso (e.app B) (imageSubobject (F.map a)) =
      imageSubobject (G.map a) := by
  exact Subobject.map_imageSubobject_of_iso (e.app A) (e.app B) (e.hom.naturality a).symm

end CategoryTheory
