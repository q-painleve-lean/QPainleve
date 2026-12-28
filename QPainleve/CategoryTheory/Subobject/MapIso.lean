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

/-- A natural isomorphism transports the images of corresponding morphisms. -/
theorem Subobject.map_imageSubobject_of_natIso {C D : Type*} [Category* C] [Category* D]
    [HasImages D] [HasEqualizers D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (a : A ⟶ B) :
    Subobject.mapIsoToOrderIso (e.app B) (imageSubobject (F.map a)) =
      imageSubobject (G.map a) := by
  have h : Subobject.mk ((imageSubobject (F.map a)).arrow ≫ e.hom.app B) =
      imageSubobject (F.map a ≫ e.hom.app B) := by
    refine Subobject.mk_eq_of_comm _ (imageSubobjectCompIso _ _).symm ?_
    exact imageSubobjectCompIso_inv_arrow _ _
  rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.mk_arrow (imageSubobject (F.map a)),
    Subobject.map_mk]
  refine h.trans ?_
  simp only [e.hom.naturality, imageSubobject_iso_comp]

end CategoryTheory
