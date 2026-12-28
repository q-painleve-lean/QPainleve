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
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (a : A ⟶ B)
    [HasImage (F.map a)] [HasImage (G.map a)] :
    Subobject.mapIsoToOrderIso (e.app B) (imageSubobject (F.map a)) =
      imageSubobject (G.map a) := by
  let E := Arrow.isoMk' (F.map a) (G.map a) (e.app A) (e.app B) (e.hom.naturality a).symm
  apply le_antisymm
  · rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.mk_arrow (imageSubobject (F.map a)),
      Subobject.map_mk]
    exact Subobject.mk_le_of_comm (imageSubobjectMap E.hom) (imageSubobjectMap_arrow E.hom)
  · apply (Subobject.mapIsoToOrderIso (e.app B)).symm_apply_le.mp
    change (Subobject.map (e.app B).inv).obj (imageSubobject (G.map a)) ≤ _
    rw [← Subobject.mk_arrow (imageSubobject (G.map a)), Subobject.map_mk]
    exact Subobject.mk_le_of_comm (imageSubobjectMap E.inv) (imageSubobjectMap_arrow E.inv)

end CategoryTheory
