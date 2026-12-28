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

/-- An automorphism with identity underlying map fixes every subobject. -/
theorem mapIsoToOrderIso_of_hom_eq_id {M : C} (e : M ≅ M) (h : e.hom = 𝟙 M) (U : Subobject M) :
    Subobject.mapIsoToOrderIso e U = U := by
  rw [show e = Iso.refl M from Iso.ext h]
  exact Subobject.map_id U

end CategoryTheory.Subobject

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

/-- A natural isomorphism transports the images of corresponding morphisms. -/
theorem Subobject.map_imageSubobject_of_natIso {C D : Type*} [Category* C] [Category* D]
    [Balanced D] [HasImages D] [HasEqualizers D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (a : A ⟶ B) :
    Subobject.mapIsoToOrderIso (e.app B) (imageSubobject (F.map a)) =
      imageSubobject (G.map a) := by
  rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.exists_iso_map,
    Subobject.exists_obj_imageSubobject, Iso.app_hom, e.hom.naturality, imageSubobject_iso_comp]

end CategoryTheory
