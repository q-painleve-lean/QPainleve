/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.MapIso
public import TauCeti.CategoryTheory.Subobject.Image

/-!
# Images of subobjects under functors
-/

public noncomputable section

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

/-- A functor identified with the identity transports each mapped image back to its subobject. -/
theorem Subobject.map_imageSubobject_of_isoId {C : Type*} [Category* C] {F : C ⥤ C}
    (e : F ≅ 𝟭 C) {M : C} (U : Subobject M) [HasImage (F.map U.arrow)] :
    Subobject.mapIsoToOrderIso (e.app M) (imageSubobject (F.map U.arrow)) = U := by
  refine (Subobject.map_imageSubobject_of_natIso e U.arrow).trans ?_
  change imageSubobject U.arrow = _
  rw [imageSubobject_mono, Subobject.mk_arrow]

end CategoryTheory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- Transport along an isomorphism commutes with forming the image of
the mapped subobject. -/
@[simp] theorem imageSubobject_map_mapIsoToOrderIso {M N : C} (e : M ≅ N) (U : Subobject M)
    [HasImage (F.map U.arrow)] [HasImage (F.map (Subobject.mapIsoToOrderIso e U).arrow)] :
    imageSubobject (F.map (Subobject.mapIsoToOrderIso e U).arrow) =
      Subobject.mapIsoToOrderIso (F.mapIso e) (imageSubobject (F.map U.arrow)) := by
  symm
  apply Subobject.map_imageSubobject_of_iso (F.mapIso (Subobject.mapIsoToOrderIsoObjIso e U))
  rw [mapIso_hom, mapIso_hom, ← map_comp, Subobject.mapIsoToOrderIsoObjIso_hom_arrow, map_comp]

/-- Compute the image of the mapped inclusion using its original representative. -/
@[simp] theorem imageSubobject_map_mk_arrow [HasImages D] [HasEqualizers D]
    {A M : C} (m : A ⟶ M) [Mono m] :
    imageSubobject (F.map (Subobject.mk m).arrow) = imageSubobject (F.map m) := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, Functor.map_comp, imageSubobject_iso_comp]

/-- Taking the image of the mapped inclusion is monotone, even if the functor
does not preserve monomorphisms. -/
theorem monotone_imageSubobject_map_arrow [HasImages D] (M : C) :
    Monotone (fun W : Subobject M ↦ imageSubobject (F.map W.arrow)) := by
  intro A B h
  change imageSubobject (F.map A.arrow) ≤ imageSubobject (F.map B.arrow)
  rw [← Subobject.ofLE_arrow h, Functor.map_comp]
  exact imageSubobject_comp_le _ _

/-- Mapping an image inclusion gives the image of the mapped morphism when
the functor sends the factor through the image to an epimorphism. -/
@[simp high]
theorem imageSubobject_map_imageSubobject_arrow [Balanced D] [HasImages D] [HasEqualizers D]
    {M N : C} (g : M ⟶ N) [HasImage g] [Epi (F.map (factorThruImageSubobject g))] :
    imageSubobject (F.map (imageSubobject g).arrow) = imageSubobject (F.map g) := by
  conv_rhs => rw [← imageSubobject_arrow_comp g, Functor.map_comp, imageSubobject_comp_eq_of_epi]

variable {E : Type*} [Category* E] {F} {G : D ⥤ E} {H : C ⥤ E}

/-- An iterated image agrees with the direct image via a comparison
of functors, provided the second functor preserves the relevant epi. -/
theorem imageSubobject_map_comp_of_iso [Balanced E] [HasImages E] [HasEqualizers E]
    (e : F ⋙ G ≅ H) {A M : C}
    (m : A ⟶ M) [HasImage (F.map m)] [Epi (G.map (factorThruImageSubobject (F.map m)))] :
    Subobject.mapIsoToOrderIso (e.app M)
      (imageSubobject (G.map (imageSubobject (F.map m)).arrow)) =
        imageSubobject (H.map m) := by
  rw [imageSubobject_map_imageSubobject_arrow]
  exact Subobject.map_imageSubobject_of_natIso e m

/-- A functor maps a mono and its image inclusion to monomorphisms simultaneously. -/
@[simp] theorem mono_map_imageSubobject_arrow_iff (G : D ⥤ E) {M N : D} (m : M ⟶ N) [Mono m] :
    Mono (G.map (imageSubobject m).arrow) ↔ Mono (G.map m) := by
  rw [imageSubobject_mono, ← Subobject.underlyingIso_hom_comp_eq_mk m,
    Functor.map_comp]
  simp

end CategoryTheory.Functor
