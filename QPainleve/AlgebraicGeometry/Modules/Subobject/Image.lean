/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.MapIso
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Pulling back subobjects by image
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace AlgebraicGeometry.Scheme.Modules

universe u v w w'

variable {Y : Scheme.{u}}

/-- The image of the pulled back inclusion, even when it ceases to be monic. -/
@[expose] def pulled {T : Scheme.{u}} (f : T ⟶ Y) {M : Y.Modules} (U : Subobject M) :
    Subobject ((pullback f).obj M) := Limits.imageSubobject ((pullback f).map U.arrow)

variable {T S : Scheme.{u}} {M : Y.Modules} {I : Type v}

private theorem map_imageSubobject_of_natIso {C : Type w} [Category.{w'} C]
    {F G : C ⥤ T.Modules} (e : F ≅ G) {A B : C} (a : A ⟶ B) :
    Subobject.mapIsoToOrderIso (e.app B) (imageSubobject (F.map a)) =
      imageSubobject (G.map a) := by
  rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.exists_iso_map,
    Subobject.exists_obj_imageSubobject, Iso.app_hom, e.hom.naturality, imageSubobject_iso_comp]

/-- Pulling back an image subobject gives the image of the pulled back map. -/
theorem pulled_imageSubobject (f : T ⟶ Y) {N : Y.Modules} (a : N ⟶ M) :
    pulled f (imageSubobject a) = imageSubobject ((pullback f).map a) := by
  rw [pulled, ← imageSubobject_comp_eq_of_epi ((pullback f).map (factorThruImageSubobject a)),
    ← Functor.map_comp, imageSubobject_arrow_comp]

/-- Base change commutes with the direct image of a subobject along a module map. -/
theorem pulled_exists (f : T ⟶ Y) {N : Y.Modules} (a : M ⟶ N) (U : Subobject M) :
    pulled f ((Subobject.exists a).obj U) =
      (Subobject.exists ((pullback f).map a)).obj (pulled f U) := by
  rw [Subobject.exists_eq_imageSubobject, pulled_imageSubobject, Functor.map_comp, pulled,
    Subobject.exists_obj_imageSubobject]

/-- Pulling back a subobject transported by an isomorphism transports its image
by the pulled back isomorphism. -/
theorem pulled_mapIso (f : T ⟶ Y) {N : Y.Modules} (e : M ≅ N) (U : Subobject M) :
    pulled f (Subobject.mapIsoToOrderIso e U) =
      Subobject.mapIsoToOrderIso ((pullback f).mapIso e) (pulled f U) := by
  rw [Subobject.mapIsoToOrderIso_apply, Subobject.mapIsoToOrderIso_apply,
    ← Subobject.exists_iso_map, ← Subobject.exists_iso_map]
  exact pulled_exists f e.hom U

/-- Pullback by the identity recovers the original subobject under the canonical unitor. -/
theorem pulled_id (U : Subobject M) :
    Subobject.mapIsoToOrderIso ((pullbackId Y).app M) (pulled (𝟙 Y) U) = U := by
  refine (map_imageSubobject_of_natIso (pullbackId Y) U.arrow).trans ?_
  rw [Functor.id_map, imageSubobject_mono, Subobject.mk_arrow]

/-- The canonical composition isomorphism identifies iterated and composite images
of any subobject, even when the first pullback fails to preserve its inclusion. -/
theorem pulled_comp (g : S ⟶ T) (f : T ⟶ Y) (U : Subobject M) :
    Subobject.mapIsoToOrderIso ((pullbackComp g f).app M) (pulled g (pulled f U)) =
      pulled (g ≫ f) U := by
  refine (congrArg (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M))
    (pulled_imageSubobject g ((pullback f).map U.arrow))).trans ?_
  exact map_imageSubobject_of_natIso (pullbackComp g f) U.arrow

/-- Base change by image is monotone. -/
theorem pulled_mono (f : T ⟶ Y) : Monotone (pulled f (M := M)) := by
  intro U V h
  refine le_trans ?_ (imageSubobject_comp_le ((pullback f).map (Subobject.ofLE _ _ h))
    ((pullback f).map V.arrow))
  rw [← Functor.map_comp, Subobject.ofLE_arrow]
  exact le_rfl

/-- A map taking one subobject into another takes their pullback images into
one another, even when the pulled back inclusions cease to be monic. -/
theorem pulled_factors (f : T ⟶ Y) {N : Y.Modules} {U : Subobject M} {V : Subobject N}
    {a : M ⟶ N} (h : V.Factors (U.arrow ≫ a)) :
    (pulled f V).Factors ((pulled f U).arrow ≫ (pullback f).map a) := by
  apply Subobject.factors_of_exists_le
  rw [← pulled_exists]
  exact pulled_mono f (Subobject.exists_le_of_factors h)

/-- If the inclusion stays monic along the composite, then the image inclusion
after the first base change stays monic along the second. -/
theorem mono_pulled_arrow (g : S ⟶ T) (f : T ⟶ Y) (U : Subobject M)
    (h : Mono ((pullback (g ≫ f)).map U.arrow)) :
    Mono ((pullback g).map (pulled f U).arrow) := by
  have hm : Mono ((pullback g).map ((pullback f).map U.arrow)) :=
    mono_of_mono_fac ((pullbackComp g f).hom.naturality U.arrow)
  let a := (pullback g).map (factorThruImageSubobject ((pullback f).map U.arrow))
  have ha : a ≫ (pullback g).map (pulled f U).arrow =
      (pullback g).map ((pullback f).map U.arrow) := by
    unfold a pulled
    rw [← Functor.map_comp, imageSubobject_arrow_comp]
  have : Mono a := mono_of_mono_fac ha
  have : IsIso a := isIso_of_mono_of_epi a
  exact (congrArg Mono ((IsIso.inv_comp_eq a).mpr ha.symm)).mp
    (mono_comp (inv a) ((pullback g).map ((pullback f).map U.arrow)))

/-- For every family, the comparison for a composite identifies the intersections
recomputed after base change. No commutation of pullback with intersections is needed. -/
theorem pulled_comp_iInf (g : S ⟶ T) (f : T ⟶ Y) (U : I → Subobject M) :
    Subobject.mapIsoToOrderIso ((pullbackComp g f).app M) (⨅ i, pulled g (pulled f (U i))) =
      ⨅ i, pulled (g ≫ f) (U i) := by
  rw [OrderIso.map_iInf]
  exact iInf_congr fun i ↦ pulled_comp g f (U i)

/-- The pullback unitor restricts to the intersection of the images, without any
restriction on the Euler characteristic. -/
def pulledIdInfIso (U : I → Subobject M) :
    Subobject.underlying.obj (⨅ i, pulled (𝟙 Y) (U i)) ≅
      (⨅ i, U i : Subobject M) :=
  Subobject.isoOfMkEq ((⨅ i, pulled (𝟙 Y) (U i)).arrow ≫ ((pullbackId Y).app M).hom) _ (by
    rw [← Subobject.map_mk, Subobject.mk_arrow, ← Subobject.mapIsoToOrderIso_apply,
      OrderIso.map_iInf]
    exact iInf_congr fun i ↦ pulled_id (U i))

/-- The restricted unitor agrees with the ambient unitor on inclusions. -/
@[reassoc (attr := simp)]
theorem pulledIdInfIso_hom_arrow (U : I → Subobject M) :
    (pulledIdInfIso U).hom ≫ (⨅ i, U i).arrow =
      (⨅ i, pulled (𝟙 Y) (U i)).arrow ≫ ((pullbackId Y).app M).hom := by
  apply Subobject.ofMkLE_arrow

/-- The comparison for composite pullback restricts to the intersections of the
images, including those recomputed at Euler characteristic zero. -/
def pulledCompInfIso (g : S ⟶ T) (f : T ⟶ Y) (U : I → Subobject M) :
    Subobject.underlying.obj (⨅ i, pulled g (pulled f (U i))) ≅
      (⨅ i, pulled (g ≫ f) (U i) : Subobject ((pullback (g ≫ f)).obj M)) :=
  Subobject.isoOfMkEq
    ((⨅ i, pulled g (pulled f (U i))).arrow ≫ ((pullbackComp g f).app M).hom) _ (by
      rw [← Subobject.map_mk, Subobject.mk_arrow]
      exact pulled_comp_iInf g f U)

/-- The restricted composition comparison agrees with the ambient one on inclusions. -/
@[reassoc (attr := simp)]
theorem pulledCompInfIso_hom_arrow (g : S ⟶ T) (f : T ⟶ Y) (U : I → Subobject M) :
    (pulledCompInfIso g f U).hom ≫ (⨅ i, pulled (g ≫ f) (U i)).arrow =
      (⨅ i, pulled g (pulled f (U i))).arrow ≫ ((pullbackComp g f).app M).hom := by
  apply Subobject.ofMkLE_arrow

/-- Whenever the inclusion remains monic, the pullback of its domain identifies
canonically with the underlying module of the pulled subobject. -/
def pulledIso (f : T ⟶ Y) (U : Subobject M) (h : Mono ((pullback f).map U.arrow)) :
    (pullback f).obj (U : Y.Modules) ≅ (pulled f U : T.Modules) := by
  unfold pulled
  exact asIso (factorThruImageSubobject ((pullback f).map U.arrow))

/-- The pullback identification is compatible with the original inclusion. -/
@[reassoc (attr := simp)]
theorem pulledIso_hom_arrow (f : T ⟶ Y) (U : Subobject M) (h : Mono ((pullback f).map U.arrow)) :
    (pulledIso f U h).hom ≫ (pulled f U).arrow = (pullback f).map U.arrow :=
  imageSubobject_arrow_comp ((pullback f).map U.arrow)

/-- Universal injectivity is invariant under ambient isomorphisms. -/
theorem mono_stepIso {N : Y.Modules} (e : M ≅ N) (U : Subobject M) (f : T ⟶ Y)
    (h : Mono ((pullback f).map U.arrow)) :
    Mono ((pullback f).map (Subobject.mapIsoToOrderIso e U).arrow) := by
  have he := (Subobject.mapIsoToOrderIsoObjIso e U).eq_inv_comp.mpr
    (Subobject.mapIsoToOrderIsoObjIso_hom_arrow e U)
  rw [he, Functor.map_comp, Functor.map_comp]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
