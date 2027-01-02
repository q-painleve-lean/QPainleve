/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Image
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Pulling back subobjects by image
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {Y : Scheme.{u}}

/-- The image of the pulled back inclusion, even when it ceases to be monic. -/
def pulled {T : Scheme.{u}} (f : T ⟶ Y) {M : Y.Modules} (U : Subobject M) :
    Subobject ((pullback f).obj M) := imageSubobject ((pullback f).map U.arrow)

variable {T S : Scheme.{u}} {M : Y.Modules} {I : Type v}

/-- The pullback subobject is computed as an image of the pulled back inclusion. -/
theorem pulled_eq_imageSubobject (f : T ⟶ Y) (U : Subobject M) :
    pulled f U = imageSubobject ((pullback f).map U.arrow) := by rfl

@[simp] theorem pulled_bot (f : T ⟶ Y) : pulled f (⊥ : Subobject M) = ⊥ := by
  simp [pulled_eq_imageSubobject]

@[simp] theorem pulled_top (f : T ⟶ Y) : pulled f (⊤ : Subobject M) = ⊤ := by
  rw [pulled_eq_imageSubobject, imageSubobject_eq_top_iff_epi]
  infer_instance

/-- Pulling back an image subobject gives the image of the pulled back map. -/
theorem pulled_imageSubobject (f : T ⟶ Y) {N : Y.Modules} (a : N ⟶ M) :
    pulled f (imageSubobject a) = imageSubobject ((pullback f).map a) := by
  rw [pulled_eq_imageSubobject]
  exact (pullback f).imageSubobject_map_imageSubobject_arrow a

/-- Base change commutes with the direct image of a subobject along a module map. -/
theorem pulled_exists (f : T ⟶ Y) {N : Y.Modules} (a : M ⟶ N) (U : Subobject M) :
    pulled f ((Subobject.exists a).obj U) =
      (Subobject.exists ((pullback f).map a)).obj (pulled f U) := by
  rw [Subobject.exists_eq_imageSubobject, pulled_imageSubobject, Functor.map_comp,
    pulled_eq_imageSubobject, Subobject.exists_obj_imageSubobject]

/-- Pulling back a subobject transported by an isomorphism transports its image
by the pulled back isomorphism. -/
theorem pulled_mapIso (f : T ⟶ Y) {N : Y.Modules} (e : M ≅ N) (U : Subobject M) :
    pulled f (Subobject.mapIsoToOrderIso e U) =
      Subobject.mapIsoToOrderIso ((pullback f).mapIso e) (pulled f U) := by
  exact (pullback f).imageSubobject_map_mapIsoToOrderIso e U

/-- Pullback by the identity recovers the original subobject under the canonical unitor. -/
@[simp] theorem pulled_id (U : Subobject M) :
    (Subobject.map ((pullbackId Y).hom.app M)).obj (pulled (𝟙 Y) U) = U := by
  rw [pulled_eq_imageSubobject]
  exact Subobject.map_imageSubobject_of_isoId (pullbackId Y) U

/-- The canonical composition isomorphism identifies iterated and composite images
of any subobject, even when the first pullback fails to preserve its inclusion. -/
@[simp] theorem pulled_comp (g : S ⟶ T) (f : T ⟶ Y) (U : Subobject M) :
    (Subobject.map ((pullbackComp g f).hom.app M)).obj (pulled g (pulled f U)) =
      pulled (g ≫ f) U := by
  rw [pulled_eq_imageSubobject, pulled_eq_imageSubobject, pulled_eq_imageSubobject]
  exact Functor.imageSubobject_map_comp_of_iso (pullbackComp g f) U.arrow

/-- Pulling a subobject around either side of a commutative square gives the same
subobject under the canonical pullback comparison, without a flatness assumption. -/
theorem pulled_commSq {Y T U V : Scheme.{u}} {M : Y.Modules} (W : Subobject M)
    {p : T ⟶ U} {q : T ⟶ V} {g : U ⟶ Y} {h : V ⟶ Y} (s : CommSq p q g h) :
    Subobject.mapIsoToOrderIso ((pullbackCompIsoOfCommSq s).app M) (pulled p (pulled g W)) =
      pulled q (pulled h W) := by
  rw [pulled_eq_imageSubobject g W, pulled_eq_imageSubobject h W,
    pulled_eq_imageSubobject p, pulled_eq_imageSubobject q]
  exact (Functor.imageSubobject_map_comp_of_iso (pullbackCompIsoOfCommSq s) W.arrow).trans
    (Functor.imageSubobject_map_imageSubobject_arrow (pullback q)
      ((pullback h).map W.arrow)).symm

/-- Base change by image is monotone. -/
theorem pulled_mono (f : T ⟶ Y) : Monotone (pulled f (M := M)) := by
  intro U V h
  rw [pulled_eq_imageSubobject, pulled_eq_imageSubobject]
  exact (pullback f).monotone_imageSubobject_map_arrow M h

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
  rw [pulled_eq_imageSubobject]
  let a := (pullback g).map (factorThruImageSubobject ((pullback f).map U.arrow))
  have ha : a ≫ (pullback g).map (imageSubobject ((pullback f).map U.arrow)).arrow =
      (pullback g).map ((pullback f).map U.arrow) := by
    unfold a
    rw [← Functor.map_comp, imageSubobject_arrow_comp]
  have : Mono a := mono_of_mono_fac ha
  have : IsIso a := isIso_of_mono_of_epi a
  exact (mono_comp_iff_of_isIso a _).mp (ha.symm ▸ hm)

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
  Subobject.mapIsoToOrderIsoObjIso ((pullbackId Y).app M) _ ≪≫ Subobject.isoOfEq _ _ (by
    rw [OrderIso.map_iInf]
    exact iInf_congr fun i ↦ pulled_id (U i))

/-- The restricted unitor agrees with the ambient unitor on inclusions. -/
@[reassoc (attr := simp)]
theorem pulledIdInfIso_hom_arrow (U : I → Subobject M) :
    (pulledIdInfIso U).hom ≫ (⨅ i, U i).arrow =
      (⨅ i, pulled (𝟙 Y) (U i)).arrow ≫ ((pullbackId Y).app M).hom := by
  unfold pulledIdInfIso
  rw [Iso.trans_hom, Category.assoc]
  simp only [Subobject.isoOfEq, Subobject.ofLE_arrow, Subobject.mapIsoToOrderIsoObjIso_hom_arrow]

/-- The comparison for composite pullback restricts to the intersections of the
images, including those recomputed at Euler characteristic zero. -/
def pulledCompInfIso (g : S ⟶ T) (f : T ⟶ Y) (U : I → Subobject M) :
    Subobject.underlying.obj (⨅ i, pulled g (pulled f (U i))) ≅
      (⨅ i, pulled (g ≫ f) (U i) : Subobject ((pullback (g ≫ f)).obj M)) :=
  Subobject.mapIsoToOrderIsoObjIso ((pullbackComp g f).app M) _ ≪≫
    Subobject.isoOfEq _ _ (pulled_comp_iInf g f U)

/-- The restricted composition comparison agrees with the ambient one on inclusions. -/
@[reassoc (attr := simp)]
theorem pulledCompInfIso_hom_arrow (g : S ⟶ T) (f : T ⟶ Y) (U : I → Subobject M) :
    (pulledCompInfIso g f U).hom ≫ (⨅ i, pulled (g ≫ f) (U i)).arrow =
      (⨅ i, pulled g (pulled f (U i))).arrow ≫ ((pullbackComp g f).app M).hom := by
  unfold pulledCompInfIso
  rw [Iso.trans_hom, Category.assoc]
  simp only [Subobject.isoOfEq, Subobject.ofLE_arrow, Subobject.mapIsoToOrderIsoObjIso_hom_arrow]

/-- The canonical surjection onto the image of a pulled-back subobject. -/
def pulledEpi (f : T ⟶ Y) (U : Subobject M) :
    (pullback f).obj (U : Y.Modules) ⟶ (pulled f U : T.Modules) :=
  factorThruImageSubobject ((pullback f).map U.arrow) ≫
    (Subobject.isoOfEq _ _ (pulled_eq_imageSubobject f U).symm).hom

instance (f : T ⟶ Y) (U : Subobject M) : Epi (pulledEpi f U) := by
  unfold pulledEpi
  infer_instance

@[reassoc (attr := simp)] theorem pulledEpi_arrow (f : T ⟶ Y) (U : Subobject M) :
    pulledEpi f U ≫ (pulled f U).arrow = (pullback f).map U.arrow := by
  simp only [pulledEpi, Category.assoc, Subobject.isoOfEq, Subobject.ofLE_arrow,
    imageSubobject_arrow_comp]

/-- Whenever the inclusion remains monic, the pullback of its domain identifies
canonically with the underlying module of the pulled subobject. -/
def pulledIso (f : T ⟶ Y) (U : Subobject M) (h : Mono ((pullback f).map U.arrow)) :
    (pullback f).obj (U : Y.Modules) ≅ (pulled f U : T.Modules) := by
  have : Mono (pulledEpi f U) := mono_of_mono_fac (pulledEpi_arrow f U)
  have : IsIso (pulledEpi f U) := isIso_of_mono_of_epi _
  exact asIso (pulledEpi f U)

/-- The pullback identification is compatible with the original inclusion. -/
@[reassoc (attr := simp)]
theorem pulledIso_hom_arrow (f : T ⟶ Y) (U : Subobject M) (h : Mono ((pullback f).map U.arrow)) :
    (pulledIso f U h).hom ≫ (pulled f U).arrow = (pullback f).map U.arrow := by
  simp only [pulledIso, asIso_hom, pulledEpi_arrow]

section

open CategoryTheory.Subobject hiding pullback

variable (g : T ⟶ Y) {L L' : Subobject M} (v : L ≤ L')
    (hl : Mono ((pullback g).map L.arrow)) (hl' : Mono ((pullback g).map L'.arrow))

@[reassoc (attr := simp)]
theorem map_ofLE_pulledIso_hom :
    (pullback g).map (ofLE _ _ v) ≫ (pulledIso g L' hl').hom =
      (pulledIso g L hl).hom ≫ ofLE _ _ (pulled_mono g v) := by
  rw [← cancel_mono (pulled g L').arrow, Category.assoc, pulledIso_hom_arrow,
    ← Functor.map_comp, ofLE_arrow, Category.assoc, ofLE_arrow, pulledIso_hom_arrow]

variable {V : I → Subobject M}
    (he : pulled g (⨅ i, V i : Subobject M) = ⨅ i, pulled g (V i))
    (hm : Mono ((pullback g).map (⨅ i, V i : Subobject M).arrow))

/-- The comparison for an intersection whose inclusion pulls back to a
monomorphism with image the recomputed intersection. -/
def pulledInfIso :
    (pullback g).obj (⨅ i, V i : Subobject M) ≅ (⨅ i, pulled g (V i) : Subobject _) :=
  pulledIso g _ hm ≪≫ Subobject.isoOfEq _ _ he

@[reassoc (attr := simp)]
theorem pulledInfIso_hom_arrow :
    (pulledInfIso g he hm).hom ≫ (⨅ i, pulled g (V i)).arrow =
      (pullback g).map (⨅ i, V i : Subobject M).arrow := by
  simp only [pulledInfIso, Iso.trans_hom, Category.assoc, Subobject.isoOfEq, ofLE_arrow,
    pulledIso_hom_arrow]

end

section

open CategoryTheory.Subobject hiding pullback

variable (g : T ⟶ Y) {U V : I → Subobject M} (h : U ≤ V)
    (hu : pulled g (⨅ i, U i : Subobject M) = ⨅ i, pulled g (U i))
    (hv : pulled g (⨅ i, V i : Subobject M) = ⨅ i, pulled g (V i))
    (hm : Mono ((pullback g).map (⨅ i, V i : Subobject M).arrow))

local notation "incl" =>
  ((fun i ↦ pulled_mono g (h i)) : (fun i ↦ pulled g (U i)) ≤ (fun i ↦ pulled g (V i)))

/-- Naturality of pullback for inclusions of intersections. -/
@[reassoc]
theorem map_ofLE_pulledInfIso_hom
    (hn : Mono ((pullback g).map (⨅ i, U i : Subobject M).arrow)) :
    (pullback g).map (ofLE _ _ (iInf_mono h)) ≫ (pulledInfIso g hv hm).hom =
      (pulledInfIso g hu hn).hom ≫ ofLE _ _ (iInf_mono (incl)) := by
  simp only [pulledInfIso, Iso.trans_hom, map_ofLE_pulledIso_hom_assoc g (iInf_mono h) hn hm,
    Subobject.isoOfEq, Category.assoc, ofLE_comp_ofLE]

end

/-- Universal injectivity is invariant under ambient isomorphisms. -/
theorem mono_stepIso {N : Y.Modules} (e : M ≅ N) (U : Subobject M) (f : T ⟶ Y)
    (h : Mono ((pullback f).map U.arrow)) :
    Mono ((pullback f).map (Subobject.mapIsoToOrderIso e U).arrow) := by
  have he := (Subobject.mapIsoToOrderIsoObjIso e U).eq_inv_comp.mpr
    (Subobject.mapIsoToOrderIsoObjIso_hom_arrow e U)
  rw [he, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- A quasicoherent subobject stays quasicoherent when pullback
preserves its inclusion. -/
theorem isQuasicoherent_pulled (f : T ⟶ Y) (U : Subobject M) [(U : Y.Modules).IsQuasicoherent]
    (h : Mono ((pullback f).map U.arrow)) : (pulled f U : T.Modules).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent T.ringCatSheaf).prop_of_iso
    (pulledIso f U h) (isQuasicoherent_pullback f _)

/-- The image subobject of a morphism between quasicoherent sheaves is quasicoherent. -/
theorem isQuasicoherent_imageSubobject {N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (a : M ⟶ N) : (imageSubobject a : Y.Modules).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (imageSubobjectIso a).symm (isQuasicoherent_image a)

/-- The image of a pulled-back subobject is quasicoherent for any morphism of schemes
whenever the pullbacks of the ambient sheaf and subobject are quasicoherent (in particular
whenever both are quasicoherent on the target). -/
theorem isQuasicoherent_pulled_of_isQuasicoherent (f : T ⟶ Y) (U : Subobject M)
    [((pullback f).obj M).IsQuasicoherent] [((pullback f).obj (U : Y.Modules)).IsQuasicoherent] :
    (pulled f U : T.Modules).IsQuasicoherent :=
  isQuasicoherent_imageSubobject ((pullback f).map U.arrow)

/-- A scalar relation on an interval is preserved under arbitrary pullback. -/
theorem pulled_factors_sub_smul (f : T ⟶ Y) {b : M ⟶ M} {r : Γ(Y, ⊤)} {U V : Subobject M}
    (h : V.Factors (U.arrow ≫ (b - M.globalSectionsSmul r))) :
    (pulled f V).Factors ((pulled f U).arrow ≫
      ((pullback f).map b - ((pullback f).obj M).globalSectionsSmul (f.appTop r))) := by
  have H := pulled_factors f h
  rw [Functor.map_sub, pullback_map_globalSectionsSmul] at H
  exact H

end AlgebraicGeometry.Scheme.Modules
