/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Composition
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Coherence
import all TauCeti.AlgebraicGeometry.Modules.Derived.Pullback

/-! # Unit laws and associativity of total direct images -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w t s

namespace AlgebraicGeometry.Scheme.Hom

local notation "A" f:arg => derivedPullbackTotalDirectImageAdjunction f

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{t} Z.Modules]

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Pullback transport is adjoint to direct image transport in the reverse direction. -/
@[simp]
theorem _root_.Eq.conjugateEquiv_derivedPullbackCongr_hom {f g : X ⟶ Y} (e : f = g) :
    conjugateEquiv (A g) (A f) e.derivedPullbackCongr.hom =
      e.symm.totalDirectImageCongr.hom := by
  subst e
  simp

/-- Left unitality of the comparison for total direct images. -/
theorem totalDirectImage_id_comp :
    (Category.id_comp f).symm.totalDirectImageCongr ≪≫
      totalDirectImageCompIso (𝟙 X) f =
      (leftUnitor f.totalDirectImage).symm ≪≫
        isoWhiskerRight (totalDirectImageIdIso X).symm f.totalDirectImage := by
  have e := congrArg Iso.hom (derivedPullback_id_comp f)
  simp only [Iso.trans_hom, isoWhiskerLeft_hom, Iso.symm_hom] at e
  have h := congrArg (conjugateEquiv (A f)
    ((A f).comp (A (𝟙 X)))) e
  rw [← conjugateEquiv_comp _ (A (𝟙 X ≫ f)),
    ← conjugateEquiv_comp _ ((A f).comp Adjunction.id)] at h
  ext : 1
  simpa only [Eq.conjugateEquiv_derivedPullbackCongr_hom, conjugateEquiv_whiskerLeft,
    conjugateEquiv_rightUnitor_hom, derivedPullbackIdIso,
    Adjunction.conjugateEquiv_leftAdjointIdIso_hom,
    conjugateEquiv_derivedPullbackCompIso_inv, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerRight_hom] using h

/-- Right unitality of the comparison for total direct images. -/
theorem totalDirectImage_comp_id :
    (Category.comp_id f).symm.totalDirectImageCongr ≪≫
      totalDirectImageCompIso f (𝟙 Y) =
      (rightUnitor f.totalDirectImage).symm ≪≫
        isoWhiskerLeft f.totalDirectImage (totalDirectImageIdIso Y).symm := by
  have e := congrArg Iso.hom (derivedPullback_comp_id f)
  simp only [Iso.trans_hom, isoWhiskerRight_hom, Iso.symm_hom] at e
  have h := congrArg (conjugateEquiv (A f)
    ((A (𝟙 Y)).comp (A f))) e
  rw [← conjugateEquiv_comp _ (A (f ≫ 𝟙 Y)),
    ← conjugateEquiv_comp _ (Adjunction.id.comp (A f))] at h
  ext : 1
  simpa only [Eq.conjugateEquiv_derivedPullbackCongr_hom, conjugateEquiv_whiskerRight,
    conjugateEquiv_leftUnitor_hom, derivedPullbackIdIso,
    Adjunction.conjugateEquiv_leftAdjointIdIso_hom,
    conjugateEquiv_derivedPullbackCompIso_inv, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerLeft_hom] using h

/-- Both ways of splitting a triple direct image into three successive
direct images agree after transporting along associativity. -/
theorem totalDirectImage_assoc {T : Scheme.{u}} [HasDerivedCategory.{s} T.Modules]
    (h : Z ⟶ T) :
    (Category.assoc f g h).symm.totalDirectImageCongr ≪≫
      totalDirectImageCompIso (f ≫ g) h ≪≫
      isoWhiskerRight (totalDirectImageCompIso f g) h.totalDirectImage ≪≫
        associator _ _ _ =
      totalDirectImageCompIso f (g ≫ h) ≪≫
        isoWhiskerLeft f.totalDirectImage (totalDirectImageCompIso g h) := by
  have e := congrArg Iso.hom (derivedPullback_assoc f g h)
  simp only [Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom] at e
  have a := congrArg (fun τ ↦ (associator h.derivedPullback g.derivedPullback
    f.derivedPullback).hom ≫ τ) e
  rw [Iso.hom_inv_id_assoc] at a
  have b := congrArg (conjugateEquiv (A (f ≫ g ≫ h))
    (((A h).comp (A g)).comp (A f))) a
  rw [← conjugateEquiv_comp _ ((A h).comp
        ((A g).comp (A f))),
    ← conjugateEquiv_comp _ ((A h).comp (A (f ≫ g))),
    ← conjugateEquiv_comp _ (A ((f ≫ g) ≫ h)),
    ← conjugateEquiv_comp _ ((A (g ≫ h)).comp (A f))] at b
  ext : 1
  simpa only [Eq.conjugateEquiv_derivedPullbackCongr_hom, conjugateEquiv_whiskerLeft,
    conjugateEquiv_whiskerRight,
    conjugateEquiv_associator_hom, conjugateEquiv_derivedPullbackCompIso_inv,
    Category.assoc, Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom] using b

end AlgebraicGeometry.Scheme.Hom
