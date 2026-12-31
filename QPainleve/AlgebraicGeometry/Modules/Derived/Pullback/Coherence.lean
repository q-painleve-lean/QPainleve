/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Composition

/-! # Coherence for unbounded derived pullbacks -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w t s

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{t} Z.Modules]

local notation "W" X:arg => HomologicalComplex.quasiIso (Scheme.Modules X) (ComplexShape.up ℤ)

variable (f : X ⟶ Y)

/-- Left unitality of the composition comparison. -/
theorem derivedPullback_id_comp :
    (derivedPullbackCompIso (𝟙 X) f).symm ≪≫ (Category.id_comp f).derivedPullbackCongr =
      isoWhiskerLeft f.derivedPullback (derivedPullbackIdIso X) ≪≫ rightUnitor _ := by
  ext : 1
  apply leftDerived_ext _ f.derivedPullbackComplexCounit (W Y)
  ext K
  simp only [NatTrans.comp_app, whiskerLeft_app, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Eq.derivedPullbackCongr_hom_app_comp, derivedPullbackCompIso_inv_app_comp_assoc,
    isoWhiskerLeft_hom, rightUnitor_hom_app]
  erw [Category.id_comp (f.derivedPullbackComplexCounit.app K),
    ← (derivedPullbackIdIso X).hom.naturality (f.derivedPullbackComplexCounit.app K),
    CochainComplex.derivedPullbackIdIso_hom_app, ← Q.map_comp]
  congr 3
  ext n : 1
  have e := NatTrans.congr_app (congrArg Iso.hom (pullback_id_comp f)) (K.X n)
  simpa using e

/-- Right unitality of the composition comparison. -/
theorem derivedPullback_comp_id :
    (derivedPullbackCompIso f (𝟙 Y)).symm ≪≫ (Category.comp_id f).derivedPullbackCongr =
      isoWhiskerRight (derivedPullbackIdIso Y) f.derivedPullback ≪≫ leftUnitor _ := by
  ext : 1
  apply leftDerived_ext _ f.derivedPullbackComplexCounit (W Y)
  ext K
  simp only [NatTrans.comp_app, whiskerLeft_app, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Eq.derivedPullbackCongr_hom_app_comp, derivedPullbackCompIso_inv_app_comp_assoc,
    isoWhiskerRight_hom, whiskerRight_app, leftUnitor_hom_app]
  erw [Category.id_comp (f.derivedPullbackComplexCounit.app K),
    CochainComplex.derivedPullbackIdIso_hom_app, map_comp, Category.assoc,
    f.derivedPullbackComplexCounit.naturality, ← Q.map_comp]
  congr 3
  ext n : 1
  have e := NatTrans.congr_app (congrArg Iso.hom (pullback_comp_id f)) (K.X n)
  simpa using e

/-- Both parenthesizations of a triple pullback give the same comparison. -/
theorem derivedPullback_assoc {T : Scheme.{u}} [HasDerivedCategory.{s} T.Modules]
    (g : Y ⟶ Z) (h : Z ⟶ T) :
    isoWhiskerLeft h.derivedPullback (derivedPullbackCompIso f g).symm ≪≫
        (derivedPullbackCompIso (f ≫ g) h).symm ≪≫ (Category.assoc f g h).derivedPullbackCongr =
      (associator h.derivedPullback g.derivedPullback f.derivedPullback).symm ≪≫
        isoWhiskerRight (derivedPullbackCompIso g h).symm f.derivedPullback ≪≫
          (derivedPullbackCompIso f (g ≫ h)).symm := by
  ext : 1
  apply leftDerived_ext _ (f ≫ g ≫ h).derivedPullbackComplexCounit (W T)
  ext K
  simp only [NatTrans.comp_app, whiskerLeft_app, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Eq.derivedPullbackCongr_hom_app_comp, derivedPullbackCompIso_inv_app_comp_assoc,
    derivedPullbackCompIso_inv_app_comp, isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerRight_app,
    associator_inv_app, Category.id_comp]
  rw [← (derivedPullbackCompIso f g).inv.naturality_assoc,
    derivedPullbackCompIso_inv_app_comp_assoc, ← f.derivedPullback.map_comp_assoc,
    derivedPullbackCompIso_inv_app_comp]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  erw [f.derivedPullbackComplexCounit.naturality_assoc, ← Q.map_comp, ← Q.map_comp]
  congr 5
  rw [Functor.comp_map, ← Q.map_comp]
  congr 1
  ext n : 1
  have e := NatTrans.congr_app (congrArg Iso.hom (pullback_assoc f g h)) (K.X n)
  simpa using e

end AlgebraicGeometry.Scheme.Hom
