/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Restriction.Basic
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Flat
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-! # Restriction of flat pullback on the unbounded derived category -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w' w₁ w₂

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (p : Y ⟶ X) [Flat p] (U : X.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    [HasDerivedCategory.{w₁} U.toScheme.Modules] [HasDerivedCategory.{w₂} V.toScheme.Modules]

/-- Restricting a flat pullback to a smaller open of the source computes
the pullback of the restriction. -/
def derivedRestrictPullbackIso :
    (pullback p).mapDerivedCategory ⋙ V.ι.derivedRestrict ≅
      U.ι.derivedRestrict ⋙ (pullback (p.resLE U V e)).mapDerivedCategory :=
  Functor.isoWhiskerRight p.derivedPullbackIsoOfFlat.symm _ ≪≫
    CommSq.derivedPullbackCompDerivedRestrictIso (CommSq.mk (p.resLE_comp_ι e)).flip ≪≫
    Functor.isoWhiskerLeft _ (p.resLE U V e).derivedPullbackIsoOfFlat

private theorem derivedRestrictPullbackIso_eq :
    derivedRestrictPullbackIso p U V e =
      Functor.mapDerivedCategoryCompIso _ _ ≪≫
        NatIso.mapDerivedCategory (restrictPullbackIso p U V e) ≪≫
        (Functor.mapDerivedCategoryCompIso _ _).symm := by
  let g := p.resLE U V e
  let s := (CommSq.mk (p.resLE_comp_ι e)).flip
  have he : (restrictCompPullbackIso s).inv = (restrictPullbackIso p U V e).hom := by
    apply NatTrans.ext
    funext M
    rw [restrictCompPullbackIso_inv_app, pullbackCompIsoOfCommSq_inv_app_eq_flip,
      pullbackCompIsoOfCommSq_hom_app, restrictPullbackIso_hom_app, Category.assoc, Category.assoc]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.eq_comp_inv]
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso X.Modules (.up ℤ)) fun K ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app]
  rw [NatIso.mapDerivedCategory_hom,
    Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  have hid : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (Scheme.Modules.restrictFunctor U.ι ⋙ pullback g)) (.up ℤ)).hom.app K = 𝟙 _ :=
    CategoryTheory.congr_app (NatTrans.mapHomologicalComplex_id (.up ℤ)
      (Scheme.Modules.restrictFunctor U.ι ⋙ pullback g)) K
  simp only [derivedRestrictPullbackIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, Functor.whiskerRight_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.assoc,
    CommSq.derivedPullbackCompDerivedRestrictIso_hom_app]
  erw [hid, Q.map_id, Category.id_comp,
    ← V.ι.derivedRestrict.map_comp_assoc, ← p.derivedPullbackIsoOfFlat_hom_app_comp,
    Iso.inv_hom_id_app_assoc, g.derivedPullbackIsoOfFlat.hom.naturality_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp,
    g.derivedPullbackIsoOfFlat_hom_app_comp_assoc, IsIso.inv_hom_id_assoc, ← he]
  rfl

@[reassoc, simp]
theorem derivedRestrictPullbackIso_hom_app (K : DerivedCategory X.Modules) :
    (derivedRestrictPullbackIso p U V e).hom.app K =
      (Functor.mapDerivedCategoryCompIso (pullback p)
        (Scheme.Modules.restrictFunctor V.ι)).hom.app K ≫
      (NatTrans.mapDerivedCategory (restrictPullbackIso p U V e).hom).app K ≫
      (Functor.mapDerivedCategoryCompIso (Scheme.Modules.restrictFunctor U.ι)
        (pullback (p.resLE U V e))).inv.app K := by
  simp [derivedRestrictPullbackIso_eq]

@[reassoc, simp]
theorem derivedRestrictPullbackIso_inv_app (K : DerivedCategory X.Modules) :
    (derivedRestrictPullbackIso p U V e).inv.app K =
      (Functor.mapDerivedCategoryCompIso (Scheme.Modules.restrictFunctor U.ι)
        (pullback (p.resLE U V e))).hom.app K ≫
      (NatTrans.mapDerivedCategory (restrictPullbackIso p U V e).inv).app K ≫
      (Functor.mapDerivedCategoryCompIso (pullback p)
        (Scheme.Modules.restrictFunctor V.ι)).inv.app K := by
  simp [derivedRestrictPullbackIso_eq]

end AlgebraicGeometry.Scheme.Hom
