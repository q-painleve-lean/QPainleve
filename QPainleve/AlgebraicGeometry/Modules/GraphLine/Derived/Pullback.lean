/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Equivalence
public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.ExactFunctor
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Ideal
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.CategoryTheory.Functor.Basic

/-! # Flat base change and the defining ideal of a derived graph line -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [Flat p] (H : IsPullback p q f g) (n : ℤ)

include H in
/-- Pull back a graph-line complex by the exact functor on ambient modules. -/
theorem singleCore_graphLineProperty_pullback
    {K : Core (DerivedCategory X.Modules)} (h : f.graphLineProperty.singleCore n K) :
    q.graphLineProperty.singleCore n ((pullback p).mapDerivedCategory.core.obj K) :=
  h.mapDerivedCategory fun _ ↦ H.graphLineProperty_pullback

/-- Flat pullback on the full groupoid of graph-line complexes. -/
def derivedGraphLinePullback :
    (f.graphLineProperty.singleCore n).FullSubcategory ⥤
      (q.graphLineProperty.singleCore n).FullSubcategory :=
  (q.graphLineProperty.singleCore n).lift
    ((f.graphLineProperty.singleCore n).ι ⋙ (pullback p).mapDerivedCategory.core)
    fun K ↦ H.singleCore_graphLineProperty_pullback n K.property

/-- The inclusion identifies derived graph-line pullback with ambient pullback. -/
theorem derivedGraphLinePullback_comp_ι :
    H.derivedGraphLinePullback n ⋙ (q.graphLineProperty.singleCore n).ι =
      (f.graphLineProperty.singleCore n).ι ⋙ (pullback p).mapDerivedCategory.core := by rfl

variable (K : (f.graphLineProperty.singleCore n).FullSubcategory)

@[simp] theorem derivedGraphLinePullback_obj_obj :
    ((H.derivedGraphLinePullback n).obj K).obj =
      (pullback p).mapDerivedCategory.core.obj K.obj := by rfl

@[simp] theorem derivedGraphLinePullback_map_hom
    {K L : (f.graphLineProperty.singleCore n).FullSubcategory} (a : K ⟶ L) :
    ((H.derivedGraphLinePullback n).map a).hom =
      eqToHom (H.derivedGraphLinePullback_obj_obj n K) ≫
        (pullback p).mapDerivedCategory.core.map a.hom ≫
        eqToHom (H.derivedGraphLinePullback_obj_obj n L).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (H.derivedGraphLinePullback_comp_ι n) a
    (H.derivedGraphLinePullback_obj_obj n K) (H.derivedGraphLinePullback_obj_obj n L)

/-- Cohomology identifies pullback of a graph-line complex with pullback
of its graph sheaf, naturally in the complex. -/
def derivedGraphLinePullbackHomologyIso :
    H.derivedGraphLinePullback n ⋙ (q.graphLineProperty.singleCoreEquiv n).functor ≅
      (f.graphLineProperty.singleCoreEquiv n).functor ⋙ H.graphLinePullback :=
  (q.graphLineProperty.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (H.derivedGraphLinePullback n)
      (eqToIso (q.graphLineProperty.singleCoreEquiv_functor_comp_ι n)) ≪≫
    Functor.isoWhiskerLeft (f.graphLineProperty.singleCore n).ι
      ((pullback p).mapDerivedCategoryCompHomologyFunctorIso n).core ≪≫
    Functor.isoWhiskerRight
      (eqToIso (f.graphLineProperty.singleCoreEquiv_functor_comp_ι n)).symm (pullback p).core)

@[simp] theorem derivedGraphLinePullbackHomologyIso_hom_app_hom :
    ((H.derivedGraphLinePullbackHomologyIso n).hom.app K).hom =
      eqToHom (by simp only [Functor.comp_obj, ObjectProperty.singleCoreEquiv_functor_obj_obj,
        derivedGraphLinePullback_obj_obj]; rfl) ≫
      ((pullback p).mapDerivedCategoryCompHomologyFunctorIso n).core.hom.app K.obj ≫
      (pullback p).core.map (eqToHom
        (f.graphLineProperty.singleCoreEquiv_functor_obj_obj n K).symm) := by
  erw [derivedGraphLinePullbackHomologyIso, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.whiskeringRight_preimage_app, Iso.trans_hom, Iso.trans_hom,
    NatTrans.comp_app, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
    Functor.whiskerLeft_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    eqToIso.hom, eqToIso.inv, CategoryTheory.eqToHom_app, CategoryTheory.eqToHom_app]
  rfl

@[simp] theorem derivedGraphLinePullbackHomologyIso_inv_app_hom :
    ((H.derivedGraphLinePullbackHomologyIso n).inv.app K).hom =
      (pullback p).core.map (eqToHom
        (f.graphLineProperty.singleCoreEquiv_functor_obj_obj n K)) ≫
      ((pullback p).mapDerivedCategoryCompHomologyFunctorIso n).core.inv.app K.obj ≫
      eqToHom (by simp only [Functor.comp_obj, ObjectProperty.singleCoreEquiv_functor_obj_obj,
        derivedGraphLinePullback_obj_obj]; rfl) := by
  erw [derivedGraphLinePullbackHomologyIso, Functor.FullyFaithful.preimageIso_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, Iso.trans_inv, Iso.trans_inv,
    NatTrans.comp_app, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Iso.symm_inv,
    Functor.whiskerLeft_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    eqToIso.inv, eqToIso.hom, CategoryTheory.eqToHom_app, CategoryTheory.eqToHom_app]
  erw [Category.assoc]
  rfl

/-- Flat base change pulls back the ideal, retaining the scheme structure
even over nonreduced test schemes. -/
@[simp] theorem graphLineIdeal_derivedGraphLinePullback :
    q.graphLineIdeal ((q.graphLineProperty.singleCoreEquiv n).functor.obj
      ((H.derivedGraphLinePullback n).obj K)) =
      (f.graphLineIdeal ((f.graphLineProperty.singleCoreEquiv n).functor.obj K)).comap p := by
  rw [← H.graphLineIdeal_pullback]
  exact q.graphLineIdeal_congr ((H.derivedGraphLinePullbackHomologyIso n).hom.app K).hom.iso

include H in
/-- Test the pullback against a proposed section using the original ideal.
The line is prescribed by the direct image of the original cohomology.
No separatedness or reduction of the base is needed. -/
theorem graphLineIdeal_le_ker_iff_iso_singleFunctor_pushforward (t : SplitEpi q) :
    f.graphLineIdeal ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) ≤
        (t.section_ ≫ p).ker ↔
      Nonempty ((pullback p).mapDerivedCategory.obj K.obj.of ≅
        (singleFunctor Y.Modules n).obj ((pushforward t.section_).obj
          ((pullback g).obj ((pushforward f).obj
            ((homologyFunctor X.Modules n).obj K.obj.of))))) := by
  let e := (f.graphLineProperty.singleCoreEquiv n).unitIso.hom.app K
  have he := (f.graphLineProperty.singleCoreEquiv_inverse_obj_obj n
    ((f.graphLineProperty.singleCoreEquiv n).functor.obj K)).trans
      (congrArg (singleFunctor X.Modules n).core.obj
        (f.graphLineProperty.singleCoreEquiv_functor_obj_obj n K))
  let a := (pullback p).mapDerivedCategory.mapIso
    (e.hom.iso ≪≫ eqToIso (congrArg Core.of he)) ≪≫
    ((pullback p).mapDerivedCategorySingleFunctor n).app
      ((homologyFunctor X.Modules n).obj K.obj.of)
  rw [H.graphLineIdeal_le_ker_iff_iso_pushforward, ObjectProperty.singleCoreEquiv_functor_obj_obj]
  exact ((Functor.FullyFaithful.ofFullyFaithful
    (singleFunctor Y.Modules n)).nonempty_iso_obj_iff).symm.trans
      (Iso.isoCongrLeft a.symm).nonempty_congr

end CategoryTheory.IsPullback
