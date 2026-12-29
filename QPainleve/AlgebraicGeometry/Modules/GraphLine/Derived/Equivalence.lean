/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Equivalence
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Equivalence

/-! # Reconstruction from a derived graph line -/

public noncomputable section

open TauCeti.AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (f : X ⟶ S)
    (n : ℤ) [IsSeparated f]

/-- A derived graph line of degree `n` on a separated morphism is equivalent,
including its automorphisms, to a section and a line on the base. -/
def derivedGraphLineEquiv : Discrete (SplitEpi f) × Core (InvertibleSheaf S) ≌
    (f.graphLineProperty.singleCore n).FullSubcategory :=
  f.graphLineEquiv.trans (f.graphLineProperty.singleCoreEquiv n).symm

/-- The forward functor forms the graph sheaf and places it in degree `n`. -/
theorem derivedGraphLineEquiv_functor :
    (f.derivedGraphLineEquiv n).functor =
      f.graphLineEquiv.functor ⋙ (f.graphLineProperty.singleCoreEquiv n).inverse := by rfl

/-- The inverse reconstructs the pair from cohomology. -/
theorem derivedGraphLineEquiv_inverse :
    (f.derivedGraphLineEquiv n).inverse =
      (f.graphLineProperty.singleCoreEquiv n).functor ⋙ f.graphLineEquiv.inverse := by rfl

@[simp] theorem derivedGraphLineEquiv_unitIso_hom_app
    (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    (f.derivedGraphLineEquiv n).unitIso.hom.app x =
      f.graphLineEquiv.unitIso.hom.app x ≫
        f.graphLineEquiv.inverse.map ((f.graphLineProperty.singleCoreEquiv n).counitIso.inv.app
          (f.graphLineEquiv.functor.obj x)) ≫
        eqToHom (by rw [derivedGraphLineEquiv_functor, derivedGraphLineEquiv_inverse]; rfl) := by
  erw [eqToHom_refl, Category.comp_id]
  simp [derivedGraphLineEquiv]

@[simp] theorem derivedGraphLineEquiv_unitIso_inv_app
    (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    (f.derivedGraphLineEquiv n).unitIso.inv.app x =
      eqToHom (by rw [derivedGraphLineEquiv_functor, derivedGraphLineEquiv_inverse]; rfl) ≫
        f.graphLineEquiv.inverse.map ((f.graphLineProperty.singleCoreEquiv n).counitIso.hom.app
          (f.graphLineEquiv.functor.obj x)) ≫ f.graphLineEquiv.unitIso.inv.app x := by
  erw [eqToHom_refl, Category.id_comp]
  simp [derivedGraphLineEquiv]

/-- Forgetting the graph condition gives the graph sheaf placed in degree `n`. -/
theorem derivedGraphLineEquiv_functor_comp_ι :
    (f.derivedGraphLineEquiv n).functor ⋙ (f.graphLineProperty.singleCore n).ι =
      f.graphLine ⋙ (singleFunctor X.Modules n).core := by
  rw [derivedGraphLineEquiv_functor, Functor.assoc,
    ObjectProperty.singleCoreEquiv_inverse_comp_ι, ← Functor.assoc, graphLineEquiv_functor_comp_ι]

@[simp] theorem derivedGraphLineEquiv_functor_obj_obj
    (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    ((f.derivedGraphLineEquiv n).functor.obj x).obj =
      (singleFunctor X.Modules n).core.obj (f.graphLine.obj x) := by
  rw [derivedGraphLineEquiv_functor, Functor.comp_obj,
    ObjectProperty.singleCoreEquiv_inverse_obj_obj, graphLineEquiv_functor_obj_obj]

@[simp] theorem derivedGraphLineEquiv_functor_map_hom
    {x y : Discrete (SplitEpi f) × Core (InvertibleSheaf S)} (a : x ⟶ y) :
    ((f.derivedGraphLineEquiv n).functor.map a).hom =
      eqToHom (f.derivedGraphLineEquiv_functor_obj_obj n x) ≫
        (singleFunctor X.Modules n).core.map (f.graphLine.map a) ≫
        eqToHom (f.derivedGraphLineEquiv_functor_obj_obj n y).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (f.derivedGraphLineEquiv_functor_comp_ι n) a
    (f.derivedGraphLineEquiv_functor_obj_obj n x) (f.derivedGraphLineEquiv_functor_obj_obj n y)

variable (K : (f.graphLineProperty.singleCore n).FullSubcategory)

@[simp] theorem derivedGraphLineEquiv_counitIso_hom_app :
    (f.derivedGraphLineEquiv n).counitIso.hom.app K =
      eqToHom (by rw [derivedGraphLineEquiv_functor, derivedGraphLineEquiv_inverse]; rfl) ≫
        (f.graphLineProperty.singleCoreEquiv n).inverse.map (f.graphLineEquiv.counitIso.hom.app
          ((f.graphLineProperty.singleCoreEquiv n).functor.obj K)) ≫
        (f.graphLineProperty.singleCoreEquiv n).unitIso.inv.app K := by
  erw [eqToHom_refl, Category.id_comp]
  simp [derivedGraphLineEquiv]

@[simp] theorem derivedGraphLineEquiv_counitIso_inv_app :
    (f.derivedGraphLineEquiv n).counitIso.inv.app K =
      (f.graphLineProperty.singleCoreEquiv n).unitIso.hom.app K ≫
        (f.graphLineProperty.singleCoreEquiv n).inverse.map (f.graphLineEquiv.counitIso.inv.app
          ((f.graphLineProperty.singleCoreEquiv n).functor.obj K)) ≫
        eqToHom (by rw [derivedGraphLineEquiv_functor, derivedGraphLineEquiv_inverse]; rfl) := by
  erw [eqToHom_refl, Category.comp_id]
  simp [derivedGraphLineEquiv]

theorem derivedGraphLineEquiv_inverse_obj :
    (f.derivedGraphLineEquiv n).inverse.obj K =
      f.graphLineEquiv.inverse.obj ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) := by rfl

@[simp] theorem derivedGraphLineEquiv_inverse_map
    {K L : (f.graphLineProperty.singleCore n).FullSubcategory} (a : K ⟶ L) :
    (f.derivedGraphLineEquiv n).inverse.map a =
      eqToHom (f.derivedGraphLineEquiv_inverse_obj n K) ≫
        f.graphLineEquiv.inverse.map ((f.graphLineProperty.singleCoreEquiv n).functor.map a) ≫
        eqToHom (f.derivedGraphLineEquiv_inverse_obj n L).symm :=
  Functor.congr_hom (f.derivedGraphLineEquiv_inverse n) a

/-- The equation of the reconstructed section is the annihilator of the
cohomology sheaf in the specified degree. -/
theorem derivedGraphLineEquiv_inverse_ker :
    ((f.derivedGraphLineEquiv n).inverse.obj K).1.as.section_.ker =
      f.graphLineIdeal ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) := by
  rw [derivedGraphLineEquiv_inverse_obj, graphLineEquiv_inverse_ker]

/-- Direct image of the cohomology sheaf recovers the line, naturally
in isomorphisms of complexes. -/
def derivedGraphLineEquivInverseSndIso :
    (f.derivedGraphLineEquiv n).inverse ⋙
      CategoryTheory.Prod.snd _ _ ⋙ (SheafOfModules.isInvertible S).ι.core ≅
    (f.graphLineProperty.singleCore n).ι ⋙
      (homologyFunctor X.Modules n).core ⋙ (pushforward f).core :=
  Functor.isoWhiskerLeft (f.graphLineProperty.singleCoreEquiv n).functor
    f.graphLineEquivInverseSndIso ≪≫
      eqToIso (congrArg (· ⋙ (pushforward f).core)
        (f.graphLineProperty.singleCoreEquiv_functor_comp_ι n))

@[simp] theorem derivedGraphLineEquivInverseSndIso_hom_app :
    (f.derivedGraphLineEquivInverseSndIso n).hom.app K =
      eqToHom (by rw [derivedGraphLineEquiv_inverse]; rfl) ≫
      f.graphLineEquivInverseSndIso.hom.app
        ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) ≫
      eqToHom (congrArg (pushforward f).core.obj
        (f.graphLineProperty.singleCoreEquiv_functor_obj_obj n K)) := by
  erw [derivedGraphLineEquivInverseSndIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, CategoryTheory.eqToHom_app]
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem derivedGraphLineEquivInverseSndIso_inv_app :
    (f.derivedGraphLineEquivInverseSndIso n).inv.app K =
      eqToHom (congrArg (pushforward f).core.obj
        (f.graphLineProperty.singleCoreEquiv_functor_obj_obj n K).symm) ≫
      f.graphLineEquivInverseSndIso.inv.app
        ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) ≫
      eqToHom (by rw [derivedGraphLineEquiv_inverse]; rfl) := by
  erw [derivedGraphLineEquivInverseSndIso, Iso.trans_inv, NatTrans.comp_app,
    eqToIso.inv, CategoryTheory.eqToHom_app]
  erw [eqToHom_refl, Category.comp_id]
  rfl

end AlgebraicGeometry.Scheme.Hom
