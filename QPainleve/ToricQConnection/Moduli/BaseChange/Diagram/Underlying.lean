/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.BaseChange.Diagram.Pseudofunctor
public import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Forgetting affine filtered modules over the parameter space -/

public noncomputable section

open CategoryTheory Module

universe w u

namespace QPainleve.ToricQConnection.affineParameters

open FilteredModule ModuleCat

variable {ι : Type*} {A B C : (affineParameters.{w} ι).Elements}
    {N : Type*} [AddCommGroup N] [Free ℤ N] [Fintype ι]
    (o : Orientation ℤ N (Fin 2)) (hN : finrank ℤ N = 2)
    (v : ι → N) (d : ι → ℤ)

variable (f : A ⟶ B) (g : B ⟶ C)
    (X : fibre.{w, u} o hN v d A)

/-- Underlying modules are extended by the usual module functor. -/
@[simp] theorem extend_carrier :
    ((extend o hN v d f).obj X).carrier = (extendScalars f.hom.hom).obj X.carrier := (rfl)

/-- Forgetting the composite comparison gives the module comparison. -/
theorem extendComp_hom_app_underlying (X : fibre.{w, w} o hN v d A) :
    ModuleCat.ofHom (X := (extendScalars (g.hom.hom.comp f.hom.hom)).obj X.carrier)
      (Y := (extendScalars g.hom.hom).obj ((extendScalars f.hom.hom).obj X.carrier))
      ((extendComp o hN v d f g _ rfl).hom.app X).equiv.toLinearMap =
        (extendScalarsComp f.hom.hom g.hom.hom).hom.app X.carrier := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on_range
    (ExtendScalars.span_range_oneTmul (g.hom.hom.comp f.hom.hom) X.carrier) fun x ↦ ?_
  have h := extendComp_hom_app_oneTmul o hN v d f g X _ rfl x
  exact h.trans
    (extendScalarsComp_hom_app_oneTmul f.hom.hom g.hom.hom X.carrier x).symm

/-- Forgetting the identity comparison gives the module unit constraint. -/
theorem extendId_hom_app_underlying (X : fibre.{w, w} o hN v d A) :
    ModuleCat.ofHom (X := (extendScalars (RingHom.id A.obj)).obj X.carrier)
      (Y := X.carrier) ((extendId o hN v d A).hom.app X).equiv.toLinearMap =
        (extendScalarsId A.obj).hom.app X.carrier := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on_range
    (ExtendScalars.span_range_oneTmul (RingHom.id A.obj) X.carrier) fun x ↦ ?_
  have h := extendId_hom_app_oneTmul o hN v d X x
  exact h.trans
    (extendScalarsId_hom_app_oneTmul X.carrier x).symm

local notation "U" => FilteredModule.forget

/-- Comparison of extending before and after forgetting the action and filtration. -/
def extendForget : extend.{w, u} o hN v d f ⋙ U ≅ U ⋙ extendScalars f.hom.hom :=
  NatIso.ofComponents (fun X ↦
    eqToIso ((FilteredModule.forget_obj ((extend o hN v d f).obj X)).trans
      ((extend_carrier o hN v d f X).trans
      (congrArg (extendScalars f.hom.hom).obj (FilteredModule.forget_obj X).symm)))) (by
        intro X Y a
        simp only [Functor.comp_map, FilteredModule.forget_map, Functor.map_comp, eqToHom_map,
          Category.assoc]
        erw [eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_trans_assoc]
        rfl)

@[simp] theorem extendForget_hom_app :
    (extendForget o hN v d f).hom.app X = eqToHom
      ((FilteredModule.forget_obj ((extend o hN v d f).obj X)).trans
        ((extend_carrier o hN v d f X).trans
        (congrArg (extendScalars f.hom.hom).obj (FilteredModule.forget_obj X).symm))) := by
  dsimp only [extendForget, NatIso.ofComponents_hom_app]
  erw [eqToIso.hom]

@[simp] theorem extendForget_inv_app :
    (extendForget o hN v d f).inv.app X = eqToHom
      ((FilteredModule.forget_obj ((extend o hN v d f).obj X)).trans
        ((extend_carrier o hN v d f X).trans
        (congrArg (extendScalars f.hom.hom).obj (FilteredModule.forget_obj X).symm))).symm := by
  dsimp only [extendForget, NatIso.ofComponents_inv_app]
  erw [eqToIso.inv]

/-- Compatibility of the forgetful comparison with the identity extension. -/
theorem extendForget_id (X : fibre.{w, w} o hN v d A) :
    (extendForget o hN v d (𝟙 A)).hom.app X ≫ (extendScalarsId A.obj).hom.app ((U).obj X) =
    (U).map ((extendId o hN v d A).hom.app X) := by
  rw [extendForget_hom_app, FilteredModule.forget_map]
  have h := (extendScalarsId A.obj).hom.naturality (eqToHom (FilteredModule.forget_obj X).symm)
  rw [eqToHom_map, Functor.id_map] at h
  erw [← extendId_hom_app_underlying o hN v d X] at h
  have hh := congrArg (eqToHom (FilteredModule.forget_obj
    ((extend o hN v d (𝟙 A)).obj X)) ≫ ·) h
  erw [eqToHom_trans_assoc] at hh
  exact hh

/-- Compatibility of the forgetful comparison with two successive scalar extensions. -/
theorem extendForget_comp (X : fibre.{w, w} o hN v d A) :
    (extendForget o hN v d (f ≫ g)).hom.app X ≫
      (extendScalarsComp f.hom.hom g.hom.hom).hom.app ((U).obj X) =
    (U).map ((extendComp o hN v d f g _ rfl).hom.app X) ≫
      (extendForget o hN v d g).hom.app ((extend o hN v d f).obj X) ≫
      (extendScalars g.hom.hom).map ((extendForget o hN v d f).hom.app X) := by
  have h := (extendScalarsComp f.hom.hom g.hom.hom).hom.naturality
    (eqToHom (FilteredModule.forget_obj X).symm)
  rw [Functor.comp_map, eqToHom_map, eqToHom_map, eqToHom_map] at h
  erw [← extendComp_hom_app_underlying o hN v d f g X] at h
  have hh := congrArg (eqToHom (FilteredModule.forget_obj
    ((extend o hN v d (f ≫ g)).obj X)) ≫ ·) h
  erw [eqToHom_trans_assoc] at hh
  simp only [extendForget_hom_app, FilteredModule.forget_map, eqToHom_map, Category.assoc,
    eqToHom_trans]
  exact hh

end QPainleve.ToricQConnection.affineParameters
