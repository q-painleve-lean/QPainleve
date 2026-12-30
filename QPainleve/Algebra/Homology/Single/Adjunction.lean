/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.Adjunction

/-! # Adjunction units on single complexes -/

public section

namespace CategoryTheory.Adjunction
open Limits HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
    {F : C ⥤ D} {G : D ⥤ C} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (a : F ⊣ G) {ι : Type*} (c : ComplexShape ι) [DecidableEq ι]

/-- The termwise unit on a single complex agrees with the unit in its one degree. -/
@[reassoc]
theorem mapHomologicalComplex_unit_app_single (n : ι) (M : C) :
    (a.mapHomologicalComplex c).unit.app ((single C c n).obj M) ≫
      (G.mapHomologicalComplex c).map ((singleMapHomologicalComplex F c n).hom.app M) =
    (single C c n).map (a.unit.app M) ≫
      (singleMapHomologicalComplex G c n).inv.app (F.obj M) := by
  ext i
  by_cases hi : i = n
  · subst i
    have e := a.unit.naturality (singleObjXSelf c n M).hom
    simp only [Functor.id_map, Functor.comp_map, singleObjXSelf, singleObjXIsoOfEq,
      eqToIso.hom, eqToHom_map] at e
    simp only [Functor.id_obj, Functor.comp_obj, Functor.mapHomologicalComplex_obj_X,
      singleMapHomologicalComplex, NatIso.ofComponents_hom_app, comp_f,
      mapHomologicalComplex_unit_app_f, Functor.mapHomologicalComplex_map_f, ↓reduceDIte,
      eqToHom_map, NatIso.ofComponents_inv_app, single_map_f_self, singleObjXSelf,
      singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans]
    rw [← Category.assoc, e, Category.assoc, eqToHom_trans]
  · exact (isZero_single_obj_X c n M _ hi).eq_of_src _ _

end CategoryTheory.Adjunction
