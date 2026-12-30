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
open HomologicalComplex
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (a : F ⊣ G)

/-- The termwise unit on a single complex agrees with the unit in its one degree. -/
@[reassoc]
theorem mapHomologicalComplex_unit_app_single (n : ℤ) (M : C) :
    (a.mapHomologicalComplex (.up ℤ)).unit.app ((CochainComplex.singleFunctor C n).obj M) ≫
      (G.mapHomologicalComplex (.up ℤ)).map ((F.mapCochainComplexSingleFunctor n).hom.app M) =
    (CochainComplex.singleFunctor C n).map (a.unit.app M) ≫
      (G.mapCochainComplexSingleFunctor n).inv.app (F.obj M) := by
  ext i
  by_cases hi : i = n
  · subst i
    have e := a.unit.naturality (singleObjXSelf (.up ℤ) n M).hom
    simp only [Functor.id_map, Functor.comp_map, singleObjXSelf, singleObjXIsoOfEq,
      eqToIso.hom, eqToHom_map] at e
    simp only [CochainComplex.singleFunctor, Functor.id_obj, Functor.comp_obj,
      Functor.mapHomologicalComplex_obj_X, Functor.mapCochainComplexSingleFunctor,
      singleMapHomologicalComplex, NatIso.ofComponents_hom_app, comp_f,
      mapHomologicalComplex_unit_app_f, Functor.mapHomologicalComplex_map_f, ↓reduceDIte,
      eqToHom_map, NatIso.ofComponents_inv_app, single_map_f_self, singleObjXSelf,
      singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans]
    rw [← Category.assoc, e, Category.assoc, eqToHom_trans]
  · exact (isZero_single_obj_X (.up ℤ) n M _ hi).eq_of_src _ _

end CategoryTheory.Adjunction
