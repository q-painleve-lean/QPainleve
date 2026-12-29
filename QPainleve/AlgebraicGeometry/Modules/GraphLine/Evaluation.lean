/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Normalized

/-! # Evaluation of normalized graph lines

It suffices to identify the evaluation functor on each fixed graph,
naturally in its coefficient line. The resulting comparison is natural
on the entire groupoid, in both directions of the equivalence.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : SplitEpi f → InvertibleSheaf S)

local notation "C" => Core (InvertibleSheaf S)
local notation "P" => Discrete (SplitEpi f) × C
local notation "E" => InvertibleSheaf.tensorDualFamilyEquivalence V

variable [IsSeparated f] (W : f.graphLineProperty.FullSubcategory ⥤ Core (InvertibleSheaf S))
    (e : ∀ s, CategoryTheory.Prod.sectR (Discrete.mk s) (Core (InvertibleSheaf S)) ⋙
      f.graphLineEquiv.functor ⋙ W ≅ (tensorRight (V s)).core)

local notation "π" => CategoryTheory.Prod.snd (Discrete (SplitEpi f)) C

/-- On all graphs together, evaluation is the second projection after
restoring the reference line of the section. -/
def graphLineEvaluationIso : f.graphLineEquiv.functor ⋙ W ≅ (E).inverse ⋙ π :=
  Functor.isoOverDiscreteSnd _ _ e ≪≫
    (eqToIso (congrArg (· ⋙ π) (InvertibleSheaf.tensorDualFamilyEquivalence_inverse V))).symm

@[simp] theorem graphLineEvaluationIso_hom_app (p : P) :
    (f.graphLineEvaluationIso V W e).hom.app p =
      (e p.1.as).hom.app p.2 ≫ eqToHom (by
        rw [Functor.comp_obj, InvertibleSheaf.tensorDualFamilyEquivalence_inverse,
          Functor.overDiscrete_obj]
        rfl) := by
  simp only [graphLineEvaluationIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    eqToIso.inv, CategoryTheory.eqToHom_app, Functor.isoOverDiscreteSnd_hom_app,
    Category.assoc, eqToHom_trans]

@[simp] theorem graphLineEvaluationIso_inv_app (p : P) :
    (f.graphLineEvaluationIso V W e).inv.app p =
      eqToHom (by
        rw [Functor.comp_obj, InvertibleSheaf.tensorDualFamilyEquivalence_inverse,
          Functor.overDiscrete_obj]
        rfl) ≫ (e p.1.as).inv.app p.2 := by
  simp only [graphLineEvaluationIso, Iso.trans_inv, NatTrans.comp_app, Iso.symm_inv,
    eqToIso.hom, CategoryTheory.eqToHom_app, Functor.isoOverDiscreteSnd_inv_app,
    eqToHom_trans_assoc]

/-- The prescribed line is recovered functorially by evaluation, including
the action on automorphisms. -/
def normalizedGraphLineEvaluationIso :
    (f.normalizedGraphLineEquiv V).functor ⋙ W ≅ π :=
  (eqToIso (congrArg (· ⋙ W) (f.normalizedGraphLineEquiv_functor V))) ≪≫
    Functor.associator _ _ _ ≪≫
      Iso.inverseCompIso (G := (E).symm) (f.graphLineEvaluationIso V W e)

@[simp] theorem normalizedGraphLineEvaluationIso_hom_app (p : P) :
    (f.normalizedGraphLineEvaluationIso V W e).hom.app p =
      eqToHom (by rw [normalizedGraphLineEquiv_functor]; rfl) ≫
        (f.graphLineEvaluationIso V W e).hom.app ((E).functor.obj p) ≫
          (π).map ((E).unitIso.inv.app p) := by
  simp only [normalizedGraphLineEvaluationIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, CategoryTheory.eqToHom_app, Functor.associator_hom_app, Category.id_comp,
    Iso.inverseCompIso_hom_app, Equivalence.symm_counitIso, Iso.symm_hom]
  rfl

@[simp] theorem normalizedGraphLineEvaluationIso_inv_app (p : P) :
    (f.normalizedGraphLineEvaluationIso V W e).inv.app p =
      (π).map ((E).unitIso.hom.app p) ≫
        (f.graphLineEvaluationIso V W e).inv.app ((E).functor.obj p) ≫
          eqToHom (by rw [normalizedGraphLineEquiv_functor]; rfl) := by
  simp only [normalizedGraphLineEvaluationIso, Iso.trans_inv, NatTrans.comp_app,
    eqToIso.inv, CategoryTheory.eqToHom_app, Functor.associator_inv_app, Category.id_comp,
    Iso.inverseCompIso_inv_app, Equivalence.symm_counitIso, Iso.symm_inv, Category.assoc]
  rfl

/-- Conversely the recovered coefficient of a graph sheaf is its
evaluation, naturally in all isomorphisms of sheaves. -/
def normalizedGraphLineInverseSndIso :
    (f.normalizedGraphLineEquiv V).inverse ⋙ π ≅ W :=
  (Iso.isoInverseComp (G := f.normalizedGraphLineEquiv V)
    (f.normalizedGraphLineEvaluationIso V W e)).symm

@[simp] theorem normalizedGraphLineInverseSndIso_hom_app
    (M : f.graphLineProperty.FullSubcategory) :
    (f.normalizedGraphLineInverseSndIso V W e).hom.app M =
      (f.normalizedGraphLineEvaluationIso V W e).inv.app
        ((f.normalizedGraphLineEquiv V).inverse.obj M) ≫
          W.map ((f.normalizedGraphLineEquiv V).counitIso.hom.app M) := by
  rw [normalizedGraphLineInverseSndIso, Iso.symm_hom, Iso.isoInverseComp_inv_app]

@[simp] theorem normalizedGraphLineInverseSndIso_inv_app
    (M : f.graphLineProperty.FullSubcategory) :
    (f.normalizedGraphLineInverseSndIso V W e).inv.app M =
      W.map ((f.normalizedGraphLineEquiv V).counitIso.inv.app M) ≫
        (f.normalizedGraphLineEvaluationIso V W e).hom.app
          ((f.normalizedGraphLineEquiv V).inverse.obj M) := by
  rw [normalizedGraphLineInverseSndIso, Iso.symm_inv, Iso.isoInverseComp_hom_app]

end AlgebraicGeometry.Scheme.Hom
