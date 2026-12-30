/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Stack
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Stack
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Normalized

/-!
# Derived graph lines with prescribed evaluation

For a separated flat morphism, points with a line form the fpqc stack
of graph sheaves placed in one fixed degree. We normalize the coefficient
so that evaluation against the reference line recovers the prescribed line.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Over TauCeti.AlgebraicGeometry Pseudofunctor
open MonoidalCategory DerivedCategory
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable [∀ U : Scheme.{u}, HasDerivedCategory.{u} U.Modules]
    {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [Flat f] (n : ℤ)
    (V : InvertibleSheaf X)

local notation "G" => Hom.singleGraphLines f n
local notation "A" => Hom.derivedGraphLineGroupoids f n
local notation "E" => normalizedGraphEquivalence f V
local notation "I" => graphLineImageEquivalence f
local notation "D" => Over.forget (Over.mk f) ⋙ Over.forget S
local notation "R" => InvertibleSheaf.pullback

/-- Classify derived graph lines with the normalization determined by `V`.
The equivalence is over the entire category of test schemes over `S`. -/
def normalizedDerivedGraphEquivalence :
    Bicategory.Equivalence (pointsWithLine f) (A).fullsubcategory :=
  (E).trans ((I).trans (G).essImageEquivalence)

local notation "F" => normalizedDerivedGraphEquivalence f n V

theorem normalizedDerivedGraphEquivalence_hom :
    (F).hom = (E).hom ≫ (I).hom ≫ (G).essImageEquivalence.hom := by rfl

theorem normalizedDerivedGraphEquivalence_inv :
    (F).inv = ((G).essImageEquivalence.inv ≫ (I).inv) ≫ (E).inv := by rfl

@[simp] theorem normalizedDerivedGraphEquivalence_unit :
    (F).unit = ((E).trans ((I).trans (G).essImageEquivalence)).unit ≪≫
      eqToIso (by
        rw [normalizedDerivedGraphEquivalence_hom, normalizedDerivedGraphEquivalence_inv]
        rfl) := by
  exact (Iso.trans_refl _).symm

@[simp] theorem normalizedDerivedGraphEquivalence_counit :
    (F).counit =
      eqToIso (by
        rw [normalizedDerivedGraphEquivalence_hom, normalizedDerivedGraphEquivalence_inv]
        rfl) ≪≫ ((E).trans ((I).trans (G).essImageEquivalence)).counit := by
  exact (Iso.refl_trans _).symm

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

local notation "Y" => Limits.pullback i.as.unop.hom f
local notation "q" => Limits.pullback.fst i.as.unop.hom f

@[simp] theorem normalizedDerivedGraphEquivalence_hom_obj_of
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    (((F).hom.app i).toFunctor.obj p).obj.of =
      (singleFunctor (Y).Modules n).obj ((pushforward (graphSection p.base)).obj
        (p.fiber.of.obj ⊗ ((R p.base.left).obj V).dual.obj)) := by
  change (((G).essImageEquivalence.hom.app i).toFunctor.obj
    (((I).hom.app i).toFunctor.obj (((E).hom.app i).toFunctor.obj p))).obj.of = _
  rw [StrongTrans.essImageEquivalence_hom, StrongTrans.toEssImageObjectProperty_app_obj_obj,
    Hom.singleGraphLines_app_toFunctor]
  change (singleFunctor (Y).Modules n).obj
    (((I).hom.app i).toFunctor.obj (((E).hom.app i).toFunctor.obj p)).obj.of = _
  erw [graphLineImageEquivalence_hom_obj f, normalizedGraphEquivalence_hom_obj_of f V i p]

/-- The normalized parametrization, viewed in the ambient derived groupoids,
has exactly the intrinsic single-degree graph lines as its essential image. -/
theorem normalizedDerivedGraphEquivalence_essImage :
    ((F).hom ≫ (A).ι).essImageObjectProperty.prop i = (q).graphLineProperty.singleCore n := by
  have := (F).isEquivalence_hom_app i
  rw [StrongTrans.essImageObjectProperty_prop, StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
  erw [Functor.essImage_comp_of_essSurj]
  change ((A).prop i).ι.essImage = _
  rw [CategoryTheory.ObjectProperty.essImage_ι, Hom.derivedGraphLineGroupoids_prop]
  exact CategoryTheory.ObjectProperty.isoClosure_eq_self ((q).graphLineProperty.singleCore n)

variable (K : (f.derivedGraphLineGroupoids n).Obj i)

local notation "H" => homologyFunctor (Scheme.Modules Y) n

@[simp] theorem normalizedDerivedGraphEquivalence_inv_obj :
    ((F).inv.app i).toFunctor.obj K =
      ((E).inv.app i).toFunctor.obj (((I).inv.app i).toFunctor.obj
        (((G).essImageEquivalence.inv.app i).toFunctor.obj K)) := by
  rw [normalizedDerivedGraphEquivalence_inv]
  rfl

/-- The sheaf used in the inverse construction is the sole cohomology sheaf. -/
def derivedGraphCoefficientIso :
    (((I).inv.app i).toFunctor.obj
      (((G).essImageEquivalence.inv.app i).toFunctor.obj K)).obj.of ≅ (H).obj K.obj.of :=
  eqToIso (congrArg Core.of (graphLineImageEquivalence_inv_obj f
    (((G).essImageEquivalence.inv.app i).toFunctor.obj K))) ≪≫
      ((f.singleGraphLinesInverseIso n i).hom.app K).iso

@[simp] theorem derivedGraphCoefficientIso_hom :
    (derivedGraphCoefficientIso f n i K).hom =
      eqToHom (congrArg Core.of (graphLineImageEquivalence_inv_obj f
        (((G).essImageEquivalence.inv.app i).toFunctor.obj K))) ≫
          ((f.singleGraphLinesInverseIso n i).hom.app K).iso.hom := by rfl

@[simp] theorem derivedGraphCoefficientIso_inv :
    (derivedGraphCoefficientIso f n i K).inv =
      ((f.singleGraphLinesInverseIso n i).hom.app K).iso.inv ≫
        eqToHom (congrArg Core.of (graphLineImageEquivalence_inv_obj f
          (((G).essImageEquivalence.inv.app i).toFunctor.obj K))).symm := by rfl

/-- The annihilator of the unique cohomology sheaf cuts out the recovered graph,
including the scheme structure over a nonreduced base. -/
theorem normalizedDerivedGraphEquivalence_inv_ker :
    let p := ((F).inv.app i).toFunctor.obj K
    (graphSection p.base).ker = (q).graphLineIdeal
      ⟨(H).core.obj K.obj, f.graphLineProperty_homology n i K⟩ := by
  let M := ((I).inv.app i).toFunctor.obj
    (((G).essImageEquivalence.inv.app i).toFunctor.obj K)
  rw [normalizedDerivedGraphEquivalence_inv_obj]
  refine (normalizedGraphEquivalence_inv_ker f V i M).trans ?_
  exact Hom.graphLineIdeal_congr _ (derivedGraphCoefficientIso f n i K)

/-- The normalized line is the direct image of the cohomology sheaf
tensored with the reference at the recovered point. -/
def normalizedDerivedGraphInverseLineIso :
    let p := ((F).inv.app i).toFunctor.obj K
    (pushforward q).obj ((H).obj K.obj.of) ⊗ ((R p.base.left).obj V).obj ≅ p.fiber.of.obj :=
  let M := ((I).inv.app i).toFunctor.obj
    (((G).essImageEquivalence.inv.app i).toFunctor.obj K)
  let p := ((E).inv.app i).toFunctor.obj M
  eqToIso (by rw [normalizedDerivedGraphEquivalence_inv_obj]; rfl) ≪≫
    (tensorRight ((R p.base.left).obj V).obj).mapIso
      ((pushforward q).mapIso (derivedGraphCoefficientIso f n i K).symm) ≪≫
        normalizedGraphInverseLineIso f V i M ≪≫
          eqToIso (by rw [normalizedDerivedGraphEquivalence_inv_obj])

@[simp] theorem normalizedDerivedGraphInverseLineIso_hom :
    let M := ((I).inv.app i).toFunctor.obj
      (((G).essImageEquivalence.inv.app i).toFunctor.obj K)
    let p := ((E).inv.app i).toFunctor.obj M
    (normalizedDerivedGraphInverseLineIso f n V i K).hom =
      eqToHom (by dsimp only [p, M]; rw [normalizedDerivedGraphEquivalence_inv_obj]) ≫
        (pushforward q).map (derivedGraphCoefficientIso f n i K).inv ▷
          ((R p.base.left).obj V).obj ≫ (normalizedGraphInverseLineIso f V i M).hom ≫
            eqToHom (by dsimp only [p, M]; rw [normalizedDerivedGraphEquivalence_inv_obj]) := by
  rfl

@[simp] theorem normalizedDerivedGraphInverseLineIso_inv :
    let M := ((I).inv.app i).toFunctor.obj
      (((G).essImageEquivalence.inv.app i).toFunctor.obj K)
    let p := ((E).inv.app i).toFunctor.obj M
    (normalizedDerivedGraphInverseLineIso f n V i K).inv =
      eqToHom (by dsimp only [p, M]; rw [normalizedDerivedGraphEquivalence_inv_obj]) ≫
        (normalizedGraphInverseLineIso f V i M).inv ≫
          (pushforward q).map (derivedGraphCoefficientIso f n i K).hom ▷
            ((R p.base.left).obj V).obj ≫
              eqToHom (by dsimp only [p, M]; rw [normalizedDerivedGraphEquivalence_inv_obj]) := by
  dsimp only
  erw [← Category.assoc, ← Category.assoc]
  rfl

section Evaluation

local notation "π" => pointsWithLineForgetPoint f
local notation "T" => Bicategory.Equivalence.hom I ≫
  Bicategory.Equivalence.hom (StrongTrans.essImageEquivalence G)

variable (W : (f.derivedGraphLineGroupoids n).fullsubcategory ⟶
    (overDiagram (Over.forget S)).core)

/-- A calculation of evaluation on the universal graph identifies the
second component of the equivalence. This is a modification, compatible
with changes of test scheme and automorphisms of the line. -/
def normalizedDerivedGraphEvaluationIso (e : GraphEvaluationComparison f V (T ≫ W)) :
    (F).hom ≫ W ≅ π :=
  Bicategory.associator (E).hom T W ≪≫ normalizedGraphEvaluationIso f V (T ≫ W) e

variable (e : GraphEvaluationComparison f V
  (((graphLineImageEquivalence f).hom ≫ (f.singleGraphLines n).essImageEquivalence.hom) ≫ W))
  (p : sigmaOver.Obj ((linesOn (Over.forget (Over.mk f) ⋙ Over.forget S)).fullsubcategory.core)
    i.as.unop)

@[simp] theorem normalizedDerivedGraphEvaluationIso_hom_app :
    ((normalizedDerivedGraphEvaluationIso f n V W e).hom.as.app i).toNatTrans.app p =
      eqToHom (by rw [normalizedDerivedGraphEquivalence_hom]; rfl) ≫
        ((normalizedGraphEvaluationIso f V (T ≫ W) e).hom.as.app i).toNatTrans.app p := by
  rfl

@[simp] theorem normalizedDerivedGraphEvaluationIso_inv_app :
    ((normalizedDerivedGraphEvaluationIso f n V W e).inv.as.app i).toNatTrans.app p =
      ((normalizedGraphEvaluationIso f V (T ≫ W) e).inv.as.app i).toNatTrans.app p ≫
        eqToHom (by rw [normalizedDerivedGraphEquivalence_hom]; rfl) := by
  rfl

end Evaluation

end AlgebraicGeometry.Scheme.Modules
