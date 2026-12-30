/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Stack
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.TotalPullback
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single.Family
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.EssentialImage
import QPainleve.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# The fpqc stack of derived graph lines

Over a flat family, taking a sheaf on a closed section in one degree
is compatible with derived pullback along every map of test schemes.
The transition functors on the derived side are the ambient derived
pullbacks, including over nonreduced and non-Noetherian test schemes.
-/

public noncomputable section

open CategoryTheory DerivedCategory AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u v

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ)

local notation "B" => Functor.obj (Over.fiberProduct S) (Over.mk f)

section

variable [∀ U : Scheme.{u}, HasDerivedCategory.{v} U.Modules]

/-- Graph lines in degree `n` on each test scheme, defined without a flatness assumption. -/
def derivedGraphLineGroupoids : (derivedOverDiagram B).core.ObjectProperty where
  prop i := (Limits.pullback.fst i.as.unop.hom f).graphLineProperty.singleCore n

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

@[simp] theorem derivedGraphLineGroupoids_prop :
    (f.derivedGraphLineGroupoids n).prop i =
      (Limits.pullback.fst i.as.unop.hom f).graphLineProperty.singleCore n := by rfl

/-- Cohomology recovers an intrinsic graph line on the test scheme. -/
theorem graphLineProperty_homology (K : (f.derivedGraphLineGroupoids n).Obj i) :
    (Limits.pullback.fst i.as.unop.hom f).graphLineProperty
      ((homologyFunctor (Limits.pullback i.as.unop.hom f).Modules n).core.obj K.obj) :=
  (((Limits.pullback.fst i.as.unop.hom f).graphLineProperty.singleCore_iff n K.obj).mp K.property).2

instance derivedGraphLineGroupoids_closedUnderMapObj [Flat f] :
    (f.derivedGraphLineGroupoids n).IsClosedUnderMapObj where
  map_obj h a := (isPullback_baseChangeMap f a.as.unop).singleCore_graphLineProperty_derivedPullback
    n h

end

variable [∀ U : Scheme.{u}, HasDerivedCategory.{u} U.Modules] [Flat f]

/-- Place a line on a varying closed section in cohomological degree `n`. -/
abbrev singleGraphLines :
    f.graphLineGroupoids.fullsubcategory ⟶ (derivedOverDiagram B).core :=
  @singleFamily _ _ _ B f.graphLineGroupoids
    (inferInstanceAs f.graphLineGroupoids.IsClosedUnderMapObj) n fun a M ↦ by
    have H := isPullback_baseChangeMap f a.as.unop
    have hM := (congrFun (f.graphLineGroupoids_prop _) M.obj).mp M.property
    exact H.isIso_derivedPullbackSingleHom_app_of_graphLineProperty n hM

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

local notation "Y" => Limits.pullback i.as.unop.hom f
local notation "G" => singleGraphLines f n
local notation "L" => derivedGraphLineGroupoids f n

@[simp] theorem singleGraphLines_app_toFunctor :
    ((G).app i).toFunctor =
      (f.graphLineGroupoids.prop i).ι ⋙ (singleFunctor (Y).Modules n).core := by
  unfold singleGraphLines
  erw [singleFamily_app_toFunctor]
  rfl

/-- The intrinsic property agrees with the image of the single-degree comparison. -/
theorem derivedGraphLineGroupoids_eq :
    f.derivedGraphLineGroupoids n = (f.singleGraphLines n).essImageObjectProperty := by
  apply Pseudofunctor.ObjectProperty.ext
  intro i M
  rw [derivedGraphLineGroupoids_prop, Pseudofunctor.StrongTrans.essImageObjectProperty_prop,
    singleGraphLines_app_toFunctor, ObjectProperty.singleCore_def, ← graphLineGroupoids_prop f i]
  rfl

instance singleGraphLines_full : ((f.singleGraphLines n).app i).toFunctor.Full :=
  @singleFamily_full _ _ _ B f.graphLineGroupoids
    (inferInstanceAs f.graphLineGroupoids.IsClosedUnderMapObj) n _ i

instance singleGraphLines_faithful : ((f.singleGraphLines n).app i).toFunctor.Faithful :=
  @singleFamily_faithful _ _ _ B f.graphLineGroupoids
    (inferInstanceAs f.graphLineGroupoids.IsClosedUnderMapObj) n _ i

/-- Place ordinary graph lines in degree `n` and restrict to the full stack
determined by the essential image. -/
def singleGraphLinesEquivalence :
    Bicategory.Equivalence f.graphLineGroupoids.fullsubcategory
      (f.derivedGraphLineGroupoids n).fullsubcategory :=
  (f.singleGraphLines n).essImageEquivalenceOfEq (f.derivedGraphLineGroupoids_eq n)

local notation "E" => singleGraphLinesEquivalence f n

/-- The inverse, unit and counit are those of the componentwise equivalence.
This identifies their components via the strong transformation API. -/
theorem singleGraphLinesEquivalence_eq :
    letI := (E).isEquivalence_hom_app
    (E) = (E).hom.equivalenceOfIsEquivalence := by
  unfold singleGraphLinesEquivalence
  exact (G).essImageEquivalenceOfEq_eq (f.derivedGraphLineGroupoids_eq n)

@[simp] theorem singleGraphLinesEquivalence_hom_comp_ι :
    (E).hom ≫ (f.derivedGraphLineGroupoids n).ι = f.singleGraphLines n := by
  unfold singleGraphLinesEquivalence
  exact (G).essImageEquivalenceOfEq_hom_comp_ι (f.derivedGraphLineGroupoids_eq n)

instance derivedGraphLineGroupoids_isStack :
    (f.derivedGraphLineGroupoids n).fullsubcategory.IsStack (Scheme.fpqcTopology.over S) :=
  (Pseudofunctor.isStack_iff_of_isEquivalence (E).hom
    (fun _ ↦ (E).isEquivalence_hom_app _)).mp inferInstance

theorem singleGraphLinesEquivalence_hom_app_comp_ι :
    ((E).hom.app i).toFunctor ⋙ ((L).prop i).ι =
      (f.graphLineGroupoids.prop i).ι ⋙ (singleFunctor (Y).Modules n).core := by
  rw [← singleGraphLines_app_toFunctor f n i]
  exact congrArg (fun η : f.graphLineGroupoids.fullsubcategory ⟶ (derivedOverDiagram B).core ↦
    (η.app i).toFunctor)
    (f.singleGraphLinesEquivalence_hom_comp_ι n)

@[simp] theorem singleGraphLinesEquivalence_hom_obj (M : f.graphLineGroupoids.Obj i) :
    (((E).hom.app i).toFunctor.obj M).obj =
      (singleFunctor (Y).Modules n).core.obj M.obj :=
  Functor.congr_obj (f.singleGraphLinesEquivalence_hom_app_comp_ι n i) M

/-- On every test scheme, the inverse of the stack equivalence is cohomology.
This comparison is natural in isomorphisms of the derived objects. -/
def singleGraphLinesInverseIso :
    ((E).inv.app i).toFunctor ⋙ (f.graphLineGroupoids.prop i).ι ≅
      ((L).prop i).ι ⋙ (homologyFunctor (Y).Modules n).core :=
  Functor.isoWhiskerLeft
    (((E).inv.app i).toFunctor ⋙ (f.graphLineGroupoids.prop i).ι)
    (singleFunctorCompHomologyFunctorIso (Y).Modules n).core.symm ≪≫
      eqToIso (by
        rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
        change _ = (((E).inv.app i).toFunctor ⋙ ((E).hom.app i).toFunctor ⋙
          ((L).prop i).ι) ⋙ (homologyFunctor (Y).Modules n).core
        rw [singleGraphLinesEquivalence_hom_app_comp_ι]
        rfl) ≪≫
      Functor.isoWhiskerRight
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (E).counit i))
        (((L).prop i).ι ⋙ (homologyFunctor (Y).Modules n).core)

variable (K : (f.derivedGraphLineGroupoids n).Obj i)

@[simp] theorem singleGraphLinesInverseIso_hom_app :
    (f.singleGraphLinesInverseIso n i).hom.app K =
      (singleFunctorCompHomologyFunctorIso (Y).Modules n).core.inv.app
        (((E).inv.app i).toFunctor.obj K).obj ≫
      eqToHom (by
        erw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          singleGraphLinesEquivalence_hom_obj]
        rfl) ≫
      (homologyFunctor (Y).Modules n).core.map
        (((E).counit.hom.as.app i).toNatTrans.app K).hom := by
  unfold singleGraphLinesInverseIso
  erw [Iso.trans_hom, NatTrans.comp_app, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    CategoryTheory.eqToHom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

@[simp] theorem singleGraphLinesInverseIso_inv_app :
    (f.singleGraphLinesInverseIso n i).inv.app K =
      (homologyFunctor (Y).Modules n).core.map
        (((E).counit.inv.as.app i).toNatTrans.app K).hom ≫
      eqToHom (by
        erw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          singleGraphLinesEquivalence_hom_obj]
        rfl) ≫
      (singleFunctorCompHomologyFunctorIso (Y).Modules n).core.hom.app
        (((E).inv.app i).toFunctor.obj K).obj := by
  unfold singleGraphLinesInverseIso
  erw [Iso.trans_inv, NatTrans.comp_app, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv,
    CategoryTheory.eqToHom_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
  erw [← Category.assoc]
  rfl

end AlgebraicGeometry.Scheme.Hom
