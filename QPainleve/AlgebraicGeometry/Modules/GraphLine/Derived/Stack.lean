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

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable [∀ U : Scheme.{u}, HasDerivedCategory.{u} U.Modules]
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] (n : ℤ)

local notation "B" => Functor.obj (Over.fiberProduct S) (Over.mk f)

/-- Place a line on a varying closed section in cohomological degree `n`. -/
abbrev singleGraphLines :
    f.graphLineGroupoids.fullsubcategory ⟶ (derivedOverDiagram B).core :=
  @singleFamily _ _ _ B f.graphLineGroupoids
    (inferInstanceAs f.graphLineGroupoids.IsClosedUnderMapObj) n fun a M ↦ by
    have H := isPullback_baseChangeMap f a.as.unop
    have hM := (congrFun (f.graphLineGroupoids_prop _) M.obj).mp M.property
    exact H.isIso_derivedPullbackSingleHom_app_of_graphLineProperty n hM

/-- Graph lines in degree `n` as a full subfamily of the derived module groupoids. -/
def derivedGraphLineGroupoids : (derivedOverDiagram B).core.ObjectProperty :=
  (f.singleGraphLines n).essImageObjectProperty

theorem derivedGraphLineGroupoids_eq :
    f.derivedGraphLineGroupoids n = (f.singleGraphLines n).essImageObjectProperty := by rfl

instance derivedGraphLineGroupoids_closedUnderMapObj :
    (f.derivedGraphLineGroupoids n).IsClosedUnderMapObj :=
  inferInstanceAs (f.singleGraphLines n).essImageObjectProperty.IsClosedUnderMapObj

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

/-- Membership on a test scheme is the intrinsic single-degree condition. -/
@[simp] theorem derivedGraphLineGroupoids_prop :
    (f.derivedGraphLineGroupoids n).prop i =
      (Limits.pullback.fst i.as.unop.hom f).graphLineProperty.singleCore n := by
  rw [derivedGraphLineGroupoids_eq, Pseudofunctor.StrongTrans.essImageObjectProperty_prop,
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
  (f.singleGraphLines n).essImageEquivalence

local notation "E" => singleGraphLinesEquivalence f n

/-- The inverse, unit and counit are those of the componentwise equivalence.
This identifies their components via the strong transformation API. -/
theorem singleGraphLinesEquivalence_eq :
    letI := (E).isEquivalence_hom_app
    (E) = (E).hom.equivalenceOfIsEquivalence := by
  unfold singleGraphLinesEquivalence
  rw [Pseudofunctor.StrongTrans.essImageEquivalence_eq]
  rfl

@[simp] theorem singleGraphLinesEquivalence_hom_comp_ι :
    (E).hom ≫ (f.derivedGraphLineGroupoids n).ι = f.singleGraphLines n := by
  unfold singleGraphLinesEquivalence
  rw [Pseudofunctor.StrongTrans.essImageEquivalence_hom]
  exact (G).toEssImageObjectProperty_comp_ι

instance derivedGraphLineGroupoids_isStack :
    (f.derivedGraphLineGroupoids n).fullsubcategory.IsStack (Scheme.fpqcTopology.over S) :=
  (Pseudofunctor.isStack_iff_of_isEquivalence (E).hom
    (fun _ ↦ (E).isEquivalence_hom_app _)).mp inferInstance

@[simp] theorem singleGraphLines_naturality_inv_app_iso_hom
    {j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j) (M : f.graphLineGroupoids.Obj i) :
    (((G).naturality a).inv.toNatTrans.app M).iso.hom =
      eqToHom (by rw [Cat.Hom.comp_toFunctor, singleGraphLines_app_toFunctor]; rfl) ≫
        ((baseChangeMap f a.as.unop).derivedPullbackSingleHom n).app M.obj.of ≫
          eqToHom (by rw [Cat.Hom.comp_toFunctor, singleGraphLines_app_toFunctor]; rfl) := by
  unfold singleGraphLines
  erw [singleFamily_naturality_inv_app_iso_hom]
  rfl

@[simp] theorem singleGraphLines_naturality_hom_app_iso_hom
    {j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j) (M : f.graphLineGroupoids.Obj i) :
    (((G).naturality a).hom.toNatTrans.app M).iso.hom =
      have : IsIso (((baseChangeMap f a.as.unop).derivedPullbackSingleHom n).app M.obj.of) :=
        let H := isPullback_baseChangeMap f a.as.unop
        H.isIso_derivedPullbackSingleHom_app_of_graphLineProperty n
          ((congrFun (f.graphLineGroupoids_prop i) M.obj).mp M.property)
      eqToHom (by rw [Cat.Hom.comp_toFunctor, singleGraphLines_app_toFunctor]; rfl) ≫
        inv (((baseChangeMap f a.as.unop).derivedPullbackSingleHom n).app M.obj.of) ≫
          eqToHom (by rw [Cat.Hom.comp_toFunctor, singleGraphLines_app_toFunctor]; rfl) := by
  unfold singleGraphLines
  erw [singleFamily_naturality_hom_app_iso_hom]
  rfl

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

/-- The forward equivalence carries isomorphisms, in particular line automorphisms,
to their images under the single-degree functor. -/
@[simp] theorem singleGraphLinesEquivalence_hom_map_hom
    {M N : f.graphLineGroupoids.Obj i} (φ : M ⟶ N) :
    (((E).hom.app i).toFunctor.map φ).hom =
      eqToHom (f.singleGraphLinesEquivalence_hom_obj n i M) ≫
        (singleFunctor (Y).Modules n).core.map φ.hom ≫
          eqToHom (f.singleGraphLinesEquivalence_hom_obj n i N).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (f.singleGraphLinesEquivalence_hom_app_comp_ι n i) φ
    (f.singleGraphLinesEquivalence_hom_obj n i M) (f.singleGraphLinesEquivalence_hom_obj n i N)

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

/-- Cohomology recovers an intrinsic graph line on the test scheme. -/
theorem graphLineProperty_homology :
    (Limits.pullback.fst i.as.unop.hom f).graphLineProperty
      ((homologyFunctor (Y).Modules n).core.obj K.obj) := by
  have h := (congrFun (f.derivedGraphLineGroupoids_prop n i) K.obj).mp K.property
  exact (((Limits.pullback.fst i.as.unop.hom f).graphLineProperty.singleCore_iff n K.obj).mp h).2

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
