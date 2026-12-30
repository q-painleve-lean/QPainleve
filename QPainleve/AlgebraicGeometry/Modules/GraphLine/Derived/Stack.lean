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
@[expose] def derivedGraphLineGroupoids : (derivedOverDiagram B).core.ObjectProperty :=
  (f.singleGraphLines n).essImageObjectProperty

instance derivedGraphLineGroupoids_closedUnderMapObj :
    (f.derivedGraphLineGroupoids n).IsClosedUnderMapObj :=
  inferInstanceAs (f.singleGraphLines n).essImageObjectProperty.IsClosedUnderMapObj

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

/-- Membership on a test scheme is the intrinsic single-degree condition. -/
@[simp] theorem derivedGraphLineGroupoids_prop :
    (f.derivedGraphLineGroupoids n).prop i =
      (Limits.pullback.fst i.as.unop.hom f).graphLineProperty.singleCore n := by
  unfold derivedGraphLineGroupoids
  rw [ObjectProperty.singleCore_def, ← graphLineGroupoids_prop f i]
  exact (f.singleGraphLines n).essImageObjectProperty_prop i

instance singleGraphLines_full : ((f.singleGraphLines n).app i).toFunctor.Full :=
  @singleFamily_full _ _ _ B f.graphLineGroupoids
    (inferInstanceAs f.graphLineGroupoids.IsClosedUnderMapObj) n _ i

instance singleGraphLines_faithful : ((f.singleGraphLines n).app i).toFunctor.Faithful :=
  @singleFamily_faithful _ _ _ B f.graphLineGroupoids
    (inferInstanceAs f.graphLineGroupoids.IsClosedUnderMapObj) n _ i

instance derivedGraphLineGroupoids_isStack :
    (f.derivedGraphLineGroupoids n).fullsubcategory.IsStack (Scheme.fpqcTopology.over S) :=
  (Pseudofunctor.isStack_iff_of_isEquivalence (f.singleGraphLines n).toEssImageObjectProperty
    (fun _ ↦ inferInstance)).mp inferInstance

local notation "Y" => Limits.pullback i.as.unop.hom f
local notation "G" => singleGraphLines f n
local notation "L" => derivedGraphLineGroupoids f n

@[simp] theorem singleGraphLines_app_toFunctor :
    ((G).app i).toFunctor =
      (f.graphLineGroupoids.prop i).ι ⋙ (singleFunctor (Y).Modules n).core := by rfl

@[simp] theorem singleGraphLines_naturality_inv_app_iso_hom
    {j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j) (M : f.graphLineGroupoids.Obj i) :
    (((G).naturality a).inv.toNatTrans.app M).iso.hom =
      ((baseChangeMap f a.as.unop).derivedPullbackSingleHom n).app M.obj.of := by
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
      inv (((baseChangeMap f a.as.unop).derivedPullbackSingleHom n).app M.obj.of) := by
  unfold singleGraphLines
  erw [singleFamily_naturality_hom_app_iso_hom]
  rfl

/-- On every test scheme, the inverse of the stack equivalence is cohomology.
This comparison is natural in isomorphisms of the derived objects. -/
def singleGraphLinesInverseIso :
    ((G).essImageEquivalence.inv.app i).toFunctor ⋙ (f.graphLineGroupoids.prop i).ι ≅
      ((L).prop i).ι ⋙ (homologyFunctor (Y).Modules n).core :=
  Functor.isoWhiskerLeft
    (((G).essImageEquivalence.inv.app i).toFunctor ⋙ (f.graphLineGroupoids.prop i).ι)
    (singleFunctorCompHomologyFunctorIso (Y).Modules n).core.symm ≪≫
      Functor.isoWhiskerRight ((G).essImageCounitIso i)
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
        (((G).essImageEquivalence.inv.app i).toFunctor.obj K).obj ≫
      (homologyFunctor (Y).Modules n).core.map (((G).essImageCounitIso i).hom.app K).hom := by
  rfl

@[simp] theorem singleGraphLinesInverseIso_inv_app :
    (f.singleGraphLinesInverseIso n i).inv.app K =
      (homologyFunctor (Y).Modules n).core.map (((G).essImageCounitIso i).inv.app K).hom ≫
      (singleFunctorCompHomologyFunctorIso (Y).Modules n).core.hom.app
        (((G).essImageEquivalence.inv.app i).toFunctor.obj K).obj := by
  rfl

end AlgebraicGeometry.Scheme.Hom
