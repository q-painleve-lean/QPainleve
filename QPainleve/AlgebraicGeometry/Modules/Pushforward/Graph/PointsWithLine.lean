/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Relative
public import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Desc
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.EssentialImage
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.CoreOver
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage

/-! # Graph direct image for points equipped with a line -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry Pseudofunctor Opposite
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

local notation "π" => Over.forget (Over.mk f)
local notation "B" => Over.pullback f ⋙ Over.forget X
local notation "η" => StrongTrans.toCoreOver (Over.mk f) (B)
  Descent.modulesPseudofunctor (relativeGraphPushforward f)

/-- The line coordinate of a point with a line, viewed as a module. -/
@[expose] def pointsWithLineForgetPoint : pointsWithLine f ⟶ (overDiagram (Over.forget S)).core :=
  sigmaOver.desc.{u, u + 1, u, u + 1} (S := Over.mk f) (G := (overDiagram (Over.forget S)).core)
    (StrongTrans.toCoreOver (Over.mk f) (Over.forget S) Descent.modulesPseudofunctor
      (Pseudofunctor.ObjectProperty.ι (linesOn (π ⋙ Over.forget S))).core)

section

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

@[simp] theorem pointsWithLineForgetPoint_obj_of
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLineForgetPoint f).app i).toFunctor.obj p).of = p.fiber.of.obj := by rfl

@[simp] theorem pointsWithLineForgetPoint_map_ι (a : i.as.unop ⟶ Over.mk f)
    {L N : Core (InvertibleSheaf i.as.unop.left)} (e : L ⟶ N) :
    (((pointsWithLineForgetPoint f).app i).toFunctor.map
      ((sigmaOver.ι ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) a).map e)).iso.hom =
        e.iso.hom.hom := by
  change ((sigmaOver.descApp.{u, u + 1, u, u + 1} (G := (overDiagram (Over.forget S)).core)
    (StrongTrans.toCoreOver (Over.mk f) (Over.forget S) Descent.modulesPseudofunctor
      (Pseudofunctor.ObjectProperty.ι (linesOn (π ⋙ Over.forget S))).core) i.as.unop).map
    ((sigmaOver.ι ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) a).map e)).iso.hom = _
  unfold sigmaOver.descApp
  erw [sigmaOver.descFunctor_map_ι]
  rfl

end

section

variable [IsAffineHom (Limits.pullback.diagonal f)]

/-- Send a relative point with a line to the direct image on its graph. -/
@[expose] def pointsWithLinePushforward : pointsWithLine f ⟶ (overDiagram B).core :=
  sigmaOver.desc.{u, u + 1, u, u + 1} (S := Over.mk f) (G := (overDiagram B).core) (η)

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

@[simp] theorem pointsWithLinePushforward_obj_of
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLinePushforward f).app i).toFunctor.obj p).of =
      (pushforward (graphSection p.base)).obj p.fiber.of.obj := by rfl

instance faithful_pointsWithLinePushforward_app :
    ((pointsWithLinePushforward f).app i).toFunctor.Faithful := by
  refine sigmaOver.faithful_desc_app.{u, u + 1, u, u + 1} (G := (overDiagram B).core) (η) i
    (h := ?_)
  intro a
  change ((SheafOfModules.isInvertible i.as.unop.left).ι ⋙
    pushforward ((relativeGraph f).app (Over.mk a))).core.Faithful
  exact Functor.core_faithful _

@[simp] theorem pointsWithLinePushforward_map_ι (a : i.as.unop ⟶ Over.mk f)
    {L N : Core (InvertibleSheaf i.as.unop.left)} (e : L ⟶ N) :
    (((pointsWithLinePushforward f).app i).toFunctor.map
      ((sigmaOver.ι ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) a).map e)).iso.hom =
        (pushforward (graphSection a)).map e.iso.hom.hom := by
  change ((sigmaOver.descApp.{u, u + 1, u, u + 1} (G := (overDiagram B).core) (η) i.as.unop).map
    ((sigmaOver.ι ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) a).map e)).iso.hom = _
  unfold sigmaOver.descApp
  erw [sigmaOver.descFunctor_map_ι]
  rfl

@[simp] theorem pointsWithLinePushforward_naturality_inv_app_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLinePushforward f).naturality a).inv.toNatTrans.app p).iso.hom =
      (pushforwardBaseChange ⟨(relativeGraph f).naturality
        (sigmaOver.lift a.as.unop p.base)⟩).app p.fiber.of.obj := by
  unfold pointsWithLinePushforward
  erw [sigmaOver.desc_naturality_inv_app]
  unfold StrongTrans.toCoreOver relativeGraphPushforward
  erw [StrongTrans.core_naturality_inv_app_iso, Iso.symm_hom, Iso.app_inv,
    Cat.Hom.toNatIso_inv, diagramPushforward_naturality_inv_app]
  rfl

/-- Projection after graph direct image recovers the line, naturally in both variables. -/
def pointsWithLinePushforwardCompIso :
    ((pointsWithLinePushforward f).app i).toFunctor ⋙
      (pushforward (Limits.pullback.fst i.as.unop.hom f)).core ≅
    ((pointsWithLineForgetPoint f).app i).toFunctor :=
  sigmaOver.descFunctorCompIso (F := (linesOn (π ⋙ Over.forget S)).fullsubcategory.core)
    (T := i.as.unop) (D := Core (Limits.pullback i.as.unop.hom f).Modules)
    (fun a ↦ ((SheafOfModules.isInvertible i.as.unop.left).ι ⋙ pushforward (graphSection a)).core)
    (pushforward (Limits.pullback.fst i.as.unop.hom f)).core
    (fun _ ↦ (SheafOfModules.isInvertible i.as.unop.left).ι.core)
    (fun a ↦ (Functor.isoWhiskerLeft (SheafOfModules.isInvertible i.as.unop.left).ι
      (Scheme.Hom.pushforwardSectionIso (Limits.pullback.fst i.as.unop.hom f)
        ⟨graphSection a, graphSection_fst a⟩)).core)

@[simp] theorem pointsWithLinePushforwardCompIso_hom_app_iso
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    ((pointsWithLinePushforwardCompIso f i).hom.app p).iso =
      (Scheme.Hom.pushforwardSectionIso (Limits.pullback.fst i.as.unop.hom f)
        ⟨graphSection p.base, graphSection_fst p.base⟩).app p.fiber.of.obj := by
  unfold pointsWithLinePushforwardCompIso
  erw [sigmaOver.descFunctorCompIso_hom_app]
  rfl

end

variable [IsSeparated f] (i : LocallyDiscrete (Over S)ᵒᵖ)

instance full_pointsWithLinePushforward_app :
    ((pointsWithLinePushforward f).app i).toFunctor.Full := by
  have : ∀ a : i.as.unop ⟶ Over.mk f, ((η).app (.mk (op (Over.mk a)))).toFunctor.Full := by
    intro a
    change ((SheafOfModules.isInvertible i.as.unop.left).ι ⋙
      pushforward ((relativeGraph f).app (Over.mk a))).core.Full
    exact Functor.core_full _
  apply (sigmaOver.full_desc_app_iff.{u, u + 1, u, u + 1} (G := (overDiagram B).core) (η) i).mpr
  intro a b x y e
  let s : SplitEpi (Limits.pullback.fst i.as.unop.hom f) := ⟨graphSection a, graphSection_fst a⟩
  let t : SplitEpi (Limits.pullback.fst i.as.unop.hom f) := ⟨graphSection b, graphSection_fst b⟩
  have ht : IsClosedImmersion t.section_ := inferInstanceAs (IsClosedImmersion (graphSection b))
  have he : graphSection a = graphSection b :=
    congrArg SplitEpi.section_
      (Scheme.Hom.eq_of_iso_pushforward_line s t x.of (M := y.of.obj) e.iso)
  ext1
  exact (graphSection_snd a).symm.trans (by rw [he, graphSection_snd])

/-- The intrinsic graph-line condition cuts out the relative essential image. -/
theorem pointsWithLinePushforward_essImage_iff
    (M : Core (Limits.pullback i.as.unop.hom f).Modules) :
    (pointsWithLinePushforward f).essImageObjectProperty.prop i M ↔
      (Limits.pullback.fst i.as.unop.hom f).graphLineProperty M := by
  rw [StrongTrans.essImageObjectProperty_prop, Scheme.Hom.graphLineProperty_iff_exists_closed]
  constructor
  · rintro ⟨p, ⟨e⟩⟩
    exact ⟨⟨graphSection p.base, graphSection_fst p.base⟩,
      inferInstanceAs (IsClosedImmersion (graphSection p.base)), p.fiber.of,
      ⟨e.inv.iso⟩⟩
  rintro ⟨s, -, L, ⟨e⟩⟩
  obtain ⟨a, ha⟩ := exists_graphSection_eq_of_comp_fst_eq_id (T := i.as.unop) s.section_ s.id
  let p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop :=
    ⟨a, Core.mk L⟩
  have he : (((pointsWithLinePushforward f).app i).toFunctor.obj p).of =
      (pushforward s.section_).obj L.obj := by
    rw [pointsWithLinePushforward_obj_of]
    change (pushforward (graphSection a)).obj L.obj = _
    rw [ha]
  exact ⟨p, ⟨Core.isoMk (eqToIso he ≪≫ e.symm)⟩⟩

section

variable (M : (pointsWithLinePushforward f).essImageObjectProperty.Obj i)

/-- The counit exhibits the original sheaf as the line on the recovered graph. -/
def pointsWithLinePushforwardInverseIso :
    let p := ((pointsWithLinePushforward f).essImageEquivalence.inv.app i).toFunctor.obj M
    M.obj.of ≅ (pushforward (graphSection p.base)).obj p.fiber.of.obj :=
  (((pointsWithLinePushforward f).essImageCounitIso i).inv.app M).hom.iso

/-- The recovered point has graph cut out by the annihilator, also over
nonreduced test schemes. -/
theorem pointsWithLinePushforward_inverse_ker :
    let p := ((pointsWithLinePushforward f).essImageEquivalence.inv.app i).toFunctor.obj M
    (graphSection p.base).ker = (Limits.pullback.fst i.as.unop.hom f).graphLineIdeal
      ⟨M.obj, (pointsWithLinePushforward_essImage_iff f i M.obj).mp M.property⟩ := by
  let p := ((pointsWithLinePushforward f).essImageEquivalence.inv.app i).toFunctor.obj M
  let h := (Scheme.Hom.graphLineProperty_iff _ _).mp
    ((pointsWithLinePushforward_essImage_iff f i M.obj).mp M.property)
  have := h.choose
  rw [Scheme.Hom.graphLineIdeal_eq _ _ h.choose_spec.choose]
  exact ((graphSection p.base).annihilator_eq_ker_of_iso_pushforward_line p.fiber.of
    h.choose_spec.choose (pointsWithLinePushforwardInverseIso f i M)).symm

/-- Recovery of the relative point commutes with arbitrary pullback. -/
@[simp] theorem pointsWithLinePushforward_inverse_base_map
    {j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j) :
    (((pointsWithLinePushforward f).essImageEquivalence.inv.app j).toFunctor.obj
      (((pointsWithLinePushforward f).essImageObjectProperty.fullsubcategory.map a).toFunctor.obj
        M)).base = a.as.unop ≫
          (((pointsWithLinePushforward f).essImageEquivalence.inv.app i).toFunctor.obj M).base :=
  sigmaOver.Hom.base_eq (((pointsWithLinePushforward f).essImageEquivalence.inv.naturality a).hom
    |>.toNatTrans.app M)

end

/-- The line recovered by the inverse equivalence is naturally the direct image. -/
def pointsWithLineInverseCompIso :
    ((pointsWithLinePushforward f).essImageObjectProperty.prop i).ι ⋙
      (pushforward (Limits.pullback.fst i.as.unop.hom f)).core ≅
    ((pointsWithLinePushforward f).essImageEquivalence.inv.app i).toFunctor ⋙
      ((pointsWithLineForgetPoint f).app i).toFunctor :=
  Functor.isoWhiskerRight ((pointsWithLinePushforward f).essImageCounitIso i).symm
    (((pointsWithLinePushforward f).essImageObjectProperty.prop i).ι ⋙
      (pushforward (Limits.pullback.fst i.as.unop.hom f)).core) ≪≫
      Functor.isoWhiskerLeft _ (pointsWithLinePushforwardCompIso f i)

@[simp] theorem pointsWithLineInverseCompIso_hom_app_iso
    (M : (pointsWithLinePushforward f).essImageObjectProperty.Obj i) :
    let p := ((pointsWithLinePushforward f).essImageEquivalence.inv.app i).toFunctor.obj M
    ((pointsWithLineInverseCompIso f i).hom.app M).iso =
      (pushforward (Limits.pullback.fst i.as.unop.hom f)).mapIso
        (pointsWithLinePushforwardInverseIso f i M) ≪≫
      (Scheme.Hom.pushforwardSectionIso (Limits.pullback.fst i.as.unop.hom f)
        ⟨graphSection p.base, graphSection_fst p.base⟩).app p.fiber.of.obj := by
  dsimp only
  unfold pointsWithLineInverseCompIso pointsWithLinePushforwardInverseIso
  erw [← pointsWithLinePushforwardCompIso_hom_app_iso]
  rfl

end AlgebraicGeometry.Scheme.Modules
