/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Relative
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Section
public import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Desc
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.EssentialImage
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core.Over
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage

/-!
# Graph direct image for points equipped with a line

Over a test scheme `T` over `S`, the source groupoid consists of pairs of an
`S`-point of `X` with values in `T` and a line on `T`. For separated `f : X ⟶ S`,
`(pointsWithLinePushforward f).essImageEquivalence` identifies this family with
the graph lines on `T ×[S] X`, compatibly with all changes of test scheme.
The inverse recovers the graph from the annihilator and the line by direct image.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Over TauCeti.AlgebraicGeometry Pseudofunctor Opposite
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

local notation "π" => Over.forget (Over.mk f)
local notation "B" => Over.pullback f ⋙ Over.forget X
local notation "η" => StrongTrans.toCoreOver (Over.mk f) (B)
  Descent.modulesPseudofunctor (relativeGraphPushforward f)

/-- The line coordinate of a point with a line, viewed as a module. -/
-- The pointwise map and both comparison arrows are typed over the underlying line.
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
  let A (b : i.as.unop ⟶ Over.mk f) :=
    (SheafOfModules.isInvertible i.as.unop.left).ι
  have h := sigmaOver.descFunctor_map_ι
    (F := (linesOn (π ⋙ Over.forget S)).fullsubcategory.core) (T := i.as.unop)
    (fun b ↦ (A b).core) a e
  exact congrArg (fun z ↦ z.iso.hom) h

@[simp] theorem pointsWithLineForgetPoint_naturality_hom_app_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLineForgetPoint f).naturality a).hom.toNatTrans.app p).iso.hom =
      𝟙 ((pullback a.as.unop.left).obj p.fiber.of.obj) := by
  unfold pointsWithLineForgetPoint
  erw [sigmaOver.desc_naturality_hom_app, StrongTrans.toCoreOver_naturality]
  rfl

@[simp] theorem pointsWithLineForgetPoint_naturality_inv_app_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLineForgetPoint f).naturality a).inv.toNatTrans.app p).iso.hom =
      𝟙 ((pullback a.as.unop.left).obj p.fiber.of.obj) := by
  unfold pointsWithLineForgetPoint
  erw [sigmaOver.desc_naturality_inv_app, StrongTrans.toCoreOver_naturality]
  rfl

end

section

variable [IsAffineHom (Limits.pullback.diagonal f)]

/-- Send a relative point with a line to the direct image on its graph. -/
-- The map and base-change formulas use the underlying direct images as endpoints.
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
  let A (b : i.as.unop ⟶ Over.mk f) :=
    (SheafOfModules.isInvertible i.as.unop.left).ι ⋙ pushforward (graphSection b)
  have h := sigmaOver.descFunctor_map_ι
    (F := (linesOn (π ⋙ Over.forget S)).fullsubcategory.core) (T := i.as.unop)
    (fun b ↦ (A b).core) a e
  exact congrArg (fun z ↦ z.iso.hom) h

@[simp] theorem pointsWithLinePushforward_naturality_inv_app_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLinePushforward f).naturality a).inv.toNatTrans.app p).iso.hom =
      (pushforwardBaseChange ⟨(relativeGraph f).naturality
        (sigmaOver.lift a.as.unop p.base)⟩).app p.fiber.of.obj := by
  unfold pointsWithLinePushforward
  erw [sigmaOver.desc_naturality_inv_app, StrongTrans.toCoreOver_naturality,
    relativeGraphPushforward_naturality_inv_app_iso_hom]
  rfl

@[simp] theorem pointsWithLinePushforward_naturality_hom_app_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLinePushforward f).naturality a).hom.toNatTrans.app p).iso.hom =
      letI h : p.fiber.of.obj.IsQuasicoherent :=
        InvertibleSheaf.isInvertible_le_isQuasicoherent _ _ p.fiber.of.property
      letI := @isIso_pushforwardBaseChange_relativeGraph X S f _ _ _
        (sigmaOver.lift a.as.unop p.base) p.fiber.of.obj h
      inv ((pushforwardBaseChange ⟨(relativeGraph f).naturality
        (sigmaOver.lift a.as.unop p.base)⟩).app p.fiber.of.obj) := by
  unfold pointsWithLinePushforward
  erw [sigmaOver.desc_naturality_hom_app, StrongTrans.toCoreOver_naturality,
    relativeGraphPushforward_naturality_hom_app_iso_hom]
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

@[simp] theorem pointsWithLinePushforwardCompIso_inv_app_iso
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    ((pointsWithLinePushforwardCompIso f i).inv.app p).iso =
      ((Scheme.Hom.pushforwardSectionIso (Limits.pullback.fst i.as.unop.hom f)
        ⟨graphSection p.base, graphSection_fst p.base⟩).app p.fiber.of.obj).symm := by
  unfold pointsWithLinePushforwardCompIso
  erw [sigmaOver.descFunctorCompIso_inv_app]
  rfl

/-- The projection comparison for graph lines respects change of test scheme. -/
@[reassoc] theorem pointsWithLinePushforwardCompIso_hom_app_baseChange
    {j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (pushforwardBaseChange (isPullback_baseChangeMap f a.as.unop).toCommSq).app
        (((pointsWithLinePushforward f).app i).toFunctor.obj p).of ≫
      (pushforward (Limits.pullback.fst j.as.unop.hom f)).map
        (((pointsWithLinePushforward f).naturality a).inv.toNatTrans.app p).iso.hom ≫
      ((pointsWithLinePushforwardCompIso f j).hom.app
        (((pointsWithLine f).map a).toFunctor.obj p)).iso.hom =
    (pullback a.as.unop.left).map ((pointsWithLinePushforwardCompIso f i).hom.app p).iso.hom := by
  erw [pointsWithLinePushforward_naturality_inv_app_iso_hom,
    pointsWithLinePushforwardCompIso_hom_app_iso, pointsWithLinePushforwardCompIso_hom_app_iso]
  exact pushforwardBaseChange_section
    (f := Limits.pullback.fst i.as.unop.hom f) (f' := Limits.pullback.fst j.as.unop.hom f)
    ⟨graphSection p.base, graphSection_fst p.base⟩
    ⟨graphSection (a.as.unop ≫ p.base), graphSection_fst _⟩
    ⟨(relativeGraph f).naturality (sigmaOver.lift a.as.unop p.base)⟩
    (isPullback_baseChangeMap f a.as.unop).toCommSq p.fiber.of.obj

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

/-- The recovered presentation is the inverse counit component of the image equivalence. -/
theorem pointsWithLinePushforwardInverseIso_eq :
    pointsWithLinePushforwardInverseIso f i M =
      (((pointsWithLinePushforward f).essImageCounitIso i).inv.app M).hom.iso := by rfl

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
theorem pointsWithLinePushforward_inverse_base_map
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

@[simp] theorem pointsWithLineInverseCompIso_inv_app_iso
    (M : (pointsWithLinePushforward f).essImageObjectProperty.Obj i) :
    let p := ((pointsWithLinePushforward f).essImageEquivalence.inv.app i).toFunctor.obj M
    ((pointsWithLineInverseCompIso f i).inv.app M).iso =
      ((Scheme.Hom.pushforwardSectionIso (Limits.pullback.fst i.as.unop.hom f)
        ⟨graphSection p.base, graphSection_fst p.base⟩).app p.fiber.of.obj).symm ≪≫
      ((pushforward (Limits.pullback.fst i.as.unop.hom f)).mapIso
        (pointsWithLinePushforwardInverseIso f i M)).symm := by
  dsimp only
  rw [← NatIso.inv_hom_app, ← Groupoid.inv_eq_inv, coreCategory_inv_iso,
    pointsWithLineInverseCompIso_hom_app_iso]
  rfl

private theorem inverseCompIso_hom_app
    (M : (pointsWithLinePushforward f).essImageObjectProperty.Obj i) :
    ((pointsWithLineInverseCompIso f i).hom.app M).iso.hom =
      (pushforward (Limits.pullback.fst i.as.unop.hom f)).map
        (((pointsWithLinePushforward f).essImageCounitIso i).inv.app M).hom.iso.hom ≫
      ((pointsWithLinePushforwardCompIso f i).hom.app
        (((pointsWithLinePushforward f).essImageEquivalence.inv.app i).toFunctor.obj
          M)).iso.hom := by
  unfold pointsWithLineInverseCompIso
  rfl

/-- Recovery of the line intertwines pullback with base change for the projection. -/
@[reassoc] theorem pointsWithLineInverseCompIso_hom_app_baseChange
    {j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (M : (pointsWithLinePushforward f).essImageObjectProperty.Obj i) :
    (pushforwardBaseChange (isPullback_baseChangeMap f a.as.unop).toCommSq).app M.obj.of ≫
      ((pointsWithLineInverseCompIso f j).hom.app
        (((pointsWithLinePushforward f).essImageObjectProperty.fullsubcategory.map a).toFunctor.obj
          M)).iso.hom ≫
      (((pointsWithLineForgetPoint f).app j).toFunctor.map
        (((pointsWithLinePushforward f).essImageEquivalence.inv.naturality a).hom.toNatTrans.app
          M)).iso.hom =
    (pullback a.as.unop.left).map ((pointsWithLineInverseCompIso f i).hom.app M).iso.hom := by
  let P := pointsWithLinePushforward f
  let R := P.essImageEquivalence.inv
  let N := (P.essImageObjectProperty.fullsubcategory.map a).toFunctor.obj M
  let u := (R.naturality a).hom.toNatTrans.app M
  let e := ((P.essImageCounitIso i).inv.app M).hom.iso.hom
  let e' := ((P.essImageCounitIso j).inv.app N).hom.iso.hom
  let p := (R.app i).toFunctor.obj M
  let F := pushforward (Limits.pullback.fst j.as.unop.hom f)
  have hh : e' ≫ ((P.app j).toFunctor.map u).iso.hom =
      (pullback (baseChangeMap f a.as.unop)).map e ≫
        ((P.naturality a).inv.toNatTrans.app p).iso.hom :=
    congrArg (fun z ↦ z.hom.iso.hom) (P.essImageCounitIso_inv_app_naturality a M)
  have hn : F.map ((P.app j).toFunctor.map u).iso.hom ≫
        ((pointsWithLinePushforwardCompIso f j).hom.app
          (((pointsWithLine f).map a).toFunctor.obj p)).iso.hom =
      ((pointsWithLinePushforwardCompIso f j).hom.app ((R.app j).toFunctor.obj N)).iso.hom ≫
        (((pointsWithLineForgetPoint f).app j).toFunctor.map u).iso.hom :=
    congrArg (fun z ↦ z.iso.hom) ((pointsWithLinePushforwardCompIso f j).hom.naturality u)
  erw [inverseCompIso_hom_app f j N, inverseCompIso_hom_app f i M, Category.assoc, ← hn,
    ← Functor.map_comp_assoc, hh, Functor.map_comp, Category.assoc]
  have hb := (pushforwardBaseChange (isPullback_baseChangeMap f a.as.unop).toCommSq).naturality e
  erw [← Category.assoc, ← hb, Category.assoc,
    pointsWithLinePushforwardCompIso_hom_app_baseChange f i a p, Functor.map_comp]
  rfl

end AlgebraicGeometry.Scheme.Modules
