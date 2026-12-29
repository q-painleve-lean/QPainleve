/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.Normalize
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.PointsWithLine

/-!
# Relative graph lines with prescribed evaluation

For a line `V` on `X`, normalize the coefficient on the graph of `a : T ⟶ X`
by the dual of `a^* V`. The point is still cut out by the annihilator, while
the prescribed line is obtained by tensoring the direct image with `a^* V`.
The equivalence includes pullback comparisons for arbitrary changes of test scheme.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Over TauCeti.AlgebraicGeometry Pseudofunctor
open MonoidalCategory
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : InvertibleSheaf X) [IsSeparated f]

local notation "P" => pointsWithLinePushforward f
local notation "N" => normalizePointsWithLine f V
local notation "D" => Over.forget (Over.mk f) ⋙ Over.forget S
local notation "R" => InvertibleSheaf.pullback

/-- Classify graph lines by their point and prescribed line over the test scheme. -/
def normalizedGraphEquivalence :
    Bicategory.Equivalence (pointsWithLine f) (P).essImageObjectProperty.fullsubcategory :=
  (N).trans (P).essImageEquivalence

local notation "E" => normalizedGraphEquivalence f V

theorem normalizedGraphEquivalence_hom :
    (E).hom = (N).hom ≫ (P).essImageEquivalence.hom := by rfl

theorem normalizedGraphEquivalence_inv :
    (E).inv = (P).essImageEquivalence.inv ≫ (N).inv := by rfl

@[simp] theorem normalizedGraphEquivalence_unit :
    (E).unit = ((N).trans (P).essImageEquivalence).unit ≪≫
      eqToIso (by rw [normalizedGraphEquivalence_hom, normalizedGraphEquivalence_inv]; rfl) := by
  exact (Iso.trans_refl _).symm

@[simp] theorem normalizedGraphEquivalence_counit :
    (E).counit =
      eqToIso (by rw [normalizedGraphEquivalence_hom, normalizedGraphEquivalence_inv]; rfl) ≪≫
      ((N).trans (P).essImageEquivalence).counit := by
  exact (Iso.refl_trans _).symm

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

@[simp] theorem normalizedGraphEquivalence_hom_obj_of
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    (((E).hom.app i).toFunctor.obj p).obj.of =
      (pushforward (graphSection p.base)).obj
        (p.fiber.of.obj ⊗ ((R p.base.left).obj V).dual.obj) := by
  change (((P).essImageEquivalence.hom.app i).toFunctor.obj
    (((N).hom.app i).toFunctor.obj p)).obj.of = _
  rw [normalizePointsWithLine_hom_obj, StrongTrans.essImageEquivalence_hom]
  rfl

variable (M : (pointsWithLinePushforward f).essImageObjectProperty.Obj i)

/-- The inverse changes just the line in the unnormalized presentation. -/
@[simp] theorem normalizedGraphEquivalence_inv_obj :
    ((E).inv.app i).toFunctor.obj M =
      let p := ((P).essImageEquivalence.inv.app i).toFunctor.obj M
      ⟨p.base, Core.mk ((tensorRight ((R p.base.left).obj V)).obj p.fiber.of)⟩ :=
  normalizePointsWithLine_inv_obj f V i (((P).essImageEquivalence.inv.app i).toFunctor.obj M)

/-- Normalization preserves recovery of the graph by the annihilator. -/
theorem normalizedGraphEquivalence_inv_ker :
    let p := ((E).inv.app i).toFunctor.obj M
    (graphSection p.base).ker = (Limits.pullback.fst i.as.unop.hom f).graphLineIdeal
      ⟨M.obj, (pointsWithLinePushforward_essImage_iff f i M.obj).mp M.property⟩ := by
  rw [normalizedGraphEquivalence_inv_obj]
  exact pointsWithLinePushforward_inverse_ker f i M

/-- The direct image tensored with the reference at the recovered point
is the prescribed line. -/
def normalizedGraphInverseLineIso :
    let p := ((E).inv.app i).toFunctor.obj M
    (pushforward (Limits.pullback.fst i.as.unop.hom f)).obj M.obj.of ⊗
      ((R p.base.left).obj V).obj ≅ p.fiber.of.obj := by
  let q := ((P).essImageEquivalence.inv.app i).toFunctor.obj M
  let e : (pushforward (Limits.pullback.fst i.as.unop.hom f)).obj M.obj.of ≅ q.fiber.of.obj :=
    ((pointsWithLineInverseCompIso f i).hom.app M).iso
  exact eqToIso (by rw [normalizedGraphEquivalence_inv_obj]; rfl) ≪≫
    (tensorRight ((R q.base.left).obj V).obj).mapIso e ≪≫
      eqToIso (by rw [normalizedGraphEquivalence_inv_obj]; rfl)

@[simp] theorem normalizedGraphInverseLineIso_hom :
    let p := ((E).inv.app i).toFunctor.obj M
    let q := ((P).essImageEquivalence.inv.app i).toFunctor.obj M
    let e : (pushforward (Limits.pullback.fst i.as.unop.hom f)).obj M.obj.of ≅ q.fiber.of.obj :=
      ((pointsWithLineInverseCompIso f i).hom.app M).iso
    (normalizedGraphInverseLineIso f V i M).hom =
      eqToHom (by dsimp only [p, q]; rw [normalizedGraphEquivalence_inv_obj]) ≫
        e.hom ▷ ((R q.base.left).obj V).obj ≫
          eqToHom (by dsimp only [p, q]; rw [normalizedGraphEquivalence_inv_obj]; rfl) := by
  rfl

@[simp] theorem normalizedGraphInverseLineIso_inv :
    let p := ((E).inv.app i).toFunctor.obj M
    let q := ((P).essImageEquivalence.inv.app i).toFunctor.obj M
    let e : (pushforward (Limits.pullback.fst i.as.unop.hom f)).obj M.obj.of ≅ q.fiber.of.obj :=
      ((pointsWithLineInverseCompIso f i).hom.app M).iso
    (normalizedGraphInverseLineIso f V i M).inv =
      eqToHom (by dsimp only [p, q]; rw [normalizedGraphEquivalence_inv_obj]; rfl) ≫
        e.inv ▷ ((R q.base.left).obj V).obj ≫
          eqToHom (by dsimp only [p, q]; rw [normalizedGraphEquivalence_inv_obj]) := by
  dsimp only
  erw [← Category.assoc]
  rfl

section Evaluation

open Bicategory

local notation "π" => pointsWithLineForgetPoint f
local notation "H" => Pseudofunctor.core (overDiagram (Over.forget S))
local notation "L" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn D))
local notation "U" => Functor.toPseudofunctor (Functor.op (Over.forget (Over.mk f)))

variable (W : (pointsWithLinePushforward f).essImageObjectProperty.fullsubcategory ⟶
    (overDiagram (Over.forget S)).core)

/-- A pullback-compatible comparison of evaluation with the prescribed line on the slice. -/
abbrev GraphEvaluationComparison :=
  sigmaOver.ιStrongTrans.{u, u + 1, u, u + 1} L ≫
    (U).whiskerLeft ((P).essImageEquivalence.hom ≫ W) ≅
  sigmaOver.ιStrongTrans.{u, u + 1, u, u + 1} L ≫ (U).whiskerLeft ((N).inv ≫ π)

/-- A comparison on the universal graph suffices to identify evaluation with
the prescribed line. The comparison is a modification, so it respects pullback
as well as line isomorphisms. -/
def normalizedGraphEvaluationIso
    (e : GraphEvaluationComparison f V W) :
    (E).hom ≫ W ≅ π := by
  let A := (P).essImageEquivalence.hom ≫ W
  let B := (N).inv ≫ π
  let η := sigmaOver.ιStrongTrans.{u, u + 1, u, u + 1} L ≫ (U).whiskerLeft B
  let d : A ≅ B :=
    sigmaOver.descUniq.{u, u + 1, u, u + 1} (G := H) η A e ≪≫
      (sigmaOver.descUniq.{u, u + 1, u, u + 1} (G := H) η B (Iso.refl _)).symm
  exact associator (N).hom (P).essImageEquivalence.hom W ≪≫
    whiskerLeftIso (N).hom d ≪≫ (associator (N).hom (N).inv π).symm ≪≫
      whiskerRightIso (N).unit.symm π ≪≫ leftUnitor π

@[simp] theorem normalizedGraphEvaluationIso_hom_app
    (e : GraphEvaluationComparison f V W)
    (p : sigmaOver.Obj L i.as.unop) :
    ((normalizedGraphEvaluationIso f V W e).hom.as.app i).toNatTrans.app p =
      let q := ((N).hom.app i).toFunctor.obj p
      eqToHom (by dsimp only [q]; rw [normalizedGraphEquivalence_hom]; rfl) ≫
        (e.hom.as.app (.mk (Opposite.op (Over.mk q.base)))).toNatTrans.app q.fiber ≫
        ((π).app i).toFunctor.map (((N).unit.inv.as.app i).toNatTrans.app p) := by
  let q := ((N).hom.app i).toFunctor.obj p
  let A := (P).essImageEquivalence.hom ≫ W
  let B := (N).inv ≫ π
  let η := sigmaOver.ιStrongTrans.{u, u + 1, u, u + 1} L ≫ (U).whiskerLeft B
  let d := sigmaOver.descUniq.{u, u + 1, u, u + 1} (G := H) η A e
  let r := sigmaOver.descUniq.{u, u + 1, u, u + 1} (G := H) η B (Iso.refl _)
  dsimp only
  erw [eqToHom_refl, Category.id_comp]
  let t := ((π).app i).toFunctor.map (((N).unit.inv.as.app i).toNatTrans.app p)
  change 𝟙 _ ≫ ((d.hom.as.app i).toNatTrans.app q ≫ (r.inv.as.app i).toNatTrans.app q) ≫
    𝟙 _ ≫ t ≫ 𝟙 _ = _
  unfold d r
  erw [sigmaOver.descUniq_hom_app, sigmaOver.descUniq_inv_app]
  simp only [Iso.refl_inv, StrongTrans.homCategory_id_as_app, Cat.Hom.toNatTrans_id,
    NatTrans.id_app, Category.id_comp]
  erw [Category.comp_id, Category.comp_id]
  rfl

@[simp] theorem normalizedGraphEvaluationIso_inv_app
    (e : GraphEvaluationComparison f V W)
    (p : sigmaOver.Obj L i.as.unop) :
    ((normalizedGraphEvaluationIso f V W e).inv.as.app i).toNatTrans.app p =
      let q := ((N).hom.app i).toFunctor.obj p
      ((π).app i).toFunctor.map (((N).unit.hom.as.app i).toNatTrans.app p) ≫
        (e.inv.as.app (.mk (Opposite.op (Over.mk q.base)))).toNatTrans.app q.fiber ≫
        eqToHom (by dsimp only [q]; rw [normalizedGraphEquivalence_hom]; rfl) := by
  let q := ((N).hom.app i).toFunctor.obj p
  let c := (Cat.Hom.toNatIso (StrongTrans.isoApp (normalizedGraphEvaluationIso f V W e) i)).app p
  let d := (Cat.Hom.toNatIso
    (StrongTrans.isoApp e (.mk (Opposite.op (Over.mk q.base))))).app q.fiber
  let u := (Cat.Hom.toNatIso (StrongTrans.isoApp (N).unit i)).app p
  have h := Iso.inv_eq_inv c (d ≪≫ ((π).app i).toFunctor.mapIso u.symm)
  dsimp only [c, d, u] at h
  erw [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.symm_hom, Iso.symm_inv] at h
  iterate 3 erw [Iso.app_hom, Cat.Hom.toNatIso_hom, StrongTrans.isoApp_hom,
    Iso.app_inv, Cat.Hom.toNatIso_inv, StrongTrans.isoApp_inv] at h
  have hh := normalizedGraphEvaluationIso_hom_app f V i W e p
  dsimp only at hh ⊢
  erw [eqToHom_refl, Category.id_comp] at hh
  erw [eqToHom_refl, Category.comp_id]
  exact h.mpr hh

end Evaluation

end AlgebraicGeometry.Scheme.Modules
