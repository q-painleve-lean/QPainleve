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

section Evaluation

open Bicategory

local notation "π" => pointsWithLineForgetPoint f
local notation "H" => Pseudofunctor.core (overDiagram (Over.forget S))
local notation "L" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn D))
local notation "U" => Functor.toPseudofunctor (Functor.op (Over.forget (Over.mk f)))

variable (W : (pointsWithLinePushforward f).essImageObjectProperty.fullsubcategory ⟶
    (overDiagram (Over.forget S)).core)

/-- A comparison on the universal graph suffices to identify evaluation with
the prescribed line. The comparison is a modification, so it respects pullback
as well as line isomorphisms. -/
def normalizedGraphEvaluationIso
    (e : sigmaOver.ιStrongTrans.{u, u + 1, u, u + 1} L ≫
        (U).whiskerLeft ((P).essImageEquivalence.hom ≫ W) ≅
      sigmaOver.ιStrongTrans.{u, u + 1, u, u + 1} L ≫ (U).whiskerLeft ((N).inv ≫ π)) :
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

end Evaluation

end AlgebraicGeometry.Scheme.Modules
