/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.PointsWithLine
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Equivalence

/-!
# Normalizing the line coordinate of a relative point

We first tensor by the pullback of a line from the target of the point. Pullback
is monoidal, so this gives a strong transformation on the slice. Passing to
its inverse supplies the coherent comparisons for tensoring by the dual,
including when different points coincide after base change.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Over TauCeti.AlgebraicGeometry Pseudofunctor Opposite
open MonoidalCategory Functor.LaxMonoidal
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : InvertibleSheaf X)

local notation "D" => Over.forget (Over.mk f) ⋙ Over.forget S
local notation "𝓛" => Pseudofunctor.ObjectProperty.fullsubcategory (linesOn D)
local notation "P" => InvertibleSheaf.pullback
local notation "J" => LocallyDiscrete (Over (Over.mk f))ᵒᵖ

private abbrev ref (i : J) := (P i.as.unop.hom.left).obj V

private def transition {i j : J} (a : i ⟶ j) :
    (P a.as.unop.left.left).obj (ref f V i) ≅ ref f V j :=
  (InvertibleSheaf.pullbackCompIsoOfEq
    (congrArg (fun z ↦ z.left) (Over.w a.as.unop))).app V

private def compare {i j : J} (a : i ⟶ j) :
    P a.as.unop.left.left ⋙ tensorRight (ref f V j) ≅
      tensorRight (ref f V i) ⋙ P a.as.unop.left.left :=
  Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso (transition f V a).symm) ≪≫
    Functor.Monoidal.commTensorRight _ _

private theorem id_app (i : J) (M : InvertibleSheaf i.as.unop.left.left) :
    ((𝓛).mapId i).hom.toNatTrans.app M = (InvertibleSheaf.pullbackId _).hom.app M := by
  apply CategoryTheory.ObjectProperty.hom_ext
  change ((overDiagram D).mapId i).hom.toNatTrans.app M.obj = _
  erw [overDiagram_mapId_hom_app, InvertibleSheaf.pullbackId_hom_app_hom]
  rfl

private theorem comp_app {i j k : J} (a : i ⟶ j) (b : j ⟶ k)
    (M : InvertibleSheaf i.as.unop.left.left) :
    ((𝓛).mapComp a b).hom.toNatTrans.app M =
      (InvertibleSheaf.pullbackComp b.as.unop.left.left a.as.unop.left.left).inv.app M := by
  apply CategoryTheory.ObjectProperty.hom_ext
  change ((overDiagram D).mapComp a b).hom.toNatTrans.app M.obj = _
  erw [overDiagram_mapComp_hom_app, InvertibleSheaf.pullbackComp_inv_app_hom]
  exact Category.id_comp _

private theorem compare_hom_app {i j : J} (a : i ⟶ j)
    (M : InvertibleSheaf i.as.unop.left.left) :
    (compare f V a).hom.app M = (P a.as.unop.left.left).obj M ◁ (transition f V a).inv ≫
      μ (P a.as.unop.left.left) M (ref f V i) := by rfl

section

/-- The monoidal structure on each fibre is the usual tensor product of lines. -/
local instance linesOnOverMonoidal (i : J) : MonoidalCategory ((𝓛).obj i) :=
  inferInstanceAs (MonoidalCategory (InvertibleSheaf i.as.unop.left.left))

private theorem compare_id (i : J) (M : InvertibleSheaf i.as.unop.left.left) :
    (compare f V (𝟙 i)).hom.app M ≫ ((𝓛).mapId i).hom.toNatTrans.app (M ⊗ ref f V i) =
      ((𝓛).mapId i).hom.toNatTrans.app M ▷ ref f V i := by
  have he : transition f V (𝟙 i) = (InvertibleSheaf.pullbackId _).app (ref f V i) :=
    InvertibleSheaf.pullbackCompIsoOfEq_id _ _
  erw [id_app, id_app, compare_hom_app, he, Category.assoc,
    NatTrans.IsMonoidal.tensor (τ := (InvertibleSheaf.pullbackId _).hom),
    tensorHom_def'_assoc, ← Category.assoc, ← whiskerLeft_comp, Iso.app_inv, Iso.inv_hom_id_app]
  erw [whiskerLeft_id, Category.id_comp, id_μ, Category.comp_id]
  rfl

private theorem transition_comp {i j k : J} (a : i ⟶ j) (b : j ⟶ k) :
    (transition f V (a ≫ b)).inv ≫
      (InvertibleSheaf.pullbackComp b.as.unop.left.left a.as.unop.left.left).inv.app (ref f V i) =
    (transition f V b).inv ≫ (P b.as.unop.left.left).map (transition f V a).inv := by
  exact congrArg Iso.inv (InvertibleSheaf.pullbackCompIsoOfEq_comp
    (congrArg (fun z ↦ z.left) (Over.w a.as.unop))
    (congrArg (fun z ↦ z.left) (Over.w b.as.unop)) V).symm

private theorem tensor_comp {U T Z : Scheme.{u}} (g : T ⟶ U) (h : Z ⟶ T)
    (M A : InvertibleSheaf U) {B : InvertibleSheaf T} {C : InvertibleSheaf Z}
    (a : B ⟶ (P g).obj A) (b : C ⟶ (P h).obj B) (c : C ⟶ (P (h ≫ g)).obj A)
    (hc : c ≫ (InvertibleSheaf.pullbackComp h g).inv.app A = b ≫ (P h).map a) :
    ((P (h ≫ g)).obj M ◁ c ≫ μ (P (h ≫ g)) M A) ≫
        (InvertibleSheaf.pullbackComp h g).inv.app (M ⊗ A) =
      (InvertibleSheaf.pullbackComp h g).inv.app M ▷ C ≫
        ((P h).obj ((P g).obj M) ◁ b ≫ μ (P h) ((P g).obj M) B) ≫
          (P h).map ((P g).obj M ◁ a ≫ μ (P g) M A) := by
  rw [Category.assoc, NatTrans.IsMonoidal.tensor (τ := (InvertibleSheaf.pullbackComp h g).inv),
    tensorHom_def'_assoc, ← Category.assoc, ← whiskerLeft_comp, hc, whisker_exchange_assoc,
    comp_μ, Functor.map_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    ← μ_natural_right_assoc]
  rfl

private theorem compare_comp {i j k : J} (a : i ⟶ j) (b : j ⟶ k)
    (M : InvertibleSheaf i.as.unop.left.left) :
    (compare f V (a ≫ b)).hom.app M ≫
      ((𝓛).mapComp a b).hom.toNatTrans.app (M ⊗ ref f V i) =
    ((𝓛).mapComp a b).hom.toNatTrans.app M ▷ ref f V k ≫
      (compare f V b).hom.app ((P a.as.unop.left.left).obj M) ≫
        (P b.as.unop.left.left).map ((compare f V a).hom.app M) := by
  erw [comp_app f a b (M ⊗ ref f V i), comp_app f a b M]
  exact tensor_comp a.as.unop.left.left b.as.unop.left.left M (ref f V i)
    (transition f V a).inv (transition f V b).inv (transition f V (a ≫ b)).inv
    (transition_comp f V a b)

private def twist : (𝓛) ⟶ (𝓛) :=
  StrongTrans.ofComponents (F := 𝓛) (H := 𝓛)
    (fun i ↦ tensorRight (ref f V i)) (fun a ↦ compare f V a)
    (compare_id f V) (fun a b ↦ compare_comp f V a b)

end

private abbrev twistEquiv (i : J) :=
  (tensorRightEquivalenceOfIso (ref f V i).tensorDualUnitIso
    (ref f V i).dualTensorUnitIso).core

/-- Cancel the contribution of the reference line pulled back to the moving point.
Both directions commute with all changes of test scheme. -/
def normalizePointsWithLine : Bicategory.Equivalence (pointsWithLine f) (pointsWithLine f) :=
  (sigmaOver.equivalenceMk.{u, u + 1, u, u + 1} (twist f V).core
    (fun i ↦ (twistEquiv f V i).inverse)
    (fun i ↦ (twistEquiv f V i).unitIso)
    (fun i ↦ (twistEquiv f V i).counitIso)
    (fun i ↦ (twistEquiv f V i).functor_unit_comp)).symm

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

theorem normalizePointsWithLine_hom_app_toFunctor :
    ((normalizePointsWithLine f V).hom.app i).toFunctor =
      sigmaOver.descFunctor (F := (𝓛).core) (T := i.as.unop) fun a ↦
        (tensorRight ((P a.left).obj V).dual).core ⋙ sigmaOver.ι (𝓛).core a := by
  unfold normalizePointsWithLine
  erw [Bicategory.Equivalence.symm_hom, sigmaOver.equivalenceMk_inv_app_toFunctor]
  rfl

theorem normalizePointsWithLine_inv_app_toFunctor :
    ((normalizePointsWithLine f V).inv.app i).toFunctor =
      sigmaOver.descFunctor (F := (𝓛).core) (T := i.as.unop) fun a ↦
        (tensorRight ((P a.left).obj V)).core ⋙ sigmaOver.ι (𝓛).core a := by
  unfold normalizePointsWithLine
  erw [Bicategory.Equivalence.symm_inv, sigmaOver.equivalenceMk_hom]
  rfl

@[simp] theorem normalizePointsWithLine_hom_obj
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((normalizePointsWithLine f V).hom.app i).toFunctor.obj p =
      ⟨p.base, Core.mk ((tensorRight ((P p.base.left).obj V).dual).obj p.fiber.of)⟩ := by
  rw [normalizePointsWithLine_hom_app_toFunctor]
  rfl

@[simp] theorem normalizePointsWithLine_inv_obj
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((normalizePointsWithLine f V).inv.app i).toFunctor.obj p =
      ⟨p.base, Core.mk ((tensorRight ((P p.base.left).obj V)).obj p.fiber.of)⟩ := by
  rw [normalizePointsWithLine_inv_app_toFunctor]
  rfl

end AlgebraicGeometry.Scheme.Modules
