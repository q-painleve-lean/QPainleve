/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.PointsWithLine
public import QPainleve.AlgebraicGeometry.LineBundle.Functoriality
public import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Equivalence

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

/-- The reference line at a point of the slice. -/
abbrev pointReferenceLine (i : J) := (P i.as.unop.hom.left).obj V
local notation "ref" => pointReferenceLine f V

/-- Pullback identifies the reference lines at the two ends of a slice morphism. -/
def pointReferenceLinePullbackIso {i j : J} (a : i ⟶ j) :
    (P a.as.unop.left.left).obj (ref i) ≅ ref j :=
  (InvertibleSheaf.pullbackCompIsoOfEq
    (congrArg (fun z ↦ z.left) (Over.w a.as.unop))).app V

theorem pointReferenceLinePullbackIso_def {i j : J} (a : i ⟶ j) :
    pointReferenceLinePullbackIso f V a = (InvertibleSheaf.pullbackCompIsoOfEq
      (congrArg (fun z ↦ z.left) (Over.w a.as.unop))).app V := by rfl

local notation "transition" => pointReferenceLinePullbackIso

/-- The pullback comparison for tensoring with the line at a moving point. -/
def pointsWithLineTensorIso {i j : J} (a : i ⟶ j) :
    P a.as.unop.left.left ⋙ tensorRight (ref j) ≅
      tensorRight (ref i) ⋙ P a.as.unop.left.left :=
  Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso (transition f V a).symm) ≪≫
    Functor.Monoidal.commTensorRight _ _

local notation "compare" => pointsWithLineTensorIso

@[simp] theorem pointsWithLineTensorIso_hom_app {i j : J} (a : i ⟶ j)
    (M : InvertibleSheaf i.as.unop.left.left) :
    (compare f V a).hom.app M = (P a.as.unop.left.left).obj M ◁ (transition f V a).inv ≫
      μ (P a.as.unop.left.left) M (ref i) := by rfl

@[simp] theorem pointsWithLineTensorIso_inv_app {i j : J} (a : i ⟶ j)
    (M : InvertibleSheaf i.as.unop.left.left) :
    (compare f V a).inv.app M = Functor.OplaxMonoidal.δ (P a.as.unop.left.left) M (ref i) ≫
      (P a.as.unop.left.left).obj M ◁ (transition f V a).hom := by rfl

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

section

/-- The monoidal structure on each fibre is the usual tensor product of lines. -/
local instance linesOnOverMonoidal (i : J) : MonoidalCategory ((𝓛).obj i) :=
  inferInstanceAs (MonoidalCategory (InvertibleSheaf i.as.unop.left.left))

private theorem compare_id (i : J) (M : InvertibleSheaf i.as.unop.left.left) :
    (compare f V (𝟙 i)).hom.app M ≫ ((𝓛).mapId i).hom.toNatTrans.app (M ⊗ ref i) =
      ((𝓛).mapId i).hom.toNatTrans.app M ▷ ref i := by
  have he : transition f V (𝟙 i) = (InvertibleSheaf.pullbackId _).app (ref i) :=
    InvertibleSheaf.pullbackCompIsoOfEq_id _ _
  erw [id_app, id_app, pointsWithLineTensorIso_hom_app, he, Category.assoc,
    NatTrans.IsMonoidal.tensor (τ := (InvertibleSheaf.pullbackId _).hom),
    tensorHom_def'_assoc, ← Category.assoc, ← whiskerLeft_comp, Iso.app_inv, Iso.inv_hom_id_app]
  erw [whiskerLeft_id, Category.id_comp, id_μ, Category.comp_id]
  rfl

private theorem transition_comp {i j k : J} (a : i ⟶ j) (b : j ⟶ k) :
    (transition f V (a ≫ b)).inv ≫
      (InvertibleSheaf.pullbackComp b.as.unop.left.left a.as.unop.left.left).inv.app (ref i) =
    (transition f V b).inv ≫ (P b.as.unop.left.left).map (transition f V a).inv := by
  exact congrArg Iso.inv (InvertibleSheaf.pullbackCompIsoOfEq_comp
    (congrArg (fun z ↦ z.left) (Over.w a.as.unop))
    (congrArg (fun z ↦ z.left) (Over.w b.as.unop)) V).symm

private theorem compare_comp {i j k : J} (a : i ⟶ j) (b : j ⟶ k)
    (M : InvertibleSheaf i.as.unop.left.left) :
    (compare f V (a ≫ b)).hom.app M ≫
      ((𝓛).mapComp a b).hom.toNatTrans.app (M ⊗ ref i) =
    ((𝓛).mapComp a b).hom.toNatTrans.app M ▷ ref k ≫
      (compare f V b).hom.app ((P a.as.unop.left.left).obj M) ≫
        (P b.as.unop.left.left).map ((compare f V a).hom.app M) := by
  erw [comp_app f a b (M ⊗ ref i), comp_app f a b M]
  exact InvertibleSheaf.μ_pullbackComp_inv_app a.as.unop.left.left b.as.unop.left.left M (ref i)
    (transition f V a).inv (transition f V b).inv (transition f V (a ≫ b)).inv
    (transition_comp f V a b)

/-- Tensor the line on the slice with the pullback of the reference line. -/
def pointsWithLineTensor : (𝓛) ⟶ (𝓛) :=
  StrongTrans.ofComponents (F := 𝓛) (H := 𝓛)
    (fun i ↦ tensorRight (ref i)) (fun a ↦ compare f V a)
    (by exact compare_id f V) (by exact fun a b ↦ compare_comp f V a b)

@[simp] theorem pointsWithLineTensor_app_toFunctor (i : J) :
    ((pointsWithLineTensor f V).app i).toFunctor = tensorRight (ref i) := by rfl

@[simp] theorem pointsWithLineTensor_naturality {i j : J} (a : i ⟶ j) :
    (pointsWithLineTensor f V).naturality a =
      Cat.Hom.isoMk
        (F := ((𝓛).map a ≫ (pointsWithLineTensor f V).app j).toFunctor)
        (G := ((pointsWithLineTensor f V).app i ≫ (𝓛).map a).toFunctor)
        (eqToIso (by erw [Cat.Hom.comp_toFunctor, pointsWithLineTensor_app_toFunctor]; rfl) ≪≫
          compare f V a ≪≫
          eqToIso (by erw [Cat.Hom.comp_toFunctor, pointsWithLineTensor_app_toFunctor]; rfl)) := by
  apply Iso.ext
  erw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  rfl

end

/-- Tensoring by the reference line on the core of each fibre. -/
abbrev pointTensorEquivalence (i : J) :=
  (tensorRightEquivalenceOfIso (ref i).tensorDualUnitIso
    (ref i).dualTensorUnitIso).core

/-- Cancel the contribution of the reference line pulled back to the moving point.
Both directions commute with all changes of test scheme. -/
def normalizePointsWithLine :
    Bicategory.Equivalence (pointsWithLine f) (pointsWithLine f) :=
  (sigmaOver.equivalenceMk.{u, u + 1, u, u + 1} (pointsWithLineTensor f V).core
    (fun i ↦ (pointTensorEquivalence f V i).inverse)
    (fun i ↦ (pointTensorEquivalence f V i).unitIso)
    (fun i ↦ (pointTensorEquivalence f V i).counitIso)
    (fun i ↦ (pointTensorEquivalence f V i).functor_unit_comp)).symm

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

local notation "N" => normalizePointsWithLine f V

@[simp] theorem normalizePointsWithLine_unit_hom_app
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((N).unit.hom.as.app i).toNatTrans.app p =
      (sigmaOver.ι (𝓛).core p.base).map
        ((pointTensorEquivalence f V (.mk (op (Over.mk p.base)))).counitIso.inv.app p.fiber) ≫
        eqToHom (by erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          normalizePointsWithLine_hom_app_toFunctor,
          normalizePointsWithLine_inv_app_toFunctor]; rfl) := by
  unfold normalizePointsWithLine
  erw [Bicategory.Equivalence.symm_unit, Iso.symm_hom, sigmaOver.equivalenceMk_counit_inv_app]
  rfl

@[simp] theorem normalizePointsWithLine_unit_inv_app
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((N).unit.inv.as.app i).toNatTrans.app p =
      eqToHom (by erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          normalizePointsWithLine_hom_app_toFunctor,
          normalizePointsWithLine_inv_app_toFunctor]; rfl) ≫
        (sigmaOver.ι (𝓛).core p.base).map
          ((pointTensorEquivalence f V (.mk (op (Over.mk p.base)))).counitIso.hom.app p.fiber) := by
  unfold normalizePointsWithLine
  erw [Bicategory.Equivalence.symm_unit, Iso.symm_inv, sigmaOver.equivalenceMk_counit_hom_app]
  rfl

@[simp] theorem normalizePointsWithLine_counit_hom_app
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((N).counit.hom.as.app i).toNatTrans.app p =
      eqToHom (by erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          normalizePointsWithLine_hom_app_toFunctor,
          normalizePointsWithLine_inv_app_toFunctor]; rfl) ≫
        (sigmaOver.ι (𝓛).core p.base).map
          ((pointTensorEquivalence f V (.mk (op (Over.mk p.base)))).unitIso.inv.app p.fiber) := by
  unfold normalizePointsWithLine
  erw [Bicategory.Equivalence.symm_counit, Iso.symm_hom, sigmaOver.equivalenceMk_unit_inv_app]
  rfl

@[simp] theorem normalizePointsWithLine_counit_inv_app
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((N).counit.inv.as.app i).toNatTrans.app p =
      (sigmaOver.ι (𝓛).core p.base).map
        ((pointTensorEquivalence f V (.mk (op (Over.mk p.base)))).unitIso.hom.app p.fiber) ≫
        eqToHom (by erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          normalizePointsWithLine_hom_app_toFunctor,
          normalizePointsWithLine_inv_app_toFunctor]; rfl) := by
  unfold normalizePointsWithLine
  erw [Bicategory.Equivalence.symm_counit, Iso.symm_inv, sigmaOver.equivalenceMk_unit_hom_app]
  rfl

section

variable {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)

@[simp] theorem normalizePointsWithLine_inv_naturality_hom_app
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((N).inv.naturality a).hom.toNatTrans.app p =
      eqToHom (by erw [Cat.Hom.comp_toFunctor, Functor.comp_obj,
          normalizePointsWithLine_inv_app_toFunctor]; rfl) ≫
        (sigmaOver.ι (𝓛).core (a.as.unop ≫ p.base)).map
          ((compare f V (sigmaOver.lift a.as.unop p.base).op.toLoc).core.hom.app p.fiber) ≫
        eqToHom (by erw [Cat.Hom.comp_toFunctor, Functor.comp_obj,
          normalizePointsWithLine_inv_app_toFunctor]; rfl) := by
  unfold normalizePointsWithLine
  erw [conj_eqToHom_iff_heq', Bicategory.Equivalence.symm_inv, sigmaOver.equivalenceMk_hom]
  apply heq_of_eq
  exact sigmaOver.desc_comp_ιStrongTrans_naturality_hom_app.{u, u + 1, u, u + 1}
    (pointsWithLineTensor f V).core a p

@[simp] theorem normalizePointsWithLine_inv_naturality_inv_app
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((N).inv.naturality a).inv.toNatTrans.app p =
      eqToHom (by erw [Cat.Hom.comp_toFunctor, Functor.comp_obj,
          normalizePointsWithLine_inv_app_toFunctor]; rfl) ≫
        (sigmaOver.ι (𝓛).core (a.as.unop ≫ p.base)).map
          ((compare f V (sigmaOver.lift a.as.unop p.base).op.toLoc).core.inv.app p.fiber) ≫
        eqToHom (by erw [Cat.Hom.comp_toFunctor, Functor.comp_obj,
          normalizePointsWithLine_inv_app_toFunctor]; rfl) := by
  unfold normalizePointsWithLine
  erw [conj_eqToHom_iff_heq', Bicategory.Equivalence.symm_inv, sigmaOver.equivalenceMk_hom]
  apply heq_of_eq
  exact sigmaOver.desc_comp_ιStrongTrans_naturality_inv_app.{u, u + 1, u, u + 1}
    (pointsWithLineTensor f V).core a p

/-- Base change for normalization is the mate of base change for tensoring. -/
@[simp] theorem normalizePointsWithLine_hom_naturality_hom_app
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((N).hom.naturality a).hom.toNatTrans.app p =
      let q := ((N).hom.app i).toFunctor.obj p
      let F := ((pointsWithLine f).map a).toFunctor
      let G := ((N).hom.app j).toFunctor
      G.map (F.map (((N).unit.hom.as.app i).toNatTrans.app p)) ≫
        G.map (((N).inv.naturality a).inv.toNatTrans.app q) ≫
          ((N).counit.hom.as.app j).toNatTrans.app (F.obj q) := by
  unfold normalizePointsWithLine
  dsimp only [Bicategory.Equivalence.symm_hom]
  erw [sigmaOver.equivalenceMk_inv_naturality,
    Iso.symm_hom, Cat.mateIsoEquiv_inv_app, StrongTrans.isoApp_inv, StrongTrans.isoApp_inv]
  rfl

@[simp] theorem normalizePointsWithLine_hom_naturality_inv_app
    (p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) i.as.unop) :
    ((N).hom.naturality a).inv.toNatTrans.app p =
      let q := ((N).hom.app i).toFunctor.obj p
      let F := ((pointsWithLine f).map a).toFunctor
      let G := ((N).hom.app j).toFunctor
      ((N).counit.inv.as.app j).toNatTrans.app (F.obj q) ≫
        G.map (((N).inv.naturality a).hom.toNatTrans.app q) ≫
          G.map (F.map (((N).unit.inv.as.app i).toNatTrans.app p)) := by
  unfold normalizePointsWithLine
  dsimp only [Bicategory.Equivalence.symm_hom]
  erw [sigmaOver.equivalenceMk_inv_naturality,
    Iso.symm_inv, Cat.mateIsoEquiv_hom_app, StrongTrans.isoApp_hom, StrongTrans.isoApp_hom]
  rfl

end

end AlgebraicGeometry.Scheme.Modules
