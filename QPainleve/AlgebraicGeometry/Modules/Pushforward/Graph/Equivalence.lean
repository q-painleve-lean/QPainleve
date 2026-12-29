/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Basic
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.EssentialImage

/-! # The relative equivalence for sheaves on the prescribed graph -/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom (Limits.pullback.diagonal f)]
    (i : LocallyDiscrete (Over X)ᵒᵖ)

/-- Test membership in the relative essential image without choosing
a line or a presentation as a direct image. -/
theorem graphPushforward_essImage_iff
    (M : Core (Limits.pullback ((Over.map f).obj i.as.unop).hom f).Modules) :
    (graphPushforward f).essImageObjectProperty.prop i M ↔
      IsIso ((pullbackPushforwardAdjunction ((Over.graph f).app i.as.unop)).unit.app M.of) ∧
        isInvertible i.as.unop.left ((pullback ((Over.graph f).app i.as.unop)).obj M.of) := by
  rw [Pseudofunctor.StrongTrans.essImageObjectProperty_prop]
  exact mem_essImage_pushforward_line_iff _ M

/-- On the relative essential image, the underlying module of the inverse
line is naturally restriction to the graph. The inverse transformation
itself is coherent for all maps of test objects. -/
def graphPushforwardInverseIso :
    ((graphPushforward f).essImageObjectProperty.prop i).ι ⋙ Core.inclusion _ ⋙
      pullback ((Over.graph f).app i.as.unop) ≅
    ((graphPushforward f).essImageEquivalence.inv.app i).toFunctor ⋙
      Core.inclusion (InvertibleSheaf i.as.unop.left) ⋙ (isInvertible i.as.unop.left).ι := by
  rw [Pseudofunctor.StrongTrans.essImageEquivalence_eq]
  let e := ((graphPushforward f).toEssImageObjectProperty.app i).toFunctor.asEquivalence
  let p := (Over.graph f).app i.as.unop
  let D := ((graphPushforward f).essImageObjectProperty.prop i).ι ⋙ Core.inclusion _ ⋙ pullback p
  let L := Core.inclusion (InvertibleSheaf i.as.unop.left) ⋙ (isInvertible _).ι
  exact Iso.isoInverseComp (G := e) (H := D) (F := L)
    (Functor.isoWhiskerLeft L (asIso (pullbackPushforwardAdjunction p).counit) ≪≫ L.rightUnitor)

variable (M : (graphPushforward f).essImageObjectProperty.Obj i)

@[simp] theorem graphPushforwardInverseIso_hom_app :
    (graphPushforwardInverseIso f i).hom.app M =
      (pullback ((Over.graph f).app i.as.unop)).map
        ((((graphPushforward f).essImageCounitIso i).inv.app M).hom.iso.hom) ≫
      (pullbackPushforwardAdjunction ((Over.graph f).app i.as.unop)).counit.app
        (((graphPushforward f).essImageEquivalence.inv.app i).toFunctor.obj M).of.obj := by
  rw [Pseudofunctor.StrongTrans.essImageCounitIso_inv]
  unfold graphPushforwardInverseIso
  generalize_proofs _ _ _ _ _ _ _ h₁ _ _ h₂
  revert h₁ h₂
  rw [Pseudofunctor.StrongTrans.essImageEquivalence_eq]
  intros
  erw [eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem graphPushforwardInverseIso_inv_app :
    (graphPushforwardInverseIso f i).inv.app M =
      (inv (pullbackPushforwardAdjunction ((Over.graph f).app i.as.unop)).counit).app
        (((graphPushforward f).essImageEquivalence.inv.app i).toFunctor.obj M).of.obj ≫
        (pullback ((Over.graph f).app i.as.unop)).map
          ((((graphPushforward f).essImageCounitIso i).hom.app M).hom.iso.hom) := by
  rw [Pseudofunctor.StrongTrans.essImageCounitIso_hom]
  unfold graphPushforwardInverseIso
  generalize_proofs _ _ _ _ _ _ _ h₁ _ _ _ h₂
  revert h₁ h₂
  rw [Pseudofunctor.StrongTrans.essImageEquivalence_eq]
  intros
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- Restricting the pulled-back sheaf recovers the pullback of its line,
via the inverse naturality comparison of the relative equivalence. -/
@[reassoc] theorem graphPushforwardInverseIso_hom_app_baseChange
    {j : LocallyDiscrete (Over X)ᵒᵖ} (a : i ⟶ j) :
    (pullbackCompIsoOfCommSq ⟨(Over.graph f).naturality a.as.unop⟩).inv.app M.obj.of ≫
      (pullback a.as.unop.left).map ((graphPushforwardInverseIso f i).hom.app M) =
    (graphPushforwardInverseIso f j).hom.app
        (((graphPushforward f).essImageObjectProperty.fullsubcategory.map a).toFunctor.obj M) ≫
      (((graphPushforward f).essImageEquivalence.inv.naturality a).hom.toNatTrans.app
        M).iso.hom.hom := by
  have hc := (graphPushforward f).essImageCounitIso_inv_app_naturality a M
  have hm := pullback_map_pushforwardBaseChange_app_comp_counit
    (CommSq.mk ((Over.graph f).naturality a.as.unop))
    ((((graphPushforward f).essImageEquivalence.inv.app i).toFunctor.obj M).of.obj)
  have hh := congrArg (fun u ↦ u.hom.iso.hom) hc
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    coreCategory_comp_iso, coreCategory_comp_iso, Iso.trans_hom, Iso.trans_hom,
    Pseudofunctor.StrongTrans.toEssImageObjectProperty_app_map_hom,
    Pseudofunctor.StrongTrans.toEssImageObjectProperty_naturality_inv_app_hom,
    graphPushforward_app_map_iso_hom, graphPushforward_naturality_inv_app_iso_hom] at hh
  erw [graphPushforwardInverseIso_hom_app f i M, graphPushforwardInverseIso_hom_app f j]
  erw [Functor.map_comp, ← Category.assoc, ← NatTrans.naturality, Category.assoc]
  erw [← hm, Category.assoc, ← NatTrans.naturality, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp]
  erw [hh, Functor.map_comp]
  rfl

end AlgebraicGeometry.Scheme.Modules
