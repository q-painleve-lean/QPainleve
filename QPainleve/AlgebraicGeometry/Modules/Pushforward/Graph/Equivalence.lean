/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Basic
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.EssentialImage
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Preimmersion.Line

/-! # The relative equivalence for sheaves on the prescribed graph -/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (i : LocallyDiscrete (Over X)ᵒᵖ)

/-- Test membership in the relative essential image without choosing
a line or a presentation as a direct image. -/
theorem graphPushforward_essImage_iff
    (M : Core (Limits.pullback ((Over.map f).obj i.as.unop).hom f).Modules) :
    (graphPushforward f).essImageObjectProperty.prop i M ↔
      IsIso ((pullbackPushforwardAdjunction ((Over.graph f).app i.as.unop)).unit.app M.of) ∧
        isInvertible i.as.unop.left ((pullback ((Over.graph f).app i.as.unop)).obj M.of) := by
  have := isClosedImmersion_graph f i.as.unop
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
  have := isClosedImmersion_graph f i.as.unop
  let e := ((graphPushforward f).toEssImage.app i).toFunctor.asEquivalence
  let p := (Over.graph f).app i.as.unop
  let D := ((graphPushforward f).essImageObjectProperty.prop i).ι ⋙ Core.inclusion _ ⋙ pullback p
  let A := e.inverse ⋙ Core.inclusion (InvertibleSheaf i.as.unop.left) ⋙ (isInvertible _).ι
  exact D.leftUnitor.symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm D ≪≫
    Functor.isoWhiskerLeft A (asIso (pullbackPushforwardAdjunction p).counit) ≪≫ A.rightUnitor

variable (M : (graphPushforward f).essImageObjectProperty.Obj i)

@[simp] theorem graphPushforwardInverseIso_hom_app :
    (graphPushforwardInverseIso f i).hom.app M =
      (pullback ((Over.graph f).app i.as.unop)).map
        ((((graphPushforward f).essImageEquivalence.counit.inv.as.app i).toNatTrans.app
          M).hom.iso.hom) ≫
      (pullbackPushforwardAdjunction ((Over.graph f).app i.as.unop)).counit.app
        (((graphPushforward f).essImageEquivalence.inv.app i).toFunctor.obj M).of.obj := by
  unfold graphPushforwardInverseIso
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.leftUnitor_inv_app,
    Category.id_comp]
  rfl

@[simp] theorem graphPushforwardInverseIso_inv_app :
    (graphPushforwardInverseIso f i).inv.app M =
      letI := isClosedImmersion_graph f i.as.unop
      (inv (pullbackPushforwardAdjunction ((Over.graph f).app i.as.unop)).counit).app
        (((graphPushforward f).essImageEquivalence.inv.app i).toFunctor.obj M).of.obj ≫
        (pullback ((Over.graph f).app i.as.unop)).map
          ((((graphPushforward f).essImageEquivalence.counit.hom.as.app i).toNatTrans.app
            M).hom.iso.hom) := by
  unfold graphPushforwardInverseIso
  simp only [Iso.trans_inv, NatTrans.comp_app, Iso.symm_inv, Functor.leftUnitor_hom_app]
  rfl

end AlgebraicGeometry.Scheme.Modules
