/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Diagram.Coherence
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.InverseComponents

/-! # Pseudonaturality of direct image on the base change locus -/

public noncomputable section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {J : Type*} [Category* J] {X Y : J ⥤ Scheme.{u}} (p : X ⟶ Y)
    (P : (overDiagram X).ObjectProperty) [P.IsClosedUnderMapObj]
    (h : ∀ {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j) (M : P.Obj i),
      IsIso ((pushforwardBaseChange ⟨p.naturality a.as.unop⟩).app M.obj))

/-- Direct image commutes with pullback on the specified full subcategory. -/
-- The component formula is used definitionally in the coherence proofs.
@[expose] def diagramPushforwardIso {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j) :
    ((P.prop i).ι ⋙ pushforward (p.app i.as.unop)) ⋙ pullback (Y.map a.as.unop) ≅
      P.map a ⋙ ((P.prop j).ι ⋙ pushforward (p.app j.as.unop)) :=
  NatIso.ofComponents (fun M ↦ @asIso _ _ _ _ _ (h a M))
    (fun f ↦ (pushforwardBaseChange ⟨p.naturality a.as.unop⟩).naturality f.hom)

@[simp] theorem diagramPushforwardIso_hom_app {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j)
    (M : P.Obj i) :
    (diagramPushforwardIso p P h a).hom.app M =
      (pushforwardBaseChange ⟨p.naturality a.as.unop⟩).app M.obj := by rfl

@[simp] theorem diagramPushforwardIso_inv_app {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j)
    (M : P.Obj i) :
    (diagramPushforwardIso p P h a).inv.app M = @inv _ _ _ _ _ (h a M) := by rfl

/-- The subcategory pullback constraints commute with the comparison. -/
theorem diagramPushforwardIso_comp {i j k : LocallyDiscrete Jᵒᵖ}
    (a : i ⟶ j) (b : j ⟶ k) (M : P.fullsubcategory.obj i) :
    (diagramPushforwardIso p P h (a ≫ b)).hom.app M ≫
        ((P.prop k).ι ⋙ pushforward (p.app k.as.unop)).map
          ((P.fullsubcategory.mapComp a b).hom.toNatTrans.app M) =
      ((overDiagram Y).mapComp a b).hom.toNatTrans.app
        (((P.prop i).ι ⋙ pushforward (p.app i.as.unop)).obj M) ≫
        ((overDiagram Y).map b).toFunctor.map ((diagramPushforwardIso p P h a).hom.app M) ≫
          (diagramPushforwardIso p P h b).hom.app ((P.fullsubcategory.map a).toFunctor.obj M) := by
  exact diagramBaseChange_comp p a b M.obj

/-- The identity comparison on the chosen full subcategory. -/
theorem diagramPushforwardIso_id (i : LocallyDiscrete Jᵒᵖ) (M : P.fullsubcategory.obj i) :
    (diagramPushforwardIso p P h (𝟙 i)).hom.app M ≫
        ((P.prop i).ι ⋙ pushforward (p.app i.as.unop)).map
          ((P.fullsubcategory.mapId i).hom.toNatTrans.app M) =
      ((overDiagram Y).mapId i).hom.toNatTrans.app
        (((P.prop i).ι ⋙ pushforward (p.app i.as.unop)).obj M) := by
  exact diagramBaseChange_id p i M.obj

/-- Direct image on any pullback-stable class of modules on which all the
canonical base change maps are isomorphisms. No hypothesis on the other
modules or on the ambient morphisms is required. -/
-- Expose the components so the naturality maps have the expected source and target.
@[expose] def diagramPushforward : P.fullsubcategory ⟶ overDiagram Y :=
  Pseudofunctor.StrongTrans.ofInverseComponents
    (F := P.fullsubcategory) (G := overDiagram Y)
    (fun i ↦ ((P.prop i).ι ⋙ pushforward (p.app i.as.unop)))
    (fun a ↦ diagramPushforwardIso p P h a)
    (diagramPushforwardIso_id p P h)
    (@diagramPushforwardIso_comp _ _ _ _ p P _ h)

@[simp] theorem diagramPushforward_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((diagramPushforward p P h).app i).toFunctor =
      (P.prop i).ι ⋙ pushforward (p.app i.as.unop) := by rfl

@[simp] theorem diagramPushforward_naturality_inv_app {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j)
    (M : P.Obj i) :
    ((diagramPushforward p P h).naturality a).inv.toNatTrans.app M =
      (pushforwardBaseChange ⟨p.naturality a.as.unop⟩).app M.obj := by rfl

@[simp] theorem diagramPushforward_naturality_hom_app {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j)
    (M : P.Obj i) :
    ((diagramPushforward p P h).naturality a).hom.toNatTrans.app M =
      @inv _ _ _ _ _ (h a M) := by rfl

end AlgebraicGeometry.Scheme.Modules
