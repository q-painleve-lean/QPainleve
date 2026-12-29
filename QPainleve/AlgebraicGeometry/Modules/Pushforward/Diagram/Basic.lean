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
def diagramPushforwardIso {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j) :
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

/-- Direct image on any pullback-stable class of modules on which all the
canonical base change maps are isomorphisms. No hypothesis on the other
modules or on the ambient morphisms is required. -/
-- Expose the components so the naturality maps have the expected source and target.
@[expose] def diagramPushforward : P.fullsubcategory ⟶ overDiagram Y :=
  Pseudofunctor.StrongTrans.ofInverseComponents
    (F := P.fullsubcategory) (G := overDiagram Y)
    (fun i ↦ ((P.prop i).ι ⋙ pushforward (p.app i.as.unop)))
    (fun a ↦ diagramPushforwardIso p P h a)
    (fun i M ↦ by with_unfolding_all exact diagramBaseChange_id p i M.obj)
    (fun a b M ↦ by
      with_unfolding_all exact diagramBaseChange_comp p a b M.obj)

@[simp] theorem diagramPushforward_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((diagramPushforward p P h).app i).toFunctor =
      (P.prop i).ι ⋙ pushforward (p.app i.as.unop) := by rfl

@[simp] theorem diagramPushforward_naturality_inv_app {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j)
    (M : P.Obj i) :
    ((diagramPushforward p P h).naturality a).inv.toNatTrans.app M =
      (pushforwardBaseChange ⟨p.naturality a.as.unop⟩).app M.obj := by
  exact diagramPushforwardIso_hom_app p P h a M

@[simp] theorem diagramPushforward_naturality_hom_app {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j)
    (M : P.Obj i) :
    ((diagramPushforward p P h).naturality a).hom.toNatTrans.app M =
      @inv _ _ _ _ _ (h a M) := by
  exact diagramPushforwardIso_inv_app p P h a M

end AlgebraicGeometry.Scheme.Modules
