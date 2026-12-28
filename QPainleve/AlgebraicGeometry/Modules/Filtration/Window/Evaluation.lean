/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Coherence
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Contravariant

/-! # Evaluation of a preserved window as a strong transformation -/

public noncomputable section

open CategoryTheory.Mod.Labelled.Restricted
open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{max u v w}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type v} {G : Type w}
    {P : (A.labelled I G).ObjectProperty} [P.IsClosedUnderMapObj]
    {t : I → G} {X Y Z : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

namespace PreservesWindow

variable (h : PreservesWindow P t)

local notation "W" X:arg =>
  (windowFunctor t : ObjectProperty.FullSubcategory (labelledPropertyAt P X) ⥤
    Scheme.Modules (S.obj X))

/-- The selected intersection, with its canonical pullback comparisons. -/
@[expose] def evaluation : P.fullsubcategory ⟶ overDiagram S :=
  Pseudofunctor.StrongTrans.ofContravariantComponents (F := P.fullsubcategory) (H := overDiagram S)
    (fun X ↦ W X) (fun f ↦ h.naturality f)
    (fun _ M ↦ h.naturality_hom_id M)
    (fun f g M ↦ h.naturality_hom_comp f g M)

@[simp] theorem evaluation_app_toFunctor (X : C) :
    ((evaluation.{u,v,w} h).app (O X)).toFunctor = W X := by rfl

@[simp] theorem evaluation_naturality_hom (f : X ⟶ Y) :
    ((evaluation.{u,v,w} h).naturality f.op.toLoc).hom.toNatTrans = (h.naturality f).hom := by rfl

@[simp] theorem evaluation_naturality_inv (f : X ⟶ Y) :
    ((evaluation.{u,v,w} h).naturality f.op.toLoc).inv.toNatTrans = (h.naturality f).inv := by rfl

end PreservesWindow

/-- A nonzero universal window always gives a preserved intersection. -/
theorem preservesWindow_windowProperty (A : Pseudofunctor.MonoidFamily (overDiagram S))
    (t : I → G) {r : ℤ} (hr : r ≠ 0) : PreservesWindow (windowProperty A t r) t :=
  preservesWindow_of_forall (fun _ M ↦ ⟨r, hr, M.property⟩)

end AlgebraicGeometry.Scheme.Modules.Filtration
