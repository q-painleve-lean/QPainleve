/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Coherence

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
  -- Reverse composition before specializing the diagrams. Otherwise checking
  -- the last coherence unfolds the entire labelled fibre.
  (fun {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{_, _}}
    (φ : ∀ a : C, F.obj (O a) ⥤ H.obj (O a))
    (e : ∀ {a b : C} (f : a ⟶ b),
      (F.map f.op.toLoc).toFunctor ⋙ φ a ≅ φ b ⋙ (H.map f.op.toLoc).toFunctor)
    (hid : ∀ a x, (e (𝟙 a)).hom.app x ≫ (H.mapId (O a)).hom.toNatTrans.app ((φ a).obj x) =
      (φ a).map ((F.mapId (O a)).hom.toNatTrans.app x))
    (hcomp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) x,
      (e (f ≫ g)).hom.app x ≫ (H.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app ((φ c).obj x) =
        (φ a).map ((F.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app x) ≫
          (e f).hom.app ((F.map g.op.toLoc).toFunctor.obj x) ≫
            (H.map f.op.toLoc).toFunctor.map ((e g).hom.app x)) ↦
    Pseudofunctor.StrongTrans.ofComponents (F := F) (H := H)
      (fun X ↦ φ X.as.unop) (fun f ↦ e f.as.unop)
      (fun X ↦ hid X.as.unop) (fun f g ↦ hcomp g.as.unop f.as.unop))
    (F := P.fullsubcategory) (H := overDiagram S)
    (fun X ↦ W X) (fun f ↦ h.naturality f)
    (fun _ M ↦ h.naturality_hom_id M) (fun f g M ↦ h.naturality_hom_comp f g M)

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
