/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Strong transformations on contravariant diagrams in Cat -/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

universe u v

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type*} [Category* C] {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

variable
    (φ : ∀ a : C, F.obj (O a) ⥤ H.obj (O a))
    (e : ∀ {a b : C} (f : a ⟶ b),
      (F.map f.op.toLoc).toFunctor ⋙ φ a ≅ φ b ⋙ (H.map f.op.toLoc).toFunctor)
    (hid : ∀ a x, (e (𝟙 a)).hom.app x ≫ (H.mapId (O a)).hom.toNatTrans.app ((φ a).obj x) =
      (φ a).map ((F.mapId (O a)).hom.toNatTrans.app x))
    (hcomp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) x,
      (e (f ≫ g)).hom.app x ≫ (H.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app ((φ c).obj x) =
        (φ a).map ((F.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app x) ≫
          (e f).hom.app ((F.map g.op.toLoc).toFunctor.obj x) ≫
            (H.map f.op.toLoc).toFunctor.map ((e g).hom.app x))

/-- The component constructor with all comparisons expressed in the original
category of test objects, so the order of the pullbacks is explicit. -/
@[expose] def ofContravariantComponents : F ⟶ H :=
  ofComponents (fun X ↦ φ X.as.unop) (fun f ↦ e f.as.unop)
    (fun X ↦ hid X.as.unop) (fun f g ↦ hcomp g.as.unop f.as.unop)

@[simp] theorem ofContravariantComponents_app (a : C) :
    ((ofContravariantComponents φ e hid hcomp).app (O a)).toFunctor = φ a := by rfl

@[simp] theorem ofContravariantComponents_hom {a b : C} (f : a ⟶ b) :
    ((ofContravariantComponents φ e hid hcomp).naturality f.op.toLoc).hom.toNatTrans =
      (e f).hom := by rfl

@[simp] theorem ofContravariantComponents_inv {a b : C} (f : a ⟶ b) :
    ((ofContravariantComponents φ e hid hcomp).naturality f.op.toLoc).inv.toNatTrans =
      (e f).inv := by rfl

end CategoryTheory.Pseudofunctor.StrongTrans
