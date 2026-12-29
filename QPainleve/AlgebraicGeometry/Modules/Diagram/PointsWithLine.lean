/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible
public import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Desc
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core.Basic
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core.Over

/-! # Relative points equipped with a line and the projection to the line -/

public noncomputable section

open CategoryTheory CategoryTheory.Over TauCeti.AlgebraicGeometry Pseudofunctor Opposite
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

local notation "π" => Over.forget (Over.mk f)

/-- Points over the base equipped with a line on their source. -/
abbrev pointsWithLine :=
  ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core).sigmaOver

/-- The line coordinate of a point with a line, viewed as a module. -/
-- The pointwise map and both comparison arrows are typed over the underlying line.
@[expose] def pointsWithLineForgetPoint : pointsWithLine f ⟶ (overDiagram (Over.forget S)).core :=
  sigmaOver.desc.{u, u + 1, u, u + 1} (S := Over.mk f) (G := (overDiagram (Over.forget S)).core)
    (StrongTrans.toCoreOver (Over.mk f) (Over.forget S) Descent.modulesPseudofunctor
      (Pseudofunctor.ObjectProperty.ι (linesOn (π ⋙ Over.forget S))).core)

section

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

@[simp] theorem pointsWithLineForgetPoint_obj_of
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLineForgetPoint f).app i).toFunctor.obj p).of = p.fiber.of.obj := by rfl

@[simp] theorem pointsWithLineForgetPoint_map_ι (a : i.as.unop ⟶ Over.mk f)
    {L N : Core (InvertibleSheaf i.as.unop.left)} (e : L ⟶ N) :
    (((pointsWithLineForgetPoint f).app i).toFunctor.map
      ((sigmaOver.ι ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) a).map e)).iso.hom =
        e.iso.hom.hom := by
  let A (b : i.as.unop ⟶ Over.mk f) :=
    (SheafOfModules.isInvertible i.as.unop.left).ι
  have h := sigmaOver.descFunctor_map_ι
    (F := (linesOn (π ⋙ Over.forget S)).fullsubcategory.core) (T := i.as.unop)
    (fun b ↦ (A b).core) a e
  exact congrArg (fun z ↦ z.iso.hom) h

@[simp] theorem pointsWithLineForgetPoint_naturality_hom_app_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLineForgetPoint f).naturality a).hom.toNatTrans.app p).iso.hom =
      𝟙 ((pullback a.as.unop.left).obj p.fiber.of.obj) := by
  unfold pointsWithLineForgetPoint
  erw [sigmaOver.desc_naturality_hom_app, StrongTrans.toCoreOver_naturality]
  rfl

@[simp] theorem pointsWithLineForgetPoint_naturality_inv_app_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (p : sigmaOver.Obj ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core) i.as.unop) :
    (((pointsWithLineForgetPoint f).naturality a).inv.toNatTrans.app p).iso.hom =
      𝟙 ((pullback a.as.unop.left).obj p.fiber.of.obj) := by
  unfold pointsWithLineForgetPoint
  erw [sigmaOver.desc_naturality_inv_app, StrongTrans.toCoreOver_naturality]
  rfl

end

end AlgebraicGeometry.Scheme.Modules
