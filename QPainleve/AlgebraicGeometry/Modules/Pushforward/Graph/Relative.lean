/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver

/-! # The varying graph on the slice of points over the base -/

public noncomputable section

open CategoryTheory CategoryTheory.Over TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

local notation "π" => Over.forget (Over.mk f)
local notation "B" => Over.pullback f ⋙ Over.forget X

variable [IsAffineHom (Limits.pullback.diagonal f)]

theorem isIso_pushforwardBaseChange_relativeGraph {T U : Over (Over.mk f)} (a : T ⟶ U)
    (M : U.left.left.Modules) [M.IsQuasicoherent] :
    IsIso ((pushforwardBaseChange ⟨(relativeGraph f).naturality a⟩).app M) := by
  exact isIso_pushforwardBaseChange_app_of_isAffineHom (relativeGraph_equifibered f a) M

/-- Points over the base equipped with a line on their source. -/
abbrev pointsWithLine :=
  ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core).sigmaOver

/-- Direct image along the varying relative graph, on the slice. -/
-- Both naturality formulas have the component objects as their endpoints.
@[expose] def relativeGraphPushforward :
    (linesOn (π ⋙ Over.forget S)).fullsubcategory.core ⟶ (overDiagram (π ⋙ B)).core :=
  diagramPushforwardLines (relativeGraph f) (relativeGraph_equifibered f)

variable (i : LocallyDiscrete (Over (Over.mk f))ᵒᵖ)

@[simp] theorem relativeGraphPushforward_app_toFunctor :
    ((relativeGraphPushforward f).app i).toFunctor =
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible i.as.unop.left.left).ι ⋙
        pushforward ((relativeGraph f).app i.as.unop)).core := by rfl

variable {i} {j : LocallyDiscrete (Over (Over.mk f))ᵒᵖ}

@[simp] theorem relativeGraphPushforward_naturality_inv_app_iso_hom (a : i ⟶ j)
    (M : Core (InvertibleSheaf i.as.unop.left.left)) :
    (((relativeGraphPushforward f).naturality a).inv.toNatTrans.app M).iso.hom =
      (pushforwardBaseChange ⟨(relativeGraph f).naturality a.as.unop⟩).app M.of.obj := by
  exact diagramPushforwardLines_naturality_inv_app_iso_hom (relativeGraph f)
    (relativeGraph_equifibered f) a M

@[simp] theorem relativeGraphPushforward_naturality_hom_app_iso_hom (a : i ⟶ j)
    (M : Core (InvertibleSheaf i.as.unop.left.left)) :
    (((relativeGraphPushforward f).naturality a).hom.toNatTrans.app M).iso.hom =
      letI : M.of.obj.IsQuasicoherent :=
        InvertibleSheaf.isInvertible_le_isQuasicoherent _ _ M.of.property
      letI := isIso_pushforwardBaseChange_relativeGraph f a.as.unop M.of.obj
      inv ((pushforwardBaseChange ⟨(relativeGraph f).naturality a.as.unop⟩).app M.of.obj) := by
  exact diagramPushforwardLines_naturality_hom_app_iso_hom (relativeGraph f)
    (relativeGraph_equifibered f) a M

end AlgebraicGeometry.Scheme.Modules
