/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Diagram.Basic
public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible
public import QPainleve.AlgebraicGeometry.Morphisms.Separated.Graph
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Preimmersion.Line
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # The groupoid morphism sending a line to the sheaf on its graph -/

public noncomputable section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom (Limits.pullback.diagonal f)]

/-- Arbitrary change of test scheme commutes with the direct image along a
graph, for any quasi-coherent module on the test scheme. -/
theorem isIso_pushforwardBaseChange_graph {T U : Over X} (a : T ⟶ U)
    (M : U.left.Modules) [M.IsQuasicoherent] :
    IsIso ((pushforwardBaseChange ⟨(Over.graph f).naturality a⟩).app M) := by
  exact isIso_pushforwardBaseChange_app_of_isAffineHom (Over.graph_equifibered f a) M

/-- The family of graph pushforwards, on groupoids of lines over all
test schemes mapping to X. The change of test scheme is unrestricted. -/
@[expose] def graphPushforward :
    (linesOn (Over.forget X)).fullsubcategory.core ⟶
      (overDiagram (Over.map f ⋙ Over.pullback f ⋙ Over.forget X)).core :=
  (diagramPushforward (Over.graph f) (linesOn (Over.forget X)) (fun {i _} a M ↦ by
    have hM : M.obj.IsQuasicoherent :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.isInvertible_le_isQuasicoherent
        i.as.unop.left _ M.property
    exact @isIso_pushforwardBaseChange_graph X S f _ _ _ a.as.unop M.obj hM)).core

variable (i : LocallyDiscrete (Over X)ᵒᵖ)

@[simp] theorem graphPushforward_app_toFunctor :
    ((graphPushforward f).app i).toFunctor =
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible i.as.unop.left).ι ⋙
        pushforward ((Over.graph f).app i.as.unop)).core := by rfl

open TauCeti.AlgebraicGeometry

instance faithful_graphPushforward_app : ((graphPushforward f).app i).toFunctor.Faithful := by
  rw [graphPushforward_app_toFunctor]
  exact Functor.core_faithful _

instance full_graphPushforward_app : ((graphPushforward f).app i).toFunctor.Full := by
  rw [graphPushforward_app_toFunctor]
  exact Functor.core_full _

@[simp] theorem graphPushforward_app_map_iso_hom {M N : Core (InvertibleSheaf i.as.unop.left)}
    (a : M ⟶ N) :
    (((graphPushforward f).app i).toFunctor.map a).iso.hom =
      (pushforward ((Over.graph f).app i.as.unop)).map a.iso.hom.hom := by rfl

variable {i} {j : LocallyDiscrete (Over X)ᵒᵖ}

@[simp] theorem graphPushforward_naturality_inv_app_iso_hom (a : i ⟶ j)
    (M : Core (InvertibleSheaf i.as.unop.left)) :
    (((graphPushforward f).naturality a).inv.toNatTrans.app M).iso.hom =
      (pushforwardBaseChange ⟨(Over.graph f).naturality a.as.unop⟩).app M.of.obj := by
  unfold graphPushforward
  erw [Pseudofunctor.StrongTrans.core_naturality_inv_app_iso, Iso.symm_hom, Iso.app_inv,
    Cat.Hom.toNatIso_inv, diagramPushforward_naturality_inv_app]

@[simp] theorem graphPushforward_naturality_hom_app_iso_hom (a : i ⟶ j)
    (M : Core (InvertibleSheaf i.as.unop.left)) :
    (((graphPushforward f).naturality a).hom.toNatTrans.app M).iso.hom =
      letI : M.of.obj.IsQuasicoherent :=
        InvertibleSheaf.isInvertible_le_isQuasicoherent _ _ M.of.property
      letI := isIso_pushforwardBaseChange_graph f a.as.unop M.of.obj
      inv ((pushforwardBaseChange ⟨(Over.graph f).naturality a.as.unop⟩).app M.of.obj) := by
  unfold graphPushforward
  erw [Pseudofunctor.StrongTrans.core_naturality_hom_app_iso, Iso.app_hom,
    Cat.Hom.toNatIso_hom, diagramPushforward_naturality_hom_app]

end AlgebraicGeometry.Scheme.Modules
