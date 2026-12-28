/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Diagram.Basic
public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible
public import QPainleve.CategoryTheory.Over.Graph
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-! # The groupoid morphism sending a line to the sheaf on its graph -/

public noncomputable section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

/-- Over any point T → X of a separated S-scheme, the graph in
T ×[S] X is closed. -/
theorem isClosedImmersion_graph (T : Over X) :
    IsClosedImmersion ((Over.graph f).app T) := by
  exact ((Over.graph f).app T).isClosedImmersion_of_comp_eq_id (Over.graph_app_fst f T)

/-- Arbitrary change of test scheme commutes with the direct image along a
graph, for any quasi-coherent module on the test scheme. -/
theorem isIso_pushforwardBaseChange_graph {T U : Over X} (a : T ⟶ U)
    (M : U.left.Modules) [M.IsQuasicoherent] :
    IsIso ((pushforwardBaseChange ⟨(Over.graph f).naturality a⟩).app M) := by
  have := isClosedImmersion_graph f U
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

private def fullyFaithfulLineImage {T U : Scheme.{u}} (p : T ⟶ U) [IsPreimmersion p] :
    ((SheafOfModules.isInvertible T).ι ⋙ pushforward p).core.FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful _).core

/-- At each fixed graph, all isomorphisms of its direct images come
uniquely from isomorphisms of the lines. -/
def fullyFaithfulGraphPushforwardApp : ((graphPushforward f).app i).toFunctor.FullyFaithful := by
  have := isClosedImmersion_graph f i.as.unop
  exact fullyFaithfulLineImage ((Over.graph f).app i.as.unop)

instance faithful_graphPushforward_app : ((graphPushforward f).app i).toFunctor.Faithful :=
  (fullyFaithfulGraphPushforwardApp f i).faithful

instance full_graphPushforward_app : ((graphPushforward f).app i).toFunctor.Full :=
  (fullyFaithfulGraphPushforwardApp f i).full

@[simp] theorem graphPushforward_app_map_iso_hom {M N : Core (InvertibleSheaf i.as.unop.left)}
    (a : M ⟶ N) :
    (((graphPushforward f).app i).toFunctor.map a).iso.hom =
      (pushforward ((Over.graph f).app i.as.unop)).map a.iso.hom.hom := by rfl

variable {i} {j : LocallyDiscrete (Over X)ᵒᵖ}

@[simp] theorem graphPushforward_naturality_inv_app_iso_hom (a : i ⟶ j)
    (M : Core (InvertibleSheaf i.as.unop.left)) :
    (((graphPushforward f).naturality a).inv.toNatTrans.app M).iso.hom =
      (pushforwardBaseChange ⟨(Over.graph f).naturality a.as.unop⟩).app M.of.obj := by rfl

@[simp] theorem graphPushforward_naturality_hom_app_iso_hom (a : i ⟶ j)
    (M : Core (InvertibleSheaf i.as.unop.left)) :
    (((graphPushforward f).naturality a).hom.toNatTrans.app M).iso.hom =
      letI : M.of.obj.IsQuasicoherent :=
        InvertibleSheaf.isInvertible_le_isQuasicoherent _ _ M.of.property
      letI := isIso_pushforwardBaseChange_graph f a.as.unop M.of.obj
      inv ((pushforwardBaseChange ⟨(Over.graph f).naturality a.as.unop⟩).app M.of.obj) := by rfl

end AlgebraicGeometry.Scheme.Modules
