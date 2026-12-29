/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph
public import QPainleve.CategoryTheory.Comma.Over.Graph

/-! # Graphs in families of points of a scheme -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.Over

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- At a test point the unit is the graph section of that point over S. -/
theorem graph_app (T : Over X) :
    (graph f).app T = graphSection (T := (Over.map f).obj T) (Over.homMk T.hom rfl) := by
  apply Limits.pullback.hom_ext
  · exact (graph_app_fst f T).trans
      (graphSection_fst (T := (Over.map f).obj T) (Over.homMk T.hom rfl)).symm
  · exact (graph_app_snd f T).trans
      (graphSection_snd (T := (Over.map f).obj T) (Over.homMk T.hom rfl)).symm

/-- The closed immersion instance for a graph section, stated for the component
of the natural transformation so typeclass search can find it. -/
instance isClosedImmersion_graph [IsSeparated f] (T : Over X) :
    IsClosedImmersion ((graph f).app T) := by
  rw [graph_app]
  infer_instance

/-- A graph is an immersion because it is a section of the first projection. -/
instance isImmersion_graph (T : Over X) : IsImmersion ((graph f).app T) :=
  ((graph f).app T).isImmersion_of_comp_eq_id (graph_app_fst f T)

/-- A relative point has affine graph if the diagonal is affine. -/
instance isAffineHom_graphSection [IsAffineHom (Limits.pullback.diagonal f)]
    {T : Over S} (a : T ⟶ Over.mk f) : IsAffineHom (graphSection a) := by
  have := IsAffineHom.diagonal_of_isPullback (IsPullback.of_hasPullback T.hom f).flip
  have : IsAffineHom (graphSection a ≫ Limits.pullback.fst T.hom f) := by
    rw [graphSection_fst]
    exact inferInstanceAs (IsAffineHom (𝟙 (show Scheme.{u} from T.left)))
  exact IsAffineHom.of_comp_of_affine_diagonal _ (Limits.pullback.fst T.hom f)

/-- A graph is affine when the diagonal of the family is affine. -/
instance isAffineHom_graph [IsAffineHom (Limits.pullback.diagonal f)] (T : Over X) :
    IsAffineHom ((graph f).app T) := by
  rw [graph_app]
  infer_instance

local notation "π" => Over.forget (Over.mk f)
local notation "B" => Over.pullback f ⋙ Over.forget X

/-- The universal graph on the iterated slice of relative points. -/
-- The type of `pointsWithLinePushforward_map_ι` identifies the source and target of the
-- induced morphism with pushforwards along `graphSection` before any rewriting can occur.
@[expose] def relativeGraph : π ⋙ Over.forget S ⟶ π ⋙ B where
  app T := graphSection T.hom
  naturality {T U} a := by
    change a.left.left ≫ graphSection U.hom = graphSection T.hom ≫ baseChangeMap f a.left
    rw [← graphSection_comp_baseChangeMap, Over.w]

@[simp] theorem relativeGraph_app (T : Over (Over.mk f)) :
    (relativeGraph f).app T = graphSection T.hom := by rfl

theorem relativeGraph_equifibered : NatTrans.Equifibered (relativeGraph f) := by
  intro T U a
  have H := (isPullback_graphSection a.left U.hom).flip
  rw [Over.w] at H
  exact H

instance (T : Over (Over.mk f)) : IsImmersion ((relativeGraph f).app T) := by
  rw [relativeGraph_app]
  exact (graphSection T.hom).isImmersion_of_comp_eq_id (graphSection_fst T.hom)

variable [IsAffineHom (Limits.pullback.diagonal f)]

instance (T : Over (Over.mk f)) : IsAffineHom ((relativeGraph f).app T) := by
  rw [relativeGraph_app]
  infer_instance

end CategoryTheory.Over
