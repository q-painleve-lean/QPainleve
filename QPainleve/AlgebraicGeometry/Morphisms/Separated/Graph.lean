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

end CategoryTheory.Over
