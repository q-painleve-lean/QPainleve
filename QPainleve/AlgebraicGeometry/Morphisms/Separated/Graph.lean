/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph

/-! # Graphs in families of points of a scheme -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.Over

variable {X S : Scheme.{u}} (f : X ⟶ S)

private theorem map_comp_homMk {T U : Over X} (a : T ⟶ U) :
    (Over.map f).map a ≫ (Over.homMk U.hom rfl : (Over.map f).obj U ⟶ Over.mk f) =
      Over.homMk T.hom rfl := by
  ext
  exact Over.w a

/-- The graph sections of the points over X form a natural transformation. -/
def graph : forget X ⟶ Over.map f ⋙ Over.pullback f ⋙ forget X :=
  Functor.whiskerRight (Over.mapPullbackAdj f).unit (Over.forget X)

/-- At a test point the unit is the graph section of that point over S. -/
theorem graph_app (T : Over X) :
    (graph f).app T = graphSection (T := (Over.map f).obj T) (Over.homMk T.hom rfl) := by
  change ((Over.mapPullbackAdj f).unit.app T).left = _
  rw [Over.mapPullbackAdj_unit_app]
  apply Limits.pullback.hom_ext
  · rw [graphSection_fst]
    exact Limits.pullback.lift_fst _ _ _
  · rw [graphSection_snd]
    exact Limits.pullback.lift_snd _ _ _

/-- The closed immersion instance for a graph section, stated for the component
of the natural transformation so typeclass search can find it. -/
instance isClosedImmersion_graph [IsSeparated f] (T : Over X) :
    IsClosedImmersion ((graph f).app T) := by
  rw [graph_app]
  infer_instance

-- State the projections with T.hom so that simp matches them before the
-- test object is viewed over S.
@[reassoc (attr := simp)] theorem graph_app_fst (T : Over X) :
    (graph f).app T ≫ Limits.pullback.fst (T.hom ≫ f) f = 𝟙 T.left := by
  rw [graph_app]
  exact graphSection_fst (T := (Over.map f).obj T) (Over.homMk T.hom rfl)

@[reassoc (attr := simp)] theorem graph_app_snd (T : Over X) :
    (graph f).app T ≫ Limits.pullback.snd (T.hom ≫ f) f = T.hom := by
  rw [graph_app]
  exact graphSection_snd (T := (Over.map f).obj T) (Over.homMk T.hom rfl)

/-- Every change of test scheme pulls back the graph square. -/
theorem graph_equifibered : NatTrans.Equifibered (graph f) := by
  intro T U a
  have H := isPullback_graphSection ((Over.map f).map a) (Over.homMk U.hom rfl)
  rw [map_comp_homMk] at H
  change IsPullback a.left ((graph f).app T) ((graph f).app U) _
  rw [graph_app, graph_app]
  exact H.flip

end CategoryTheory.Over
