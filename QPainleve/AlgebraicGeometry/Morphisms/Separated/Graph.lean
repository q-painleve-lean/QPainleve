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
-- Expose the components to apply the pointwise graph results.
@[expose] def graph : forget X ⟶ Over.map f ⋙ Over.pullback f ⋙ forget X where
  app T := graphSection (T := (Over.map f).obj T) (Over.homMk T.hom rfl)
  naturality T U a := by
    have H := graphSection_comp_baseChangeMap ((Over.map f).map a) (Over.homMk U.hom rfl)
    rw [map_comp_homMk] at H
    exact H.symm

/-- The closed immersion instance for a graph section, stated for the component
of the natural transformation so typeclass search can find it. -/
instance isClosedImmersion_graph [IsSeparated f] (T : Over X) :
    IsClosedImmersion ((graph f).app T) :=
  inferInstanceAs (IsClosedImmersion
    (graphSection (T := (Over.map f).obj T) (Over.homMk T.hom rfl)))

-- State the projections with T.hom so that simp matches them before the
-- test object is viewed over S.
@[reassoc (attr := simp)] theorem graph_app_fst (T : Over X) :
    (graph f).app T ≫ Limits.pullback.fst (T.hom ≫ f) f = 𝟙 T.left :=
  graphSection_fst (T := (Over.map f).obj T) (Over.homMk T.hom rfl)

@[reassoc (attr := simp)] theorem graph_app_snd (T : Over X) :
    (graph f).app T ≫ Limits.pullback.snd (T.hom ≫ f) f = T.hom :=
  graphSection_snd (T := (Over.map f).obj T) (Over.homMk T.hom rfl)

/-- Every change of test scheme pulls back the graph square. -/
theorem graph_equifibered : NatTrans.Equifibered (graph f) := by
  intro T U a
  have H := isPullback_graphSection ((Over.map f).map a) (Over.homMk U.hom rfl)
  rw [map_comp_homMk] at H
  exact H.flip

end CategoryTheory.Over
