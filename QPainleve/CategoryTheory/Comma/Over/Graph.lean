/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered

/-! # The graph section of a morphism in a slice -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {X S : C} (f : X ⟶ S) [HasPullbacksAlong f]

/-- The graph sections of the points over X form a natural transformation. -/
def graph : forget X ⟶ Over.map f ⋙ Over.pullback f ⋙ forget X :=
  Functor.whiskerRight (Over.mapPullbackAdj f).unit (Over.forget X)

@[reassoc (attr := simp)] theorem graph_app_fst (T : Over X) :
    (graph f).app T ≫ Limits.pullback.fst (T.hom ≫ f) f = 𝟙 T.left := by
  change ((Over.mapPullbackAdj f).unit.app T).left ≫ _ = _
  rw [Over.mapPullbackAdj_unit_app]
  exact Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem graph_app_snd (T : Over X) :
    (graph f).app T ≫ Limits.pullback.snd (T.hom ≫ f) f = T.hom := by
  change ((Over.mapPullbackAdj f).unit.app T).left ≫ _ = _
  rw [Over.mapPullbackAdj_unit_app]
  exact Limits.pullback.lift_snd _ _ _

/-- The graph is cartesian for each change of the test object. -/
theorem graph_equifibered : NatTrans.Equifibered (graph f) := by
  intro T U a
  apply IsPullback.flip
  refine IsPullback.of_right ?_ ((graph f).naturality a).symm
    (Over.isPullback_pullback_map_left f ((Over.map f).map a)).flip
  change IsPullback ((graph f).app T ≫ Limits.pullback.fst (T.hom ≫ f) f) a.left a.left
    ((graph f).app U ≫ Limits.pullback.fst (U.hom ≫ f) f)
  rw [graph_app_fst, graph_app_fst]
  exact IsPullback.id_horiz a.left

end CategoryTheory.Over
