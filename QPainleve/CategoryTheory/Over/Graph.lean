/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered

/-! # The graph of the structure map of a variable object of a slice -/

public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {X S : C} (f : X ⟶ S) [HasPullbacksAlong f]

/-- Over the slice at X, send a point T → X to its graph T → T ×[S] X.
This is the unit of postcomposition and pullback, on underlying objects. -/
def graph : forget X ⟶ Over.map f ⋙ Over.pullback f ⋙ forget X :=
  { app := fun T ↦ ((mapPullbackAdj f).unit.app T).left
    naturality := fun _ _ g ↦ congrArg CommaMorphism.left ((mapPullbackAdj f).unit.naturality g) }

theorem graph_app (T : Over X) :
    (graph f).app T = pullback.lift (𝟙 T.left) T.hom
      (show 𝟙 T.left ≫ (T.hom ≫ f) = T.hom ≫ f from Category.id_comp _) := by rfl

@[reassoc (attr := simp)] theorem graph_app_fst (T : Over X) :
    (graph f).app T ≫ pullback.fst (T.hom ≫ f) f = 𝟙 T.left := by
  rw [graph_app, pullback.lift_fst]

@[reassoc (attr := simp)] theorem graph_app_snd (T : Over X) :
    (graph f).app T ≫ pullback.snd (T.hom ≫ f) f = T.hom := by
  rw [graph_app, pullback.lift_snd]

/-- A map of test objects over X pulls back the graph square. -/
theorem graph_equifibered : NatTrans.Equifibered (graph f) := by
  intro T U a
  refine IsPullback.of_bot ?_ ((graph f).naturality a)
    (isPullback_pullback_map_left f ((Over.map f).map a))
  erw [graph_app_fst, graph_app_fst]
  change IsPullback a.left (𝟙 _) (𝟙 _) a.left
  exact IsPullback.of_vert_isIso ⟨by simp⟩

end CategoryTheory.Over
