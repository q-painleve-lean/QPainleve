/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.RationalMap.Composition.Basic
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Marked

/-!
# Rational evaluations of marked surface pairs

Changing the evaluation target preserves the entire marked pair definitionally.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v

namespace QPainleve.SignedClusterModularGroup

variable (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
  {L : Type v} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) (X : Scheme.{u})

/-- A marked pair equipped with a rational evaluation into the independent X coordinates. -/
structure MarkedSurface extends MarkedPair k n B where
  /-- The evaluation on the fixed surface. -/
  evaluation : toMarkedPair.surface ⤏ X

namespace MarkedSurface

variable {k n B X} (M : MarkedSurface k n B X)

/-- Equip the same marked pair with a new rational evaluation. -/
@[expose, simps toMarkedPair evaluation]
def withEvaluation {Y : Scheme.{u}} (f : M.surface ⤏ Y) : MarkedSurface k n B Y :=
  ⟨M.toMarkedPair, f⟩

@[simp] theorem withEvaluation_self : M.withEvaluation M.evaluation = M := rfl

@[simp] theorem withEvaluation_withEvaluation {Y Z : Scheme.{u}} (f : M.surface ⤏ Y)
    (g : M.surface ⤏ Z) : (M.withEvaluation f).withEvaluation g = M.withEvaluation g := rfl

/-- Postcompose the evaluation of a marked surface by a regular morphism. -/
@[expose, simps! toMarkedPair evaluation]
def compEvaluation {Y : Scheme.{u}} (g : X ⟶ Y) : MarkedSurface k n B Y :=
  M.withEvaluation (M.evaluation.compHom g)

/-- Replacing an evaluation discards any previous change of target. -/
@[simp] theorem compEvaluation_withEvaluation {Y Z : Scheme.{u}} (g : X ⟶ Y)
    (f : M.surface ⤏ Z) :
    (M.compEvaluation g).withEvaluation f = M.withEvaluation f := rfl

/-- After replacement, postcomposition acts on the new rational evaluation. -/
@[simp] theorem withEvaluation_compEvaluation {Y Z : Scheme.{u}} (f : M.surface ⤏ Y)
    (g : Y ⟶ Z) :
    (M.withEvaluation f).compEvaluation g = M.withEvaluation (f.compHom g) := rfl

/-- Postcomposition by the identity preserves the marked surface. -/
@[simp] theorem compEvaluation_id : M.compEvaluation (𝟙 X) = M := by
  rw [compEvaluation, Scheme.RationalMap.compHom_id]
  rfl

/-- Successive changes of evaluation compose in the target category. -/
@[simp] theorem compEvaluation_compEvaluation {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (M.compEvaluation f).compEvaluation g = M.compEvaluation (f ≫ g) := by
  exact congrArg M.withEvaluation (M.evaluation.compHom_compHom f g)

end MarkedSurface

end QPainleve.SignedClusterModularGroup
