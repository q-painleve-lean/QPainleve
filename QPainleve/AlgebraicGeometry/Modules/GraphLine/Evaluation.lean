/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Normalized

/-! # Evaluation of normalized graph lines

It suffices to identify the evaluation functor on each fixed graph,
naturally in its coefficient line. The resulting comparison is natural
on the entire groupoid, in both directions of the equivalence.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : SplitEpi f → InvertibleSheaf S)

local notation "C" => Core (InvertibleSheaf S)
local notation "P" => Discrete (SplitEpi f) × C
local notation "E" => InvertibleSheaf.tensorDualFamilyEquivalence V

variable [IsSeparated f] (W : f.graphLineProperty.FullSubcategory ⥤ Core (InvertibleSheaf S))
    (e : ∀ s, CategoryTheory.Prod.sectR (Discrete.mk s) (Core (InvertibleSheaf S)) ⋙
      f.graphLineEquiv.functor ⋙ W ≅ (tensorRight (V s)).core)

local notation "π" => CategoryTheory.Prod.snd (Discrete (SplitEpi f)) C

/-- On all graphs together, evaluation is the second projection after
restoring the reference line of the section. -/
def graphLineEvaluationIso : f.graphLineEquiv.functor ⋙ W ≅ (E).inverse ⋙ π := by
  rw [InvertibleSheaf.tensorDualFamilyEquivalence_inverse]
  exact Functor.isoOverDiscreteSnd _ _ e

/-- The prescribed line is recovered functorially by evaluation, including
the action on automorphisms. -/
def normalizedGraphLineEvaluationIso :
    (f.normalizedGraphLineEquiv V).functor ⋙ W ≅ π := by
  rw [normalizedGraphLineEquiv_functor]
  exact Functor.associator _ _ _ ≪≫
    Iso.inverseCompIso (G := (E).symm) (f.graphLineEvaluationIso V W e)

/-- Conversely the recovered coefficient of a graph sheaf is its
evaluation, naturally in all isomorphisms of sheaves. -/
def normalizedGraphLineInverseSndIso :
    (f.normalizedGraphLineEquiv V).inverse ⋙ π ≅ W :=
  (Iso.isoInverseComp (G := f.normalizedGraphLineEquiv V)
    (f.normalizedGraphLineEvaluationIso V W e)).symm

end AlgebraicGeometry.Scheme.Hom
