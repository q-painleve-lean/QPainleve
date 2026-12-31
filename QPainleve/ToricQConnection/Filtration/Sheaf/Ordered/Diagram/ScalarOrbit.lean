/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.CommonLine
public import QPainleve.AlgebraicGeometry.Modules.Labelled.Window.Scalar.Orbit
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Basic

/-! # The common line and the relative scalar quotient of ordered diagrams -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod.Labelled.Restricted
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{max u v}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type v} {n : I → ℕ}
    (P : (A.labelled (RayIndex n) Unit).ObjectProperty) [P.IsClosedUnderMapObj]
    (h : ∀ X : C, ∀ M : (labelledPropertyAt P X).FullSubcategory,
      Window 1 (fun i ↦ filtration M.obj i 0))
    {X : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)
local notation "R" X:arg => ObjectProperty.FullSubcategory (labelledPropertyAt P X)

/-- The common line functor has weight one for the scalar action on the
entire ray diagram, including all intermediate flags. -/
theorem hasWeightOne_commonLine (X : C) :
    ((commonLine.{u,v} P h).app (O X)).toFunctor.HasWeightOne
      (labelledScalarAction (labelledPropertyAt P X)) := by
  rw [commonLine_app_toFunctor.{u,v} P h X]
  exact ObjectProperty.hasWeightOne_windowLine _ _ _ _

/-- Scalar classes paired with the common line. -/
abbrev scalarProjectionWithCommonLine (X : C) :=
  (scalarProjection (labelledPropertyAt P X)).prod' ((commonLine.{u,v} P h).app (O X)).toFunctor

/-- Recording both components recovers arrows of the full ray diagram. -/
def fullyFaithfulScalarProjectionWithCommonLine (X : C) :
    (scalarProjectionWithCommonLine.{u,v} P h X).FullyFaithful :=
  (hasWeightOne_commonLine.{u,v} P h X).fullyFaithfulProd'

/-- On each fixed base, a pair occurs exactly when the specified line is
isomorphic to the zero intersection of the representative. -/
theorem mem_essImage_scalarProjectionWithCommonLine_iff (M : R X)
    (L : Core (TauCeti.AlgebraicGeometry.InvertibleSheaf (S.obj X))) :
    (scalarProjectionWithCommonLine.{u,v} P h X).essImage ((scalarProjection _).obj M, L) ↔
      Nonempty (((commonLine.{u,v} P h).app (O X)).toFunctor.obj M ≅ L) :=
  MonoidHom.mem_essImage_prod'_scalarOrbit_iff (labelledScalarAction (labelledPropertyAt P X))
    ((commonLine.{u,v} P h).app (O X)).toFunctor M L

end AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram
