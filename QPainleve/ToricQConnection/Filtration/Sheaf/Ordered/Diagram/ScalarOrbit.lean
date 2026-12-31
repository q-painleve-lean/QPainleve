/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.CommonLine
public import QPainleve.AlgebraicGeometry.LineBundle.ScalarOrbit.Automorphisms
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Basic
public import QPainleve.CategoryTheory.Functor.Prod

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
    {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)
local notation "R" X:arg => ObjectProperty.FullSubcategory (labelledPropertyAt P X)

/-- The common line functor has weight one for the scalar action on the
entire ray diagram, including all intermediate flags. -/
theorem hasWeightOne_commonLine (X : C) :
    ((commonLine.{u,v} P h).app (O X)).toFunctor.HasWeightOne
      (labelledScalarAction (labelledPropertyAt P X)) := by
  intro M g
  erw [labelledScalarAction_hom_app (labelledPropertyAt P X) g M,
    commonLine_map.{u,v} P h (X := X), intersectionLine_map_scalar.{u,v} P h (X := X)]
  erw [globalSectionsSmul_naturality, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

/-- Scalar classes paired with the common line. -/
abbrev scalarProjectionWithCommonLine (X : C) :=
  (scalarProjection (labelledPropertyAt P X)).prod' ((commonLine.{u,v} P h).app (O X)).toFunctor

/-- Recording both components recovers arrows of the full ray diagram. -/
def fullyFaithfulScalarProjectionWithCommonLine (X : C) :
    (scalarProjectionWithCommonLine.{u,v} P h X).FullyFaithful :=
  (hasWeightOne_commonLine.{u,v} P h X).fullyFaithfulProd

/-- On each fixed base, a pair occurs exactly when the specified line is
isomorphic to the zero intersection of the representative. -/
theorem mem_essImage_scalarProjectionWithCommonLine_iff (M : R X)
    (L : Core (TauCeti.AlgebraicGeometry.InvertibleSheaf (S.obj X))) :
    (scalarProjectionWithCommonLine.{u,v} P h X).essImage ((scalarProjection _).obj M, L) ↔
      Nonempty (((commonLine.{u,v} P h).app (O X)).toFunctor.obj M ≅ L) :=
  Functor.mem_essImage_prod'_iff _ _ M L fun Z ⟨e⟩ ↦ by
    obtain ⟨a, _⟩ := (scalarProjection (labelledPropertyAt P X)).mapIso_surjective
      (X := Z) (Y := M) e
    exact ⟨a⟩

/-- All vertical automorphisms are scalar precisely when those acting
trivially on the common line form the trivial subgroup. -/
theorem surjective_labelledScalars_iff_ker_commonLine_eq_bot (M : R X) :
    Function.Surjective (labelledScalars _ M) ↔
      (show Aut M →* Γ(S.obj X, ⊤)ˣ from
        ((commonLine.{u,v} P h).app (O X)).toFunctor.lineCharacter M).ker = ⊥ := by
  rw [← MonoidHom.range_eq_top, ← evaluation_mapAut_comp_labelledScalarAction,
    ← MonoidHom.scalarSubgroup_def]
  exact (hasWeightOne_commonLine.{u,v} P h X).scalarSubgroup_eq_top_iff_ker_lineCharacter_eq_bot M

end AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram
