/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarQuotient.Basic
public import QPainleve.CategoryTheory.Bicategory.Functor.FibreRel.ScalarOrbit
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Transitions

/-! # The scalar quotient over a diagram of schemes

Units pull back along every transition, so the scalar quotient is a pseudofunctor.
Its strong transformations into any other pseudofunctor are precisely the strong
transformations killing scalars, with all their modifications.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I G : Type*}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)
local notation "p" X:arg => labelledPropertyAt P X

/-- Reindexing carries the action of a unit to a scalar action in the target. -/
theorem exists_map_labelledScalarAction {X Y : C} (f : X ⟶ Y)
    (V : (p Y).FullSubcategory) (u : Γ(S.obj Y, ⊤)ˣ) :
    ∃ k : Γ(S.obj X, ⊤)ˣ,
      (windowTransition P f).map ((labelledScalarAction (p Y) u).asIso.hom.app V) =
        (labelledScalarAction (p X) k).asIso.hom.app ((windowTransition P f).obj V) := by
  refine ⟨Units.map (S.map f).appTop.hom.toMonoidHom u, ?_⟩
  rw [labelledScalarAction_hom_app, labelledScalarAction_hom_app, ← mapAut_labelledScalars,
    Functor.mapAut_apply_asIso, Functor.mapIso_hom]

/-- The orbits of global units in the fibres of a family of labelled modules. -/
@[expose] def scalarRelation : P.fullsubcategory.FibreRel :=
  Pseudofunctor.FibreRel.scalarOrbit (F := P.fullsubcategory)
    (G := fun i ↦ Γ(S.obj i.as.unop, ⊤)ˣ)
    (fun i ↦ labelledScalarAction (p i.as.unop))
    fun f ↦ exists_map_labelledScalarAction P f.as.unop

/-- Quotient prior to any sheafification or stackification. -/
abbrev scalarDiagram := (scalarRelation P).quotient

/-- The quotient projection over the entire base. -/
abbrev scalarDiagramProjection : P.fullsubcategory ⟶ scalarDiagram P :=
  (scalarRelation P).projection

/-- A transformation factors through the quotient iff it kills global units
on every scheme of the diagram. -/
theorem mem_essImage_scalarDiagram_iff {D : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (η : P.fullsubcategory ⟶ D) :
    (precomp D (scalarDiagramProjection P)).essImage η ↔
      ∀ (X : C) (V : (p X).FullSubcategory) (u : Γ(S.obj X, ⊤)ˣ),
        (η.app (O X)).toFunctor.map (labelledScalars _ V u).asIso.hom = 𝟙 _ := by
  unfold scalarDiagramProjection scalarRelation
  erw [Pseudofunctor.FibreRel.mem_essImage_scalarOrbit_iff]
  · constructor
    · intro h X V u
      rw [← labelledScalarAction_hom_app]
      exact h (O X) V u
    · intro h i V u
      erw [labelledScalarAction_hom_app]
      exact h i.as.unop V u
  · exact fun f ↦ exists_map_labelledScalarAction P f.as.unop

end AlgebraicGeometry.Scheme.Modules.Filtration
