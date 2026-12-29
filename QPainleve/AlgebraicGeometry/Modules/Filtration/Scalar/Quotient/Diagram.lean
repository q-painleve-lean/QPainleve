/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Basic
public import QPainleve.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import QPainleve.CategoryTheory.Bicategory.Functor.FiberRel.ScalarOrbit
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

/-- The orbits of global units in the fibres of a family of labelled modules. -/
def scalarRelation : P.fullsubcategory.FiberRel :=
  Pseudofunctor.FiberRel.scalarOrbit (F := P.fullsubcategory)
    (G := fun i ↦ Γ(S.obj i.as.unop, ⊤)ˣ)
    (fun i ↦ labelledScalarAction (p i.as.unop))
    fun f ↦ exists_map_labelledScalarAction P f.as.unop

@[simp] theorem scalarRelation_rel (i : LocallyDiscrete Cᵒᵖ) :
    (scalarRelation P).rel i = (labelledScalarAction (p i.as.unop)).scalarOrbit := by
  exact Pseudofunctor.FiberRel.scalarOrbit_rel (F := P.fullsubcategory)
    (G := fun j ↦ Γ(S.obj j.as.unop, ⊤)ˣ)
    (fun j ↦ labelledScalarAction (p j.as.unop))
    (fun f ↦ exists_map_labelledScalarAction P f.as.unop) i

/-- Quotient prior to any sheafification or stackification. -/
abbrev scalarDiagram := (scalarRelation P).quotient

/-- The quotient projection over the entire base. -/
abbrev scalarDiagramProjection : P.fullsubcategory ⟶ scalarDiagram P :=
  (scalarRelation P).projection

/-- Over each object of the diagram the projection kills precisely the scalar subgroup. -/
theorem ker_scalarDiagramProjection_app_mapAut (X : C) (V : P.fullsubcategory.obj (O X)) :
    (((scalarDiagramProjection P).app (O X)).toFunctor.mapAut V).ker =
      (show Γ(S.obj X, ⊤)ˣ →* Aut V from labelledScalars (p X) V).range := by
  change ((Quotient.functor ((scalarRelation P).rel (O X))).mapAut V).ker = _
  rw [scalarRelation_rel]
  exact ker_scalarProjection_mapAut (p X) V

/-- Killing global units supplies the relation proof for the explicit lift. -/
theorem respects_scalarRelation_iff {D : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (η : P.fullsubcategory ⟶ D) :
    (scalarRelation P).Respects η ↔
      ∀ (X : C) (V : (p X).FullSubcategory) (u : Γ(S.obj X, ⊤)ˣ),
        (η.app (O X)).toFunctor.map (labelledScalars _ V u).asIso.hom = 𝟙 _ := by
  unfold scalarRelation
  erw [Pseudofunctor.FiberRel.respects_scalarOrbit_iff]
  · constructor
    · intro h X V u
      rw [← labelledScalarAction_hom_app]
      exact h (O X) V u
    · intro h i V u
      erw [labelledScalarAction_hom_app]
      exact h i.as.unop V u
  · exact fun f ↦ exists_map_labelledScalarAction P f.as.unop

/-- A transformation factors through the quotient iff it kills global units
on every scheme of the diagram. -/
theorem mem_essImage_precomp_scalarDiagramProjection_iff {D : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (η : P.fullsubcategory ⟶ D) :
    (precomp D (scalarDiagramProjection P)).essImage η ↔
      ∀ (X : C) (V : (p X).FullSubcategory) (u : Γ(S.obj X, ⊤)ˣ),
        (η.app (O X)).toFunctor.map (labelledScalars _ V u).asIso.hom = 𝟙 _ := by
  rw [scalarDiagramProjection, Pseudofunctor.FiberRel.mem_essImage_precomp_iff,
    respects_scalarRelation_iff]

end AlgebraicGeometry.Scheme.Modules.Filtration
