/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Diagram
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Total.Quotient

/-! # The universal property of the relative scalar quotient over the test site -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u v w u₁ v₁

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {B : Type u₁} [Category.{v₁} B] (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v, w})
    {S : (∫ᶜ F) ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I G : Type*}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "p" X:arg => labelledPropertyAt P X

/-- A transformation is insensitive to the units acting above a fixed parameter.
There is no requirement on the images of automorphisms of the parameter. -/
abbrev KillsRelativeScalars {D : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat}
    (θ : totalFamily F P.fullsubcategory ⟶ D) : Prop :=
  ∀ (X : ∫ᶜ F) (V : (p X).FullSubcategory) (u : Γ(S.obj X, ⊤)ˣ),
    (θ.app ⟨op X.base⟩).toFunctor.map
      ((totalInclusion F P.fullsubcategory X).map (labelledScalars _ V u).asIso.hom) = 𝟙 _

/-- Descent through the total quotient is equivalent to triviality on the
relative scalar action, with no restriction on the target pseudofunctor. -/
theorem mem_essImage_precomp_totalFamilyMap_scalarDiagramProjection_iff
    {D : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat}
    (θ : totalFamily F P.fullsubcategory ⟶ D) :
    (precomp D (totalFamilyMap F (scalarDiagramProjection P))).essImage θ ↔
      KillsRelativeScalars F P θ := by
  rw [KillsRelativeScalars, mem_essImage_precomp_totalFamilyMap_iff]
  refine forall_congr' fun X ↦ ?_
  let L := totalInclusion F P.fullsubcategory X ⋙ (θ.app ⟨op X.base⟩).toFunctor
  simp only [scalarDiagramProjection, Pseudofunctor.FiberRel.projection_app_map_eq_iff,
    scalarRelation_rel]
  apply (MonoidHom.respects_scalarOrbit_iff (labelledScalarAction (p X)) L).trans
  rw [forall_comm]
  simp only [labelledScalarAction_hom_app]
  rfl

end AlgebraicGeometry.Scheme.Modules.Filtration
