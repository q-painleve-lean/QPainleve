/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Quotient.ScalarOrbit
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The scalar quotient of a full subgroupoid of labelled modules

At a fixed scheme the relative scalars are the global units. Only arrows of the
labelled modules are quotiented. Objects and their labels are unchanged.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry QPainleve.ScalarAction

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {I G : Type*} {A : Y.Modules} [MonObj A]
    (P : ObjectProperty (Mod.Labelled I G A))

/-- The fibrewise quotient before stackification. -/
abbrev ScalarQuotient := CategoryTheory.Quotient (scalarOrbit (labelledScalarAction P))

/-- Keep each object and take isomorphisms up to a global unit. -/
abbrev scalarProjection : P.FullSubcategory ⥤ ScalarQuotient P :=
  Quotient.functor _

@[simp] theorem scalarProjection_map_scalar (V : P.FullSubcategory) (u : Γ(Y, ⊤)ˣ) :
    (scalarProjection P).map (labelledScalars P V u).asIso.hom = 𝟙 _ := by
  rw [← labelledScalarAction_hom_app, functor_map_scalarOrbit]
  rfl

theorem scalarProjection_map_eq_iff {V W : P.FullSubcategory} (f k : V ⟶ W) :
    (scalarProjection P).map f = (scalarProjection P).map k ↔
      ∃ u, f ≫ (labelledScalars P W u).asIso.hom = k := by
  simp only [scalarProjection, Quotient.functor_map_eq_iff, scalarOrbit_iff,
    labelledScalarAction_hom_app]

theorem ker_scalarProjection_mapAut (V : P.FullSubcategory) :
    ((scalarProjection P).mapAut V).ker = (labelledScalars P V).range := by
  rw [scalarProjection, ker_mapAut_scalarOrbit]
  ext g
  rw [mem_scalarSubgroup_iff]
  exact exists_congr fun u ↦ by
    rw [labelledScalarAction_hom_app]
    exact ⟨fun h ↦ Aut.ext (Iso.ext h), fun h ↦ congrArg (fun z ↦ (Aut.asIso z).hom) h⟩

end AlgebraicGeometry.Scheme.Modules
