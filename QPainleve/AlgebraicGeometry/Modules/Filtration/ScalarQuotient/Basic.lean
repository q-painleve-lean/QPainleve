/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Quotient.ScalarOrbit
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The scalar quotient of a full subgroupoid of labelled modules

At a fixed scheme the relative scalars are the global units. Only arrows of the
labelled modules are quotiented. Objects and their labels are unchanged.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {I G : Type*} {A : Y.Modules} [MonObj A]
    (P : ObjectProperty (Mod.Labelled I G A))

/-- The uniform action of global units, natural in the labelled module. -/
def labelledScalarAction : Γ(Y, ⊤)ˣ →* Aut (𝟭 P.FullSubcategory) where
  toFun u := .of (NatIso.ofComponents (fun M ↦ (labelledScalars P M u).asIso)
    (fun f ↦ (labelledScalars_naturality P _ f u).symm))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    ext M : 2
    change (labelledScalars P M 1).asIso.hom = 𝟙 M
    simp
  map_mul' u v := by
    apply Aut.ext
    apply Iso.ext
    ext M : 2
    change (labelledScalars P M (u * v)).asIso.hom =
      (labelledScalars P M v).asIso.hom ≫ (labelledScalars P M u).asIso.hom
    simp

@[simp] theorem labelledScalarAction_hom_app (u : Γ(Y, ⊤)ˣ) (V : P.FullSubcategory) :
    (labelledScalarAction P u).asIso.hom.app V = (labelledScalars P V u).asIso.hom := by rfl

@[simp] theorem labelledScalarAction_inv_app (u : Γ(Y, ⊤)ˣ) (V : P.FullSubcategory) :
    (labelledScalarAction P u).asIso.inv.app V = (labelledScalars P V u).asIso.inv := by rfl

/-- The fibrewise quotient before stackification. -/
abbrev ScalarQuotient := CategoryTheory.Quotient (HomRel.scalarOrbit (labelledScalarAction P))

/-- Keep each object and take isomorphisms up to a global unit. -/
abbrev scalarProjection : P.FullSubcategory ⥤ ScalarQuotient P :=
  Quotient.functor _

@[simp] theorem scalarProjection_map_scalar (V : P.FullSubcategory) (u : Γ(Y, ⊤)ˣ) :
    (scalarProjection P).map (labelledScalars P V u).asIso.hom = 𝟙 _ := by
  rw [← labelledScalarAction_hom_app, Quotient.functor_map_scalarOrbit]
  rfl

theorem scalarProjection_map_eq_iff {V W : P.FullSubcategory} (f k : V ⟶ W) :
    (scalarProjection P).map f = (scalarProjection P).map k ↔
      ∃ u, f ≫ (labelledScalars P W u).asIso.hom = k := by
  simp only [scalarProjection, Quotient.functor_map_eq_iff, HomRel.scalarOrbit,
    labelledScalarAction_hom_app]

theorem ker_scalarProjection_mapAut (V : P.FullSubcategory) :
    ((scalarProjection P).mapAut V).ker = (labelledScalars P V).range := by
  rw [scalarProjection, Quotient.ker_mapAut_scalarOrbit]
  ext g
  rw [Quotient.mem_scalarSubgroup_iff]
  exact exists_congr fun u ↦ by
    rw [labelledScalarAction_hom_app]
    exact ⟨fun h ↦ Aut.ext (Iso.ext h), fun h ↦ congrArg (fun z ↦ (Aut.asIso z).hom) h⟩

end AlgebraicGeometry.Scheme.Modules
