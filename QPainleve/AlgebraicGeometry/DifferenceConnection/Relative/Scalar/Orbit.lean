/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.CategoryTheory.Functor.Aut
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Iso
public import QPainleve.CategoryTheory.Quotient.ScalarOrbit

/-! # Scalar orbits of horizontal morphisms -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {X S : Scheme.{u}} {σ : X ⟶ X} (I : X.IdealSheafData)
    (p : X ⟶ S) (hp : σ ≫ p = p)

local notation "C" => RelativeDifferenceConnection σ I

/-- The natural action of base units, before passing to the scalar orbit category. -/
def baseScalarAction (hp : σ ≫ p = p) : Γ(S, ⊤)ˣ →* Aut (𝟭 C) :=
  (𝟭 C).autMonoidHomOfComponents (fun E ↦ baseAut E p hp)
    (fun f c ↦ baseAut_naturality _ p hp f c)

variable {I}

/-- Evaluation of the central action is the action on the given family. -/
@[simp] theorem baseScalarAction_hom_app (E : C) (c : Γ(S, ⊤)ˣ) :
    (baseScalarAction I p hp c).asIso.hom.app E = (baseAut E p hp c).asIso.hom := by
  simp [baseScalarAction]

/-- Evaluation of the inverse action gives the inverse base automorphism. -/
@[simp] theorem baseScalarAction_inv_app (E : C) (c : Γ(S, ⊤)ˣ) :
    (baseScalarAction I p hp c).asIso.inv.app E = (baseAut E p hp c).asIso.inv := by
  simp [baseScalarAction]

/-- Evaluation at a connection recovers its action by base units. -/
@[simp] theorem evaluation_mapAut_comp_baseScalarAction (E : C) :
    (((evaluation C C).obj E).mapAut (𝟭 C)).comp (baseScalarAction I p hp) = baseAut E p hp := by
  rw [baseScalarAction, Functor.evaluation_mapAut_comp_autMonoidHomOfComponents]

/-- The subgroup removed by the orbit quotient is exactly the image of the base units. -/
@[simp] theorem scalarSubgroup_baseScalarAction (E : C) :
    (baseScalarAction I p hp).scalarSubgroup E = (baseAut E p hp).range := by
  rw [MonoidHom.scalarSubgroup_def, evaluation_mapAut_comp_baseScalarAction]

/-- The orbit projection identifies multiplication by a base unit with the identity. -/
@[simp] theorem functor_map_baseAction_units (E : C) (c : Γ(S, ⊤)ˣ) :
    (CategoryTheory.Quotient.functor (baseScalarAction I p hp).scalarOrbit).map
      (baseAction E p hp (c : Γ(S, ⊤))).asHom = 𝟙 _ := by
  rw [← baseAut_hom, ← baseScalarAction_hom_app]
  exact MonoidHom.functor_map_scalarOrbit _ c E

/-- Over any base scheme, two maps have the same orbit if and only if their
underlying module maps differ by multiplication by a global base unit. -/
theorem functor_map_eq_iff_exists_base_units_smul_eq {E F : C} (f g : E ⟶ F) :
    let Q := CategoryTheory.Quotient.functor (baseScalarAction I p hp).scalarOrbit
    Q.map f = Q.map g ↔ ∃ c : Γ(S, ⊤)ˣ,
      Scheme.Modules.globalSectionsSmul E.sheaf.obj (p.appTop c) ≫ f.hom.hom.hom =
        g.hom.hom.hom := by
  dsimp only
  rw [CategoryTheory.Quotient.functor_map_eq_iff, MonoidHom.scalarOrbit_iff]
  refine exists_congr fun c ↦ ?_
  rw [baseScalarAction_hom_app, ← baseAut_naturality,
    ← baseAction_apply E p hp (c : Γ(S, ⊤)), ← baseAut_hom E p hp c]
  exact ⟨fun h ↦ congrArg (fun k ↦ k.hom.hom.hom) h,
    fun h ↦ hom_ext (ObjectProperty.hom_ext _ h)⟩

/-- After quotienting by the global base units, the automorphism group is
trivial exactly when those units account for every automorphism. -/
theorem subsingleton_aut_baseScalarOrbit_iff (E : C) :
    let Q := CategoryTheory.Quotient.functor (baseScalarAction I p hp).scalarOrbit
    Subsingleton (Aut (Q.obj E)) ↔ Function.Surjective (baseAut E p hp) := by
  dsimp only
  rw [MonoidHom.subsingleton_aut_scalarOrbit_iff, scalarSubgroup_baseScalarAction,
    MonoidHom.range_eq_top]

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] [σ.IsOver (Spec (.of R))]

/-- Over an affine base use units of the given ring as the acting group. -/
def scalarAction (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (σ : X ⟶ X) [σ.IsOver (Spec (.of R))] (I : X.IdealSheafData) :
    Rˣ →* Aut (𝟭 (RelativeDifferenceConnection σ I)) :=
  (baseScalarAction (σ := σ) I (X ↘ Spec (.of R)) HomIsOver.comp_over).comp
    (Units.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom)

/-- Evaluation of the affine action gives the scalar endomorphism. -/
@[simp] theorem scalarAction_hom_app (E : C) (c : Rˣ) :
    (scalarAction R σ I c).asIso.hom.app E = scalarHom E (c : R) := by
  rw [scalarAction, MonoidHom.comp_apply, baseScalarAction_hom_app]
  rw [← scalarAut_hom, scalarAut_apply]

/-- The inverse affine action evaluates to multiplication by the inverse unit. -/
@[simp] theorem scalarAction_inv_app (E : C) (c : Rˣ) :
    (scalarAction R σ I c).asIso.inv.app E = scalarHom E (↑c⁻¹ : R) := by
  simpa only [map_inv, Aut.inv_asIso, Iso.symm_hom] using scalarAction_hom_app E c⁻¹

/-- Evaluation at a connection recovers its action by units of the affine base ring. -/
@[simp] theorem evaluation_mapAut_comp_scalarAction (E : C) :
    (((evaluation C C).obj E).mapAut (𝟭 C)).comp (scalarAction R σ I) = scalarAut E R := by
  rw [scalarAction, ← MonoidHom.comp_assoc, evaluation_mapAut_comp_baseScalarAction]
  ext c : 1
  exact (scalarAut_apply E c).symm

/-- The affine scalar subgroup is the image of the units of the base ring. -/
@[simp] theorem scalarSubgroup_scalarAction (E : C) :
    (scalarAction R σ I).scalarSubgroup E = (scalarAut E R).range := by
  rw [MonoidHom.scalarSubgroup_def, evaluation_mapAut_comp_scalarAction]

/-- On an affine base the orbit projection kills multiplication by any unit of the ring. -/
@[simp] theorem functor_map_scalarHom_units (E : C) (c : Rˣ) :
    (CategoryTheory.Quotient.functor (scalarAction R σ I).scalarOrbit).map
      (scalarHom E (c : R)) = 𝟙 _ := by
  rw [← scalarAction_hom_app]
  exact MonoidHom.functor_map_scalarOrbit _ c E

/-- Two horizontal morphisms become equal in the quotient precisely when
their underlying maps differ by multiplication by a base unit. -/
theorem functor_map_eq_iff_exists_units_smul_eq (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [σ.IsOver (Spec (.of R))] {E F : C} (f g : E ⟶ F) :
    let Q := CategoryTheory.Quotient.functor (scalarAction R σ I).scalarOrbit
    Q.map f = Q.map g ↔ ∃ c : Rˣ, (c : R) • f.hom.hom.hom = g.hom.hom.hom := by
  dsimp only
  rw [CategoryTheory.Quotient.functor_map_eq_iff, MonoidHom.scalarOrbit_iff]
  exact exists_congr fun c ↦ by
    rw [scalarAction_hom_app, ← scalarHom_naturality, scalarHom_comp_eq_iff]

/-- The automorphism group at the image of a connection is trivial
exactly when every automorphism is scalar. Faithfulness of the scalar
action is not required for this conclusion. -/
theorem subsingleton_aut_scalarOrbit_iff (E : C) :
    let Q := CategoryTheory.Quotient.functor (scalarAction R σ I).scalarOrbit
    Subsingleton (Aut (Q.obj E)) ↔ Function.Surjective (scalarAut E R) := by
  dsimp only
  rw [MonoidHom.subsingleton_aut_scalarOrbit_iff, scalarSubgroup_scalarAction,
    MonoidHom.range_eq_top]

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
