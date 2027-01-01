/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Basic
public import QPainleve.CategoryTheory.Quotient.ScalarOrbit
import QPainleve.CategoryTheory.Functor.Aut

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
    (CategoryTheory.Quotient.functor (baseScalarAction I p hp).scalarOrbit).map f =
      (CategoryTheory.Quotient.functor (baseScalarAction I p hp).scalarOrbit).map g ↔
      ∃ c : Γ(S, ⊤)ˣ,
        Scheme.Modules.globalSectionsSmul E.sheaf.obj (p.appTop c) ≫ f.hom.hom.hom =
          g.hom.hom.hom := by
  rw [CategoryTheory.Quotient.functor_map_eq_iff, MonoidHom.scalarOrbit_iff]
  refine exists_congr fun c ↦ ?_
  rw [baseScalarAction_hom_app, ← baseAut_naturality,
    ← baseAction_asHom_hom E p hp (c : Γ(S, ⊤)), ← baseAut_hom E p hp c]
  exact ⟨fun h ↦ congrArg (fun k ↦ k.hom.hom.hom) h,
    fun h ↦ hom_ext (ObjectProperty.hom_ext _ h)⟩

/-- After quotienting by the global base units, the automorphism group is
trivial exactly when those units account for every automorphism. -/
theorem subsingleton_aut_baseScalarOrbit_iff (E : C) :
    Subsingleton (Aut
      ((CategoryTheory.Quotient.functor (baseScalarAction I p hp).scalarOrbit).obj E)) ↔
      Function.Surjective (baseAut E p hp) := by
  rw [MonoidHom.subsingleton_aut_scalarOrbit_iff, scalarSubgroup_baseScalarAction,
    MonoidHom.range_eq_top]

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] [σ.IsOver (Spec (.of R))]

local notation "Q(" R ")" => CategoryTheory.Quotient.functor
  (MonoidHom.scalarOrbit
    (baseScalarAction (σ := σ) I (X ↘ Spec (CommRingCat.of R)) HomIsOver.comp_over))

/-- On an affine base the orbit projection kills multiplication by any unit of the ring. -/
@[simp] theorem functor_map_scalarHom_units (E : C) (c : Rˣ) :
    Q(R).map (scalarHom E (c : R)) = 𝟙 _ := by
  rw [scalarHom_def]
  exact functor_map_baseAction_units (X ↘ Spec (.of R)) HomIsOver.comp_over E
    (c.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom)

/-- On an affine base, equality in the orbit category can be tested using units
of the coefficient ring on the underlying module maps. -/
theorem functor_map_eq_iff_exists_units_smul_eq (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [σ.IsOver (Spec (.of R))] {E F : C} (f g : E ⟶ F) :
    Q(R).map f = Q(R).map g ↔ ∃ c : Rˣ, (c : R) • f.hom.hom.hom = g.hom.hom.hom := by
  rw [functor_map_eq_iff_exists_base_units_smul_eq]
  let e := Units.mapEquiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toMulEquiv
  refine (e.toEquiv.exists_congr fun c ↦ ?_).symm
  rw [Scheme.Modules.smul_eq_globalSectionsSmul_comp, Scheme.Modules.baseRingToGlobalSections_apply]
  rfl

/-- Over an affine base the orbit automorphism group is trivial exactly when the
coefficient units account for every automorphism. -/
theorem subsingleton_aut_scalarOrbit_iff (E : C) :
    Subsingleton (Aut (Q(R).obj E)) ↔ Function.Surjective (scalarAut E R) := by
  rw [subsingleton_aut_baseScalarOrbit_iff]
  let e := Units.mapEquiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toMulEquiv
  rw [← e.toEquiv.surjective_comp (baseAut E (X ↘ Spec (.of R)) HomIsOver.comp_over)]
  simp only [Function.Surjective, Function.comp_apply, scalarAut_apply]
  rfl

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
