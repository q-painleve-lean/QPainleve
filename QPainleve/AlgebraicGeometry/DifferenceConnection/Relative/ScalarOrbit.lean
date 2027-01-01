/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.ScalarIso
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
def baseScalarAction (hp : σ ≫ p = p) : Γ(S, ⊤)ˣ →* Aut (𝟭 C) where
  toFun c := .of (NatIso.ofComponents (fun E ↦ (baseAut E p hp c).asIso)
    (fun f ↦ (baseAut_naturality _ p hp f c).symm))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext E
    change (baseAut E p hp 1).asIso.hom = 𝟙 E
    rw [map_one]
    rfl
  map_mul' c d := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext E
    change (baseAut E p hp (c * d)).asIso.hom =
      (baseAut E p hp d).asIso.hom ≫ (baseAut E p hp c).asIso.hom
    rw [map_mul]
    rfl

variable {I}

/-- Evaluation of the central action is the action on the given family. -/
@[simp] theorem baseScalarAction_hom_app (E : C) (c : Γ(S, ⊤)ˣ) :
    (baseScalarAction I p hp c).asIso.hom.app E = (baseAut E p hp c).asIso.hom := by
  rfl

/-- The subgroup removed by the orbit quotient is exactly the image of the base units. -/
theorem scalarSubgroup_baseScalarAction (E : C) :
    (baseScalarAction I p hp).scalarSubgroup E = (baseAut E p hp).range := by
  rw [MonoidHom.scalarSubgroup_def]
  rfl

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] [σ.IsOver (Spec (.of R))]

/-- Over an affine base use units of the given ring as the acting group. -/
def scalarAction (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [σ.IsOver (Spec (.of R))] (I : X.IdealSheafData) :
    Rˣ →* Aut (𝟭 (RelativeDifferenceConnection σ I)) :=
  (baseScalarAction (σ := σ) I (X ↘ Spec (.of R)) HomIsOver.comp_over).comp
    (Units.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom)

/-- Evaluation of the affine action gives the scalar endomorphism. -/
@[simp] theorem scalarAction_hom_app (E : C) (c : Rˣ) :
    (scalarAction (σ := σ) R I c).asIso.hom.app E = scalarHom E (c : R) := by
  rw [scalarAction, MonoidHom.comp_apply, baseScalarAction_hom_app]
  apply hom_ext
  apply ObjectProperty.hom_ext
  rw [baseAut_apply, scalarHom_hom, Scheme.Modules.smul_eq_comp_globalSectionsSmul,
    Category.id_comp, Scheme.Modules.baseRingToGlobalSections_apply]
  rfl

/-- Two horizontal morphisms become equal in the quotient precisely when
their underlying maps differ by multiplication by a base unit. -/
theorem functor_map_eq_iff_exists_units_smul_eq (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [σ.IsOver (Spec (.of R))] {E F : C} (f g : E ⟶ F) :
    let Q := CategoryTheory.Quotient.functor (scalarAction (σ := σ) R I).scalarOrbit
    Q.map f = Q.map g ↔ ∃ c : Rˣ, (c : R) • f.hom.hom.hom = g.hom.hom.hom := by
  dsimp only
  rw [CategoryTheory.Quotient.functor_map_eq_iff, MonoidHom.scalarOrbit_iff]
  exact exists_congr fun c ↦ by
    rw [scalarAction_hom_app, ← scalarHom_naturality, scalarHom_comp_eq_iff]

/-- The automorphism group at the image of a connection is trivial
exactly when every automorphism is scalar. Faithfulness of the scalar
action is not required for this conclusion. -/
theorem subsingleton_aut_scalarOrbit_iff (E : C) :
    let Q := CategoryTheory.Quotient.functor (scalarAction (σ := σ) R I).scalarOrbit
    Subsingleton (Aut (Q.obj E)) ↔ Function.Surjective (scalarAut E : Rˣ →* Aut E) := by
  intro Q
  have he (a : Aut E) : Q.mapAut E a = 1 ↔ ∃ c : Rˣ, scalarAut E c = a := by
    change a ∈ (Q.mapAut E).ker ↔ _
    rw [MonoidHom.ker_mapAut_scalarOrbit, MonoidHom.mem_scalarSubgroup_iff]
    refine exists_congr fun c ↦ ?_
    rw [Aut.ext_iff, Iso.ext_iff, scalarAction_hom_app, scalarAut_hom]
  constructor
  · intro h a
    exact (he a).mp (Subsingleton.elim _ _)
  · intro h
    have hu (b : Aut (Q.obj E)) : b = 1 := by
      obtain ⟨a, rfl⟩ := Q.mapAut_surjective E b
      exact (he a).mpr (h a)
    exact ⟨fun a b ↦ (hu a).trans (hu b).symm⟩

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
