/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-! # Matrices of linear forms on the projective line -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "L" => twistingLineBundleOne R
local notation "𝒪" => 𝟙_ (Scheme.Modules (projectiveLine R))

/-- The coefficients in the two homogeneous coordinates identify the
sections of the degree-one line with pairs of scalars. -/
def linearSectionEquiv : (Fin 2 → R) ≃ₗ[R] Γ((L).obj, ⊤) :=
  let e := (eqToIso (twistingLineBundleOne_obj R)).symm
  have := Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso e.hom) ⊤
  let f : Γ(Proj.twistingSheaf 𝒜 1, ⊤) →ₗ[R] Γ((L).obj, ⊤) :=
    { toFun := e.hom.app ⊤
      map_add' := map_add _
      map_smul' := by
        intro c x
        rw [base_smul_globalSections, RingHom.id_apply, base_smul_globalSections]
        exact Hom.app_smul _ _ _ }
  (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R (Fin 2 → R)).symm ≪≫ₗ
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop 1
      (Pi.basisFun R (Fin 2)) ≪≫ₗ
    LinearEquiv.ofBijective f (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))

/-- A standard basis vector gives the corresponding homogeneous coordinate. -/
@[simp] theorem linearSectionEquiv_single_one (i : Fin 2) :
    linearSectionEquiv R (Pi.single i 1) = coordinateSection R i := by
  rw [← Pi.basisFun_apply]
  let e := eqToIso (twistingLineBundleOne_obj R)
  have := Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso e.hom) ⊤
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
  rw [show e.hom.app ⊤ (coordinateSection R i) = _ from coordinateSection_def R i]
  let a := (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R (Fin 2 → R)).symm
    (Pi.basisFun R (Fin 2) i)
  let b := TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop 1
    (Pi.basisFun R (Fin 2))
  change e.hom.app ⊤ (e.inv.app ⊤ (b a)) = _
  rw [← AddCommGrpCat.comp_apply, ← Hom.comp_app, e.inv_hom_id, Hom.id_app,
    AddCommGrpCat.id_apply]
  rw [show b a = _ from
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop_apply 1 _ a]
  congr 1
  exact Subtype.ext ((TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply
    R _ _).trans (coord_eq_ι_basisFun R i).symm)

/-- Recover the coefficients of a coordinate section. -/
@[simp] theorem linearSectionEquiv_symm_coordinateSection (i : Fin 2) :
    (linearSectionEquiv R).symm (coordinateSection R i) = Pi.single i 1 :=
  (linearSectionEquiv R).symm_apply_eq.mpr (linearSectionEquiv_single_one R i).symm

/-- The linear form with coefficients `v` as a section. -/
theorem linearSectionEquiv_apply (v : Fin 2 → R) :
    linearSectionEquiv R v = ∑ i, v i • coordinateSection R i := by
  calc
    _ = linearSectionEquiv R (∑ i, v i • Pi.basisFun R (Fin 2) i) :=
      congrArg _ (by simpa using ((Pi.basisFun R (Fin 2)).sum_repr v).symm)
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ ((linearSectionEquiv R).map_smul _ _).trans
        (congrArg (v i • ·) (by simp))

/-- A pair of coefficients gives a linear form, viewed as a map from
the dual of the degree-one twist to the structure sheaf. -/
def linearFormEquiv : (Fin 2 → R) ≃ ((L).dual.obj ⟶ 𝒪) :=
  let d : (L).dual.obj ≅ (ihom (L).obj).obj 𝒪 := eqToIso (InvertibleSheaf.dual_obj _)
  (linearSectionEquiv R).toEquiv.trans <| (L).evaluationEquiv.trans d.symm.homFromEquiv

/-- The map of sheaves evaluates the dual on the corresponding section. -/
theorem linearFormEquiv_apply (v : Fin 2 → R) :
    linearFormEquiv R v = eqToHom (InvertibleSheaf.dual_obj (L)) ≫
      (L).evaluationEquiv (linearSectionEquiv R v) := (rfl)

/-- Recover the coefficients of a functional by dualizing it. -/
theorem linearFormEquiv_symm_apply (φ : (L).dual.obj ⟶ 𝒪) :
    (linearFormEquiv R).symm φ = (linearSectionEquiv R).symm
      ((L).evaluationEquiv.symm (eqToHom (InvertibleSheaf.dual_obj (L)).symm ≫ φ)) := (rfl)

variable (I J : Type) [Finite I] [Finite J]

/-- Matrices are indexed by target rows and source columns. -/
def linearMatrixEquiv : Matrix J I (Fin 2 → R) ≃
    ((⨁ fun _ : I ↦ (L).dual.obj) ⟶ ⨁ fun _ : J ↦ 𝒪) where
  toFun A := biproduct.matrix fun i j ↦ linearFormEquiv R (A j i)
  invFun f := Matrix.of fun j i ↦ (linearFormEquiv R).symm (biproduct.components f i j)
  left_inv A := by ext j i; simp [biproduct.matrix_components]
  right_inv f := by simp [biproduct.components_matrix]

/-- The entry at row `j`, column `i` is the composite from summand `i`
to summand `j`. -/
@[simp] theorem ι_linearMatrixEquiv_π (A : Matrix J I (Fin 2 → R)) (i : I) (j : J) :
    biproduct.ι _ i ≫ linearMatrixEquiv R I J A ≫ biproduct.π _ j =
      linearFormEquiv R (A j i) :=
  biproduct.matrix_components (f := fun _ : I ↦ (L).dual.obj)
    (g := fun _ : J ↦ 𝒪) (fun i j ↦ linearFormEquiv R (A j i)) i j

/-- Read off the coefficients of a single matrix entry. -/
@[simp] theorem linearMatrixEquiv_symm_apply
    (f : (⨁ fun _ : I ↦ (L).dual.obj) ⟶ ⨁ fun _ : J ↦ 𝒪) (j : J) (i : I) :
    (linearMatrixEquiv R I J).symm f j i =
      (linearFormEquiv R).symm (biproduct.components f i j) := (rfl)

end TauCeti.AlgebraicGeometry.projectiveLine
