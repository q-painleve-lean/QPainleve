/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Section
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-! # Coordinate sections as local frames of the hyperplane bundle -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u v

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type (max u v)) (I : Type v) [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R

/-- Multiplication identifies the tensor product of two twists with the twist by the sum. -/
def polynomialTwistingSheafTensorIso (m n : ℤ) :
    twistingSheaf 𝒜 m ⊗ twistingSheaf 𝒜 n ≅ twistingSheaf 𝒜 (m + n) :=
  twistingSheaf.tensorObjIso MvPolynomial.X (MvPolynomial.X_mem_homogeneousSubmodule (R := R))
    (iSup_basicOpen_polynomial_eq_top R I) m n

@[simp]
theorem polynomialTwistingSheafTensorIso_hom_app_tmulRight (m n : ℤ)
    (U : (Proj 𝒜).Opens) (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U)) :
    (polynomialTwistingSheafTensorIso R I m n).hom.app U
      (Scheme.Modules.tmulRight (twistingSheaf 𝒜 m) t s) = twistingSheaf.mul 𝒜 U m n s t :=
  twistingSheaf.tensorObjIso_hom_app_tmulRight _ _ _ m n U s t

@[simp]
theorem polynomialTwistingSheafTensorIso_inv_app_mul (m n : ℤ)
    (U : (Proj 𝒜).Opens) (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U)) :
    (polynomialTwistingSheafTensorIso R I m n).inv.app U (twistingSheaf.mul 𝒜 U m n s t) =
      Scheme.Modules.tmulRight (twistingSheaf 𝒜 m) t s := by
  rw [← polynomialTwistingSheafTensorIso_hom_app_tmulRight R I m n U s t]
  exact Iso.modules_hom_inv_id_app_apply _ _ _

/-- All polynomial twists are invertible, including when the variables are
indexed in a smaller universe than the coefficient ring. -/
theorem isInvertible_polynomialTwistingSheaf (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) (twistingSheaf 𝒜 n) :=
  isInvertible_twistingSheaf_of_degreeOne_cover MvPolynomial.X
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R)) (iSup_basicOpen_polynomial_eq_top R I) n

open Scheme.Modules

/-- The section of the hyperplane bundle given by the i-th homogeneous coordinate. -/
def polynomialCoordinate (i : I) : 𝟙_ (Proj 𝒜).Modules ⟶ twistingSheaf 𝒜 1 :=
  degreeOneSection («𝒜» := 𝒜)
    ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩

theorem polynomialCoordinate_def (i : I) :
    polynomialCoordinate R I i = degreeOneSection («𝒜» := 𝒜)
      ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩ := by rfl

@[simp] theorem unitHomEquivTop_polynomialCoordinate (i : I) :
    (twistingSheaf 𝒜 1).unitHomEquivTop (polynomialCoordinate R I i) =
      toTwistingSheaf 𝒜 (j := 1) rfl ⊤
        ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩ := by
  rw [polynomialCoordinate_def, unitHomEquivTop_degreeOneSection]

/-- A homogeneous coordinate gives a frame exactly on its standard chart. -/
@[simp] theorem isIso_linearStalkFunctor_map_polynomialCoordinate_iff (i : I) (x : Proj 𝒜) :
    IsIso ((linearStalkFunctor x).map (polynomialCoordinate R I i)) ↔
      x ∈ basicOpen 𝒜 (MvPolynomial.X i) :=
  isIso_linearStalkFunctor_map_degreeOneSection_iff MvPolynomial.X
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R)) (iSup_basicOpen_polynomial_eq_top R I)
    ⟨_, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩ x

/-- At each point some homogeneous coordinate trivializes the hyperplane bundle. -/
theorem exists_isIso_linearStalkFunctor_map_polynomialCoordinate (x : Proj 𝒜) :
    ∃ i, IsIso ((linearStalkFunctor x).map (polynomialCoordinate R I i)) :=
  exists_isIso_linearStalkFunctor_map_degreeOneSection MvPolynomial.X
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R)) (iSup_basicOpen_polynomial_eq_top R I) x

end AlgebraicGeometry.Proj
