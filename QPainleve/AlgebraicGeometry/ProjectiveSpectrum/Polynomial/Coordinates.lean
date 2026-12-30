/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Section
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section

/-! # Coordinate sections as local frames of the hyperplane bundle -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u v

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) (I : Type v) [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R

local notation "hX" => iSup_basicOpen_eq_top 𝒜 MvPolynomial.X
  (le_of_eq (MvPolynomial.irrelevant_eq_span_X I R))

/-- Multiplication identifies the tensor product of two twists with the twist by the sum. -/
def polynomialTwistingSheafTensorIso (m n : ℤ) :
    twistingSheaf 𝒜 m ⊗ twistingSheaf 𝒜 n ≅ twistingSheaf 𝒜 (m + n) :=
  twistingSheaf.tensorObjIso MvPolynomial.X (MvPolynomial.X_mem_homogeneousSubmodule (R := R))
    (hX) m n

/-- The tensor isomorphism for polynomial twists is the one induced by the
degree-one cover by the coordinate opens. -/
theorem polynomialTwistingSheafTensorIso_def (m n : ℤ) :
    polynomialTwistingSheafTensorIso R I m n =
      twistingSheaf.tensorObjIso MvPolynomial.X
        (MvPolynomial.X_mem_homogeneousSubmodule (R := R))
        (hX) m n := by rfl

@[simp]
theorem polynomialTwistingSheafTensorIso_hom_app_tmulRight (m n : ℤ)
    (U : (Proj 𝒜).Opens) (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U)) :
    (polynomialTwistingSheafTensorIso R I m n).hom.app U
      (Scheme.Modules.tmulRight (twistingSheaf 𝒜 m) t s) = twistingSheaf.mul 𝒜 U m n s t := by
  rw [polynomialTwistingSheafTensorIso_def, twistingSheaf.tensorObjIso_hom_app_tmulRight]

@[simp]
theorem polynomialTwistingSheafTensorIso_inv_app_mul (m n : ℤ)
    (U : (Proj 𝒜).Opens) (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U)) :
    (polynomialTwistingSheafTensorIso R I m n).inv.app U (twistingSheaf.mul 𝒜 U m n s t) =
      Scheme.Modules.tmulRight (twistingSheaf 𝒜 m) t s := by
  rw [polynomialTwistingSheafTensorIso_def, twistingSheaf.tensorObjIso_inv_app_mul]

/-- All polynomial twists are invertible, with independent universes for the variables
and the coefficient ring. -/
instance (priority := low) (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) (twistingSheaf 𝒜 n) :=
  isInvertible_twistingSheaf_of_degreeOne_cover MvPolynomial.X
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R)) (hX) n

open Scheme.Modules

/-- The section of the hyperplane bundle given by the i-th homogeneous coordinate. -/
def polynomialCoordinate (i : I) : 𝟙_ (Proj 𝒜).Modules ⟶ twistingSheaf 𝒜 1 :=
  degreeOneSection («𝒜» := 𝒜)
    ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩

theorem polynomialCoordinate_def (i : I) :
    polynomialCoordinate R I i = degreeOneSection («𝒜» := 𝒜)
      ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩ := by rfl

@[simp low] theorem unitHomEquivTop_polynomialCoordinate_eq_toTwistingSheaf (i : I) :
    (twistingSheaf 𝒜 1).unitHomEquivTop (polynomialCoordinate R I i) =
      toTwistingSheaf 𝒜 (j := 1) rfl ⊤
        ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩ := by
  rw [polynomialCoordinate_def, unitHomEquivTop_degreeOneSection]

/-- Use the coordinate section when the coefficient ring and variables
share a universe, so restriction and nonvanishing simplify directly. -/
@[simp] theorem unitHomEquivTop_polynomialCoordinate {S J : Type u} [CommRing S] (i : J) :
    (twistingSheaf (MvPolynomial.homogeneousSubmodule J S) 1).unitHomEquivTop
        (polynomialCoordinate S J i) = polynomialCoordinateSection ⊤ i := by
  rw [unitHomEquivTop_polynomialCoordinate_eq_toTwistingSheaf, polynomialCoordinateSection_def]

/-- A homogeneous coordinate gives a frame exactly on its standard chart. -/
@[simp] theorem isIso_linearStalkFunctor_map_polynomialCoordinate_iff (i : I) (x : Proj 𝒜) :
    IsIso ((linearStalkFunctor x).map (polynomialCoordinate R I i)) ↔
      x ∈ basicOpen 𝒜 (MvPolynomial.X i) :=
  isIso_linearStalkFunctor_map_degreeOneSection_iff MvPolynomial.X
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R)) (hX)
    ⟨_, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩ x

/-- At each point some homogeneous coordinate trivializes the hyperplane bundle. -/
theorem exists_isIso_linearStalkFunctor_map_polynomialCoordinate (x : Proj 𝒜) :
    ∃ i, IsIso ((linearStalkFunctor x).map (polynomialCoordinate R I i)) :=
  exists_isIso_linearStalkFunctor_map_degreeOneSection MvPolynomial.X
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R)) (hX) x

end AlgebraicGeometry.Proj
