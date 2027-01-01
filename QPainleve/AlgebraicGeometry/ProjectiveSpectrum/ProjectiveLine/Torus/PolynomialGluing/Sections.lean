/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic

/-! # Identifying torus sections of the glued bundle -/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero Polynomial

section

variable (M : (projectiveLine R).Modules)

/-- The signed polynomial action on the common module agrees with the
polynomials in the local Laurent coordinate, also at infinity. -/
theorem chartPolynomialModule_eq_torusPolynomialModuleAt (i : Fin 2) :
    chartPolynomialModule R Γ(M, U(R)) i = torusPolynomialModuleAt R M i := by
  apply Module.ext'
  intro p x
  rw [chartPolynomialModule_smul, torusPolynomialModuleAt_smul,
    ← restrict_affineCoordinateAlgEquiv, laurentModuleAt_smul,
    ← torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv,
    AlgEquiv.apply_symm_apply]

/-- The signed chart action factors through the corresponding Laurent action. -/
theorem isScalarTower_chartPolynomialModule_laurentModuleAt (i : Fin 2) :
    letI := chartPolynomialModule R Γ(M, U(R)) i
    letI := laurentModuleAt R M i
    IsScalarTower R[X] R[T;T⁻¹] Γ(M, U(R)) := by
  rw [chartPolynomialModule_eq_torusPolynomialModuleAt]
  exact isScalarTower_torusPolynomialModuleAt R M i

end

variable {M : (projectiveLine R).Modules}

namespace PolynomialLattices

variable (J : PolynomialLattices R Γ(M, U(R)))

local notation "V" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle J)

/-- For lattices inside torus sections, the common Laurent identification
is linear over the intrinsic ring of functions on the torus. -/
def gluedSectionsEquiv : Γ(V, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(M, U(R)) where
  __ := J.gluedLaurentEquiv.toAddEquiv
  map_smul' := map_smul_of_laurentLinear R V M 0 J.gluedLaurentEquiv.toLinearMap

@[simp] theorem gluedSectionsEquiv_apply (x : Γ(V, U(R))) :
    J.gluedSectionsEquiv R x = J.gluedLaurentEquiv x := by rfl

@[simp] theorem gluedSectionsEquiv_symm_apply (x : Γ(M, U(R))) :
    (J.gluedSectionsEquiv R).symm x = J.gluedLaurentEquiv.symm x := by rfl

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine
