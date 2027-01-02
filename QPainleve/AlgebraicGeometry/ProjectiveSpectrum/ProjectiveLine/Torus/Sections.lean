/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Coordinates
import QPainleve.AlgebraicGeometry.Modules.Restriction.BasicOpen
import QPainleve.Algebra.Module.Projective.CompHom
import TauCeti.Algebra.Algebra.Tower

/-! # The two polynomial lattices in Laurent sections -/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules)

/-- Laurent scalars on torus sections in the coordinate of the chosen chart. -/
@[instance_reducible] def laurentModuleAt (i : Fin 2) : Module R[T;T⁻¹] Γ(M, U) :=
  Module.compHom Γ(M, U) (torusCoordinateAlgEquiv R i).toRingEquiv.toRingHom

theorem laurentModuleAt_smul (i : Fin 2) (p : R[T;T⁻¹]) (x : Γ(M, U)) :
    letI := laurentModuleAt R M i
    p • x = torusCoordinateAlgEquiv R i p • x := by rfl

/-- The Laurent action in chart `i` is restriction of the action of regular
functions on the torus. -/
theorem isScalarTower_laurentModuleAt_sections (i : Fin 2) :
    letI := laurentModuleAt R M i
    letI := (torusCoordinateAlgEquiv R i).toRingEquiv.toRingHom.toAlgebra
    IsScalarTower R[T;T⁻¹] Γ(P, U) Γ(M, U) := by
  let := (torusCoordinateAlgEquiv R i).toRingEquiv.toRingHom.toAlgebra
  exact IsScalarTower.of_compHom R[T;T⁻¹] Γ(P, U) Γ(M, U)

/-- Laurent linearity in either coordinate implies linearity over
regular functions on the torus. -/
theorem map_smul_of_laurentLinear (N : (projectiveLine R).Modules) (i : Fin 2) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt R N i
    ∀ (g : Γ(M, U) →ₗ[R[T;T⁻¹]] Γ(N, U)) (c : Γ(P, U)) (x : Γ(M, U)),
      g (c • x) = c • g x := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  intro g c x
  obtain ⟨p, rfl⟩ := (torusCoordinateAlgEquiv R i).surjective c
  rw [← laurentModuleAt_smul R M i, ← laurentModuleAt_smul R N i, g.map_smul]

/-- A linear map on the overlap respects Laurent scalars in either chart. -/
theorem compatibleSMul_laurentModuleAt (N : (projectiveLine R).Modules) (i : Fin 2) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt R N i
    LinearMap.CompatibleSMul Γ(M, U) Γ(N, U) R[T;T⁻¹] Γ(P, U) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  exact LinearMap.CompatibleSMul.of_compHom
    (σ := (torusCoordinateAlgEquiv R i).toRingEquiv.toRingHom)
    (laurentModuleAt_smul R M i) (laurentModuleAt_smul R N i)

open scoped Polynomial in
/-- Polynomial scalars on the overlap in the coordinate of chart `i`. -/
@[instance_reducible] def torusPolynomialModuleAt (i : Fin 2) : Module R[X] Γ(M, U) :=
  letI := laurentModuleAt R M i
  Module.compHom _ (algebraMap R[X] R[T;T⁻¹])

open scoped Polynomial in
theorem isScalarTower_torusPolynomialModuleAt (i : Fin 2) :
    letI := laurentModuleAt R M i
    letI := torusPolynomialModuleAt R M i
    IsScalarTower R[X] R[T;T⁻¹] Γ(M, U) := by
  let := laurentModuleAt R M i
  exact IsScalarTower.of_compHom R[X] R[T;T⁻¹] Γ(M, U)

open scoped Polynomial in
theorem torusPolynomialModuleAt_smul (i : Fin 2) (p : R[X]) (x : Γ(M, U)) :
    letI := torusPolynomialModuleAt R M i
    p • x = torusCoordinateAlgEquiv R i (Polynomial.toLaurent p) • x := by
  let := laurentModuleAt R M i
  exact laurentModuleAt_smul R M i _ x

namespace TorusAtZero

/-- Opt into the Laurent action in the coordinate at zero. -/
scoped instance moduleAtZero (N : (projectiveLine R).Modules) : Module R[T;T⁻¹] Γ(N, U) :=
  laurentModuleAt R N 0

end TorusAtZero

/-- Laurent multiplication extends the structural action of the base. -/
theorem isScalarTower_laurentModule (i : Fin 2 := 0) :
    letI := laurentModuleAt R M i
    letI := sectionsBaseModule R M U
    IsScalarTower R R[T;T⁻¹] Γ(M, U) := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_sectionsBaseModule R M U
  exact (torusCoordinateAlgEquiv R i).toAlgHom.isScalarTower_compHom (M := Γ(M, U))

namespace TorusAtZero

attribute [local instance] sectionsBaseModule in
/-- In the coordinate at zero the Laurent action extends the structural base action. -/
scoped instance isScalarTowerAtZero (N : (projectiveLine R).Modules) :
    IsScalarTower R R[T;T⁻¹] Γ(N, U) := isScalarTower_laurentModule R N 0

end TorusAtZero

/-- In particular, monomials act by powers of the transition unit. -/
theorem laurentModule_T_smul (n : ℤ) (x : Γ(M, U)) :
    letI := laurentModuleAt R M 0
    (T n : R[T;T⁻¹]) • x = (affineCoordinateUnit R (V := U) inf_le_left inf_le_right ^ n) • x := by
  let := laurentModuleAt R M 0
  rw [laurentModuleAt_smul R M 0, torusCoordinateAlgEquiv_zero_T, Units.smul_def]

/-- Finite projectivity on the torus suffices in either Laurent coordinate. -/
theorem finite_projective_laurentModuleAt (i : Fin 2)
    [Module.Finite Γ(P, U) Γ(M, U)] [Module.Projective Γ(P, U) Γ(M, U)] :
    letI := laurentModuleAt R M i
    Module.Finite R[T;T⁻¹] Γ(M, U) ∧ Module.Projective R[T;T⁻¹] Γ(M, U) :=
  Module.finite_projective_compHom (torusCoordinateAlgEquiv R i).toRingEquiv Γ(M, U)

/-- A bundle gives a finite projective module over the Laurent ring of the base. -/
theorem finite_projective_laurentModule (h : isFiniteLocallyFree P M)
    (i : Fin 2 := 0) :
    letI := laurentModuleAt R M i
    Module.Finite R[T;T⁻¹] Γ(M, U) ∧ Module.Projective R[T;T⁻¹] Γ(M, U) := by
  have := h.2
  obtain ⟨hf, hp⟩ := (M.isFiniteLocallyFree_iff_forall_isAffineOpen.mp h) _
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
  exact finite_projective_laurentModuleAt R M i

variable (i : Fin 2)

/-- A polynomial in the chart parameter acts by restriction of that same polynomial. -/
theorem torusCoordinateAlgEquiv_smul_restrict (p : Polynomial R) (x : Γ(M, D(i))) :
    torusCoordinateAlgEquiv R i (Polynomial.toLaurent p) •
      M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op x =
    M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op
      (affineCoordinateAlgEquiv R i p • x) := by
  rw [← restrict_affineCoordinateAlgEquiv, map_smul]

/-- Both chart images are closed under polynomials in their own parameter. -/
theorem mapsTo_smul_chartRange (p : Polynomial R) :
    Set.MapsTo (fun x : Γ(M, U) ↦ torusCoordinateAlgEquiv R i (Polynomial.toLaurent p) • x)
      (chartRange R M i) (chartRange R M i) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (torusCoordinateAlgEquiv_smul_restrict R M i p x).symm⟩

/-- Every Laurent section has a bounded pole on each chart. -/
theorem exists_T_smul_mem_chartRange [M.IsQuasicoherent] (x : Γ(M, U)) :
    ∃ n : ℕ, torusCoordinateAlgEquiv R i (T n) • x ∈ chartRange R M i := by
  obtain ⟨n, y, he⟩ := M.exists_pow_smul_eq_map (isAffineOpen_basicOpen_coord R i)
    (affineCoordinate R i) (by rw [basicOpen_affineCoordinate, Proj.basicOpen_mul])
    (inf_basicOpen_coord_le R i) x
  refine ⟨n, y, ?_⟩
  rw [← Polynomial.toLaurent_X_pow, ← restrict_affineCoordinateAlgEquiv, map_pow,
    affineCoordinateAlgEquiv_X, map_pow]
  exact he.symm

open Filter in
/-- Uniformly clear the poles of a linear map on the whole chart lattice.
At infinity the parameter here is the inverse Laurent coordinate. -/
theorem eventually_mapsTo_chartRange {N : (projectiveLine R).Modules}
    [M.IsQuasicoherent] [Module.Finite Γ(P, D(i)) Γ(N, D(i))]
    (g : Γ(N, U) →ₗ[Γ(P, U)] Γ(M, U)) :
    ∀ᶠ n : ℕ in atTop, Set.MapsTo (fun x ↦ torusCoordinateAlgEquiv R i (T n) • g x)
      (chartRange R N i) (chartRange R M i) := by
  have hU := isAffineOpen_basicOpen_coord R i
  have he := M.eventually_mapsTo_range_basicOpen hU.isCompact hU.isQuasiSeparated
    (affineCoordinate R i) (inf_basicOpen_coord_le R i)
    (by rw [basicOpen_affineCoordinate, Proj.basicOpen_mul]) g
  filter_upwards [he] with n hn
  simpa only [← Polynomial.toLaurent_X_pow, ← restrict_affineCoordinateAlgEquiv, map_pow,
    affineCoordinateAlgEquiv_X] using hn

end TauCeti.AlgebraicGeometry.projectiveLine
