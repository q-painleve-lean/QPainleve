/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Coordinates
import QPainleve.AlgebraicGeometry.Modules.Restriction.BasicOpen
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

/-- Use the Laurent coordinate at zero for scalars on the torus. This module structure
is opt-in, so changing coordinates does not change instance search for sections. -/
abbrev laurentModule : Module R[T;T⁻¹] Γ(M, U) :=
  laurentModuleAt R M 0

attribute [local instance] laurentModule

theorem laurentModule_smul (p : R[T;T⁻¹]) (x : Γ(M, U)) :
    p • x = torusCoordinateAlgEquiv R 0 p • x :=
  laurentModuleAt_smul R M 0 p x

/-- Laurent multiplication extends the structural action of the base. -/
theorem isScalarTower_laurentModule (i : Fin 2 := 0) :
    letI := laurentModuleAt R M i
    letI := sectionsBaseModule R M U
    IsScalarTower R R[T;T⁻¹] Γ(M, U) := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_sectionsBaseModule R M U
  exact (torusCoordinateAlgEquiv R i).toAlgHom.isScalarTower_compHom (M := Γ(M, U))

/-- In particular, monomials act by powers of the transition unit. -/
theorem laurentModule_T_smul (n : ℤ) (x : Γ(M, U)) :
    (T n : R[T;T⁻¹]) • x = (affineCoordinateUnit R (V := U) inf_le_left inf_le_right ^ n) • x := by
  rw [laurentModule_smul, torusCoordinateAlgEquiv_zero_T, Units.smul_def]

/-- A bundle gives a finite projective module over the Laurent ring of the base. -/
theorem finite_projective_laurentModule (h : isFiniteLocallyFree P M)
    (i : Fin 2 := 0) :
    letI := laurentModuleAt R M i
    Module.Finite R[T;T⁻¹] Γ(M, U) ∧ Module.Projective R[T;T⁻¹] Γ(M, U) := by
  let := laurentModuleAt R M i
  let a := (torusCoordinateAlgEquiv R i).toRingEquiv
  have := RingHomInvPair.of_ringEquiv a
  have := RingHomInvPair.of_ringEquiv_symm a
  let e : Γ(M, U) ≃ₛₗ[(↑a : R[T;T⁻¹] →+* Γ(P, U))] Γ(M, U) :=
    { Equiv.refl _ with
      map_add' := fun _ _ ↦ rfl
      map_smul' := laurentModuleAt_smul R M i }
  have := h.2
  obtain ⟨hf, hp⟩ := (M.isFiniteLocallyFree_iff_forall_isAffineOpen.mp h) _
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
  exact ⟨Module.Finite.compHom_of_surjective a.toRingHom a.surjective,
    Module.Projective.of_equiv e.symm⟩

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
