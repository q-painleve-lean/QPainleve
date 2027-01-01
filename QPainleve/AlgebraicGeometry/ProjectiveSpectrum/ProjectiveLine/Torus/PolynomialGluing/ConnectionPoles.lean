/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Linearization.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Twist
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Lattice

/-!
# Orders at the two ends of a linearized difference operator

Use a single Laurent module, that of the target of the semilinear map.
The two lattices to compare at each end are the chart of the target and
the image of the source chart. Reversing the inclusion tests the connection.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R[T;T⁻¹] M] [AddCommGroup N] [Module R[T;T⁻¹] N]
    (L : PolynomialLattices R M) (K : PolynomialLattices R N) {q : Rˣ}
    (f : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] N)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "E(" A ")" => ObjectProperty.FullSubcategory.obj (bundle A)
local notation "σL" => Functor.obj (pullback (Iso.hom (qShift R q))) E(L)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

local notation "X" => affineCoordinateUnit R (V := U) inf_le_left inf_le_right
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

private theorem mapsTo_T_smul_iff {S S' : Set Γ(E(K), U)} (n : ℤ) :
    Set.MapsTo (fun z ↦ X ^ n • z) S S' ↔
      Set.MapsTo (fun z ↦ (T n : R[T;T⁻¹]) • z)
        (K.gluedLaurentEquiv '' S) (K.gluedLaurentEquiv '' S') := by
  rw [Set.mapsTo_image_iff]
  simp only [Set.MapsTo, Function.comp_apply, ← K.gluedLaurentEquiv.map_smul,
    laurentModule_T_smul, K.gluedLaurentEquiv.injective.mem_set_image]

private theorem mapsTo_linearization_iff (i : Fin 2) (n : ℤ) :
    Set.MapsTo (fun z ↦ X ^ n • L.gluedLinearization K f z)
      (chartRange R σL i) (chartRange R E(K) i) ↔
      Set.MapsTo (fun z ↦ (T n : R[T;T⁻¹]) • z)
        (f '' (L.chart i : Set M)) (K.chart i : Set N) := by
  rw [← gluedLaurentEquiv_image_gluedLinearization_chartRange L K f,
    ← K.gluedLaurentEquiv_image_chartRange, ← mapsTo_T_smul_iff K, Set.mapsTo_image_iff]
  rfl

variable (hf : Function.Bijective f)

private theorem mapsTo_connection_iff (i : Fin 2) (n : ℤ) :
    Set.MapsTo (fun z ↦ X ^ n • L.gluedConnection K f hf z)
      (chartRange R E(K) i) (chartRange R σL i) ↔
      Set.MapsTo (fun z ↦ (T n : R[T;T⁻¹]) • z)
        (K.chart i : Set N) (f '' (L.chart i : Set M)) := by
  rw [← gluedLaurentEquiv_image_gluedLinearization_chartRange L K f,
    ← K.gluedLaurentEquiv_image_chartRange, ← mapsTo_T_smul_iff K]
  have he : L.gluedLinearization K f '' chartRange R σL i =
      L.gluedConnection K f hf ⁻¹' chartRange R σL i :=
    by simpa only [Set.image_congr' rfl (gluedConnection_symm_apply L K f hf)] using
      (L.gluedConnection K f hf).image_symm_eq_preimage (chartRange R σL i)
  simp only [he, Set.MapsTo, Set.mem_preimage, Units.smul_def, LinearEquiv.map_smul]

variable (r s : ℤ)

/-- The linearization has poles bounded by `r[0] + s[∞]` exactly when the
two image lattices land in the respective target lattices after clearing poles. -/
theorem existsUnique_appₗ_eq_gluedLinearization_comp_untwistOnTorus_iff :
    (∃! φ : σL ⊗ 𝒪(-r + -s) ⟶ E(K), φ.appₗ U =
      L.gluedLinearization K f ∘ₗ (untwistOnTorus R σL (-r) (-s)).toLinearMap) ↔
      Set.MapsTo (fun z ↦ (T r : R[T;T⁻¹]) • z) (f '' (L.chart 0 : Set M)) (K.chart 0) ∧
      Set.MapsTo (fun z ↦ (T (-s) : R[T;T⁻¹]) • z) (f '' (L.chart 1 : Set M)) (K.chart 1) := by
  have := L.bundle.property.2
  have := K.bundle.property.2
  have := isQuasicoherent_pullback (qShift R q).hom E(L)
  rw [existsUnique_appₗ_eq_comp_untwistOnTorus_iff R _ _ _
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R K.bundle.property),
    neg_neg, mapsTo_linearization_iff, mapsTo_linearization_iff]

/-- For the inverse linearization the two lattice roles are exchanged. In
particular, the monomials need no rescaling by powers of `q`. -/
theorem existsUnique_appₗ_eq_gluedConnection_comp_untwistOnTorus_iff :
    (∃! φ : E(K) ⊗ 𝒪(-r + -s) ⟶ σL, φ.appₗ U =
      (L.gluedConnection K f hf).toLinearMap ∘ₗ (untwistOnTorus R E(K) (-r) (-s)).toLinearMap) ↔
      Set.MapsTo (fun z ↦ (T r : R[T;T⁻¹]) • z) (K.chart 0) (f '' (L.chart 0 : Set M)) ∧
      Set.MapsTo (fun z ↦ (T (-s) : R[T;T⁻¹]) • z) (K.chart 1) (f '' (L.chart 1 : Set M)) := by
  have := L.bundle.property.2
  have := K.bundle.property.2
  have := isQuasicoherent_pullback (qShift R q).hom E(L)
  rw [existsUnique_appₗ_eq_comp_untwistOnTorus_iff R _ _ _
    (fun i ↦ injective_restrict_qShift R q E(L) i
      (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R L.bundle.property i)),
    neg_neg]
  exact and_congr (mapsTo_connection_iff L K f hf 0 r) (mapsTo_connection_iff L K f hf 1 (-s))

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
