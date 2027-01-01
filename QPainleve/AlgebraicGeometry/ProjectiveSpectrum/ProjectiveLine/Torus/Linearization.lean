/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Shift
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Extension

/-!
# Linearizing a semilinear map between glued polynomial lattices

The linearization goes from the pullback to the target. For an invertible
operator its inverse is the connection on the torus. Exact chart images give
an extension test for the linearization, even for different source and target
lattices in the same Laurent module.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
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
local notation "σ" => qShiftTorusSections R q E(L)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

/-- Linearization in the intrinsic coordinates of the glued bundles on the torus. -/
def gluedLinearization : Γ(σL, U) →ₗ[Γ(P, U)] Γ(E(K), U) :=
  qShiftTorusLinearization R q
    (K.gluedLaurentEquiv.symm.toLinearMap.comp (f.comp L.gluedLaurentEquiv.toLinearMap))

theorem gluedLinearization_qShiftTorusSections (z : Γ(E(L), U)) :
    L.gluedLinearization K f (σ z) = K.gluedLaurentEquiv.symm (f (L.gluedLaurentEquiv z)) :=
  qShiftTorusLinearization_apply R q _ z

@[simp] theorem gluedLaurentEquiv_gluedLinearization_qShiftTorusSections (z : Γ(E(L), U)) :
    K.gluedLaurentEquiv (L.gluedLinearization K f (σ z)) = f (L.gluedLaurentEquiv z) := by
  rw [gluedLinearization_qShiftTorusSections, LinearEquiv.apply_symm_apply]

theorem bijective_gluedLinearization_iff :
    Function.Bijective (L.gluedLinearization K f) ↔ Function.Bijective f := by
  rw [← (bijective_qShiftTorusSections R q E(L)).of_comp_iff,
    ← K.gluedLaurentEquiv.bijective.of_comp_iff']
  simp only [Function.comp_def, gluedLaurentEquiv_gluedLinearization_qShiftTorusSections]
  exact L.gluedLaurentEquiv.bijective.of_comp_iff f

/-- Under the Laurent comparison the image of each pullback chart is just the
image of the original polynomial lattice by the semilinear map. -/
theorem gluedLaurentEquiv_image_gluedLinearization_chartRange (i : Fin 2) :
    K.gluedLaurentEquiv '' (L.gluedLinearization K f '' chartRange R σL i) =
      f '' (L.chart i : Set M) := by
  rw [← qShiftTorusSections_image_chartRange, ← L.gluedLaurentEquiv_image_chartRange]
  simp only [Set.image_image, gluedLaurentEquiv_gluedLinearization_qShiftTorusSections]

/-- A linearization extends precisely when the original operator preserves
both lattices. -/
theorem existsUnique_appₗ_eq_gluedLinearization_iff :
    (∃! φ : σL ⟶ E(K), φ.appₗ U = L.gluedLinearization K f) ↔
      ∀ i, Set.MapsTo f (L.chart i : Set M) (K.chart i : Set N) := by
  have := L.bundle.property.2
  have := K.bundle.property.2
  have := isQuasicoherent_pullback (qShift R q).hom E(L)
  rw [existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R K.bundle.property)]
  apply forall_congr'
  intro i
  rw [Set.mapsTo_iff_image_subset, Set.mapsTo_iff_image_subset,
    ← Set.image_subset_image_iff K.gluedLaurentEquiv.injective,
    gluedLaurentEquiv_image_gluedLinearization_chartRange, gluedLaurentEquiv_image_chartRange]

variable (hf : Function.Bijective f)

/-- Inverting the linearization gives the connection on torus sections. -/
def gluedConnection : Γ(E(K), U) ≃ₗ[Γ(P, U)] Γ(σL, U) :=
  (LinearEquiv.ofBijective (L.gluedLinearization K f)
    ((L.bijective_gluedLinearization_iff K f).mpr hf)).symm

@[simp] theorem gluedConnection_symm_apply (z : Γ(σL, U)) :
    (L.gluedConnection K f hf).symm z = L.gluedLinearization K f z := by rfl

theorem gluedConnection_apply_eq_iff (z : Γ(E(K), U)) (w : Γ(E(L), U)) :
    L.gluedConnection K f hf z = σ w ↔
      K.gluedLaurentEquiv z = f (L.gluedLaurentEquiv w) := by
  rw [← LinearEquiv.eq_symm_apply, gluedConnection_symm_apply,
    gluedLinearization_qShiftTorusSections, LinearEquiv.eq_symm_apply]

@[simp] theorem gluedConnection_gluedLaurentEquiv_symm_apply (z : M) :
    L.gluedConnection K f hf (K.gluedLaurentEquiv.symm (f z)) =
      σ (L.gluedLaurentEquiv.symm z) := by
  rw [gluedConnection_apply_eq_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

include hf in
/-- For an invertible operator the extension is an isomorphism exactly
when the images are the entire target lattices. -/
theorem existsUnique_iso_appₗ_eq_gluedLinearization_iff :
    (∃! φ : σL ≅ E(K), φ.hom.appₗ U = L.gluedLinearization K f) ↔
      ∀ i, f '' (L.chart i : Set M) = (K.chart i : Set N) := by
  have := L.bundle.property.2
  have := K.bundle.property.2
  have := isQuasicoherent_pullback (qShift R q).hom E(L)
  rw [existsUnique_iso_appₗ_inf_eq_iff_bijOn_chartRange R
    (fun i ↦ injective_restrict_qShift R q E(L) i
      (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R L.bundle.property i))
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R K.bundle.property)]
  apply forall_congr'
  intro i
  rw [← gluedLaurentEquiv_image_gluedLinearization_chartRange L K f,
    ← K.gluedLaurentEquiv_image_chartRange, K.gluedLaurentEquiv.injective.image_injective.eq_iff]
  exact (L.gluedConnection K f hf).symm.toEquiv.image_eq_iff_bijOn.symm

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
