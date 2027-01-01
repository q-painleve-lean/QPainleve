/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Polynomial
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Maps
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Cokernel

/-!
# Cohomology transitions for glued polynomial lattices

When each bound is enlarged, the identity on the common Laurent module
induces inclusion of the simultaneous kernels and projection of the
principal-part obstructions. Neither the family nor the partition needs
to be finite.
-/

public section

open CategoryTheory Function LinearMap Submodule LaurentPolynomial
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M]
    [IsScalarTower R R[T;T⁻¹] M] (L K : PolynomialLattices R M)
    {ι : Type*} {A B : ι → Submodule R M} (hAB : A ≤ B) {p : ι → Prop}
    {hu : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart 0}
    {hv : ∀ x, (∀ i, ¬p i → x ∈ A i) ↔ x ∈ L.chart 1}
    {hu' : ∀ x, (∀ i, p i → x ∈ B i) ↔ x ∈ K.chart 0}
    {hv' : ∀ x, (∀ i, ¬p i → x ∈ B i) ↔ x ∈ K.chart 1}
    {hLK : ∀ i, Set.MapsTo (LinearMap.id : M →ₗ[R[T;T⁻¹]] M) (L.chart i : Set M)
      (K.chart i : Set M)}

local notation "E(" D ")" => ObjectProperty.FullSubcategory.obj (bundle D)
local notation "φ" => glueMap L K LinearMap.id hLK

/-- On global sections a chart inclusion induces the inclusion of kernels. -/
theorem cohomologyZeroEquivKer_glueMap_id (s : Cohomology E(L) 0) :
    K.cohomologyZeroEquivKer B p hu' hv' (cohomologyMap φ 0 s) =
      inclusion (Subquotient.ker_pi_mkQ_le_of_le hAB)
        (L.cohomologyZeroEquivKer A p hu hv s) := by
  apply Subtype.ext
  rw [coe_inclusion, cohomologyZeroEquivKer_apply, cohomologyZeroEquivKer_apply,
    cohomologyZeroEquiv_cohomologyMap, ← Hom.naturality_apply,
    gluedLaurentEquiv_glueMap_app, LinearMap.id_apply]

attribute [local instance] Scheme.algebraOfOver

variable {su : Surjective (LinearMap.pi fun i : Subtype p ↦ (A i.val).mkQ)}
    {sv : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (A i.val).mkQ)}
    {su' : Surjective (LinearMap.pi fun i : Subtype p ↦ (B i.val).mkQ)}
    {sv' : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (B i.val).mkQ)}

/-- On first cohomology a chart inclusion projects each principal part. -/
theorem cokernelEquivCohomologyOne_symm_glueMap_id (s : Cohomology E(L) 1) :
    (K.cokernelEquivCohomologyOne B p hu' hv' su' sv').symm (cohomologyMap φ 1 s) =
      cokernelPiMap hAB ((L.cokernelEquivCohomologyOne A p hu hv su sv).symm s) := by
  classical
  have := L.bundle.property.2
  obtain ⟨z, rfl⟩ := projectiveLine.mayerVietorisBoundaryLinear_surjective R E(L) s
  rw [← coe_cohomologyMapLinear, mayerVietorisBoundaryLinear_naturality,
    cokernelEquivCohomologyOne_symm_boundary, cokernelEquivCohomologyOne_symm_boundary,
    gluedLaurentEquiv_glueMap_app, LinearMap.id_apply, toCokernelPi_apply, toCokernelPi_apply,
    cokernelPiMap_mk]
  congr 1
  funext i
  split <;> simp only [factor_mk, map_zero]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
