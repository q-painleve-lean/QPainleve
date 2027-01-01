/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Polynomial
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Maps
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Cokernel
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.PrincipalParts.Map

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

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module R[T;T⁻¹] M]
    (L K : PolynomialLattices R M)
    {ι : Type*} {A B : ι → Submodule R M} (hAB : A ≤ B) {p : ι → Prop}
    {hu : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart 0}
    {hv : ∀ x, (∀ i, ¬p i → x ∈ A i) ↔ x ∈ L.chart 1}
    {hu' : ∀ x, (∀ i, p i → x ∈ B i) ↔ x ∈ K.chart 0}
    {hv' : ∀ x, (∀ i, ¬p i → x ∈ B i) ↔ x ∈ K.chart 1}

variable (hu hv hu' hv') in
include hAB hu hv hu' hv' in
/-- Relaxing every condition enlarges the lattices on both charts. -/
theorem mapsTo_id_chart_of_le (i : Fin 2) :
    Set.MapsTo (LinearMap.id : M →ₗ[R[T;T⁻¹]] M) (L.chart i : Set M) (K.chart i : Set M) := by
  intro x hx
  fin_cases i
  · exact (hu' x).mp fun j hj ↦ hAB j ((hu x).mpr hx j hj)
  · exact (hv' x).mp fun j hj ↦ hAB j ((hv x).mpr hx j hj)

end

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M]
    [IsScalarTower R R[T;T⁻¹] M] (L K : PolynomialLattices R M)
    {ι : Type*} {A B : ι → Submodule R M} (hAB : A ≤ B) {p : ι → Prop}
    {hu : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart 0}
    {hv : ∀ x, (∀ i, ¬p i → x ∈ A i) ↔ x ∈ L.chart 1}
    {hu' : ∀ x, (∀ i, p i → x ∈ B i) ↔ x ∈ K.chart 0}
    {hv' : ∀ x, (∀ i, ¬p i → x ∈ B i) ↔ x ∈ K.chart 1}

local notation "E(" D ")" => ObjectProperty.FullSubcategory.obj (bundle D)
local notation "φ" => glueMap L K LinearMap.id (mapsTo_id_chart_of_le L K hAB hu hv hu' hv')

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

local notation "hU" => basicOpen_coord_sup_eq_top R
local notation "bd(" D ")" => @projectiveLine.mayerVietorisBoundaryLinear_surjective R _ E(D)
  (isQuasicoherent_of_isFiniteLocallyFree E(D) (ObjectProperty.FullSubcategory.property (bundle D)))
local notation "j(" D "," F "," u₀ "," u₁ ")" =>
  cohomologyOneToCokernelPi hU (LinearEquiv.symm (gluedBaseEquiv D))
    (fun i ↦ Submodule.mkQ (F i)) p (forall_mkQ_eq_zero_iff_mem_range_zero D F p u₀)
    (forall_mkQ_eq_zero_iff_mem_range_one D F p u₁) bd(D)

/-- Projection of obstructions commutes with the map on first cohomology
even when the two blocks do not admit arbitrary lifts. -/
theorem cohomologyOneToCokernelPi_glueMap_id (s : Cohomology E(L) 1) :
    j(K,B,hu',hv') (cohomologyMap φ 1 s) = cokernelPiMap hAB (j(L,A,hu,hv) s) := by
  rw [cokernelPiMap_def, ← coe_cohomologyMapBaseLinear R (projectiveLine R) φ 1]
  symm
  refine cohomologyOneToCokernelPi_naturality _ _ _ _ _ _ _ φ _root_.id ?_ _
    (fun i ↦ factor (hAB i)) (fun i w ↦ factor_mk (hAB i) w) _ _ _ _ s
  intro w
  apply K.gluedLaurentEquiv.injective
  rw [gluedLaurentEquiv_glueMap_app, gluedBaseEquiv_symm_apply, gluedBaseEquiv_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearMap.id_apply, id_eq]

variable {su : Surjective (LinearMap.pi fun i : Subtype p ↦ (A i.val).mkQ)}
    {sv : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (A i.val).mkQ)}

/-- On first cohomology a chart inclusion projects each principal part. -/
theorem cokernelEquivCohomologyOne_symm_glueMap_id (s : Cohomology E(L) 1) :
    (K.cokernelEquivCohomologyOne B p hu' hv'
      (Subquotient.surjective_pi_mkQ_of_le _ _ (fun i ↦ hAB i.val) su)
      (Subquotient.surjective_pi_mkQ_of_le _ _ (fun i ↦ hAB i.val) sv)).symm
        (cohomologyMap φ 1 s) =
      cokernelPiMap hAB ((L.cokernelEquivCohomologyOne A p hu hv su sv).symm s) := by
  rw [cokernelEquivCohomologyOne_symm_apply, cokernelEquivCohomologyOne_symm_apply]
  exact L.cohomologyOneToCokernelPi_glueMap_id K hAB (hu := hu) (hv := hv)
    (hu' := hu') (hv' := hv') s

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
