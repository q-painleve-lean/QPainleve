/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing
public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.PrincipalParts.Rank
import TauCeti.AlgebraicGeometry.Cohomology.Affine

/-!
# Cohomology of a bundle glued from polynomial lattices

The same Laurent section can be tested independently for extension to
the two polynomial charts. A block of quotient maps describes each
test. Once both blocks are separately onto, the obstruction to solving
all the conditions at once is precisely first cohomology.
-/

public noncomputable section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

namespace PolynomialLattices

variable {R} {M : Type u} [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M]
    [IsScalarTower R R[T;T⁻¹] M] (L : PolynomialLattices R M)

local notation "E" => ObjectProperty.FullSubcategory.obj (bundle L)

/-- Testing chart membership on Laurent sections is the same as
testing membership in the image of the corresponding restriction. -/
theorem mem_chart_iff_mem_range (j : Fin 2) (x : M) :
    x ∈ L.chart j ↔ L.gluedBaseEquiv.symm x ∈ range
      (sectionsRestrictionLinear E (homOfLE (inf_basicOpen_coord_le R j))) := by
  rw [← SetLike.mem_coe, ← L.gluedLaurentEquiv_image_chartRange, gluedBaseEquiv_symm_apply,
    LinearMap.mem_range]
  simp only [sectionsRestrictionLinear_apply]
  exact Set.mem_image_iff_of_inverse L.gluedLaurentEquiv.symm_apply_apply
    L.gluedLaurentEquiv.apply_symm_apply

variable {ι : Type*} (A : ι → Submodule R M) (p : ι → Prop)
    (hu : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart 0)
    (hv : ∀ x, (∀ i, ¬p i → x ∈ A i) ↔ x ∈ L.chart 1)

local notation "a" => fun i ↦ Submodule.mkQ (A i)
local notation "Δ" => LinearMap.pi a
local notation "hU" => basicOpen_coord_sup_eq_top R
local notation "e" => LinearEquiv.symm (gluedBaseEquiv L)

include hu in
private theorem zero_test (x : M) :
    (∀ i, p i → (A i).mkQ x = 0) ↔ e x ∈ range
      (sectionsRestrictionLinear E (homOfLE (inf_le_left : U ≤ D(0)))) := by
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using
    (hu x).trans (L.mem_chart_iff_mem_range 0 x)

include hv in
private theorem one_test (x : M) :
    (∀ i, ¬p i → (A i).mkQ x = 0) ↔ e x ∈ range
      (sectionsRestrictionLinear E (homOfLE (inf_le_right : U ≤ D(1)))) := by
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using
    (hv x).trans (L.mem_chart_iff_mem_range 1 x)

local notation "h₀" => zero_test L A p hu
local notation "h₁" => one_test L A p hv
local notation "hinj" => injective_restrict_top_torus R
  (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R
    (ObjectProperty.FullSubcategory.property (bundle L)))

/-- Global sections are the common kernel without any approximation hypothesis. -/
def cohomologyZeroEquivKer : Cohomology E 0 ≃ₗ[R] ker Δ :=
  cohomologyZeroEquivKerPi hU e a p h₀ h₁ hinj

@[simp] theorem cohomologyZeroEquivKer_apply (x : Cohomology E 0) :
    (L.cohomologyZeroEquivKer A p hu hv x).val =
      L.gluedLaurentEquiv ((E).presheaf.map (U).leTop.op (cohomologyZeroEquiv E x)) := by
  rw [cohomologyZeroEquivKer, cohomologyZeroEquivKerPi_apply]
  exact L.gluedBaseEquiv_apply _

@[simp] theorem cohomologyZeroEquivKer_symm_apply (w : ker Δ) :
    (E).presheaf.map (U).leTop.op (cohomologyZeroEquiv E
      ((L.cohomologyZeroEquivKer A p hu hv).symm w)) = L.gluedLaurentEquiv.symm w.val := by
  rw [cohomologyZeroEquivKer, cohomologyZeroEquivKerPi_symm_apply, gluedBaseEquiv_symm_apply]

omit [Module R M] [IsScalarTower R R[T;T⁻¹] M] in
private theorem boundary_surjective :
    Surjective (mayerVietorisBoundaryLinear E D(0) D(1) hU) := by
  have := L.bundle.property.2
  exact mayerVietorisBoundaryLinear_surjective E _ _ hU
    (subsingleton_cohomologyOn_succ_of_isAffineOpen E (isAffineOpen_basicOpen_coord R 0) 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen E (isAffineOpen_basicOpen_coord R 1) 0)

variable (su : Surjective (LinearMap.pi fun i : Subtype p ↦ (A i.val).mkQ))
    (sv : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (A i.val).mkQ))

/-- The obstruction to simultaneous approximation is first cohomology. -/
def cokernelEquivCohomologyOne :
    ((∀ i, M ⧸ A i) ⧸ range Δ) ≃ₗ[R] Cohomology E 1 :=
  cokernelPiEquivCohomologyOne hU e a p h₀ h₁ L.boundary_surjective su sv

theorem cokernelEquivCohomologyOne_mk (w z : M) (y : ∀ i, M ⧸ A i)
    (hw : ∀ i, p i → (A i).mkQ w = y i) (hz : ∀ i, ¬p i → (A i).mkQ z = y i) :
    L.cokernelEquivCohomologyOne A p hu hv su sv (Submodule.Quotient.mk y) =
      mayerVietorisBoundaryLinear E D(0) D(1) hU (L.gluedLaurentEquiv.symm (z - w)) := by
  rw [cokernelEquivCohomologyOne, cokernelPiEquivCohomologyOne_mk hU e a p h₀ h₁
    L.boundary_surjective su sv w z y hw hz, gluedBaseEquiv_symm_apply]

@[simp] theorem cokernelEquivCohomologyOne_symm_boundary (s : Γ(E, U)) :
    (L.cokernelEquivCohomologyOne A p hu hv su sv).symm
      (mayerVietorisBoundaryLinear E D(0) D(1) hU s) =
        toCokernelPi a p (L.gluedLaurentEquiv s) := by
  rw [cokernelEquivCohomologyOne, cokernelPiEquivCohomologyOne_symm_boundary,
    LinearEquiv.symm_symm, gluedBaseEquiv_apply]

include hu hv su sv in
/-- The diagonal realizes arbitrary data exactly when first cohomology vanishes. -/
theorem surjective_iff_subsingleton_cohomologyOne :
    Surjective Δ ↔ Subsingleton (Cohomology E 1) := by
  rw [surjective_pi_iff_cohomologyOne hU e a p h₀ h₁ L.boundary_surjective,
    and_iff_right su, and_iff_right sv]

include hu hv su sv in
/-- Fixed diagonal rank amounts to vanishing in degree one and a finite
projective module of global sections of the specified rank. -/
theorem hasDiagonalRank_iff (r : ℕ) :
    Submodule.HasDiagonalRank A r ↔ Subsingleton (Cohomology E 1) ∧
      Module.Finite R (Cohomology E 0) ∧ Module.Projective R (Cohomology E 0) ∧
        ∀ q : PrimeSpectrum R, Module.rankAtStalk (Cohomology E 0) q = r := by
  rw [hasDiagonalRank_iff_cohomology hU e A p
    (fun x ↦ (hu x).trans (L.mem_chart_iff_mem_range 0 x))
    (fun x ↦ (hv x).trans (L.mem_chart_iff_mem_range 1 x)) hinj L.boundary_surjective,
    and_iff_right su, and_iff_right sv]

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine
