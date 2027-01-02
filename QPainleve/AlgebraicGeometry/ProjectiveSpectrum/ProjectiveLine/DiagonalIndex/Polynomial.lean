/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.PrincipalParts.Rank
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.Basic
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic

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

local notation "hU" => basicOpen_coord_sup_eq_top R

section

variable {ι : Type*} (A : ι → Submodule R M) (p : ι → Prop)
    (hu : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart 0)
    (hv : ∀ x, (∀ i, ¬p i → x ∈ A i) ↔ x ∈ L.chart 1)

local notation "a" => fun i ↦ Submodule.mkQ (A i)
local notation "Δ" => LinearMap.pi a
local notation "e" => LinearEquiv.symm (gluedBaseEquiv L)

include hu in
theorem forall_mkQ_eq_zero_iff_mem_range_zero (x : M) :
    (∀ i, p i → (A i).mkQ x = 0) ↔ e x ∈ range
      (sectionsRestrictionLinear E (homOfLE (inf_le_left : U ≤ D(0)))) := by
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using
    (hu x).trans (L.mem_chart_iff_mem_range 0 x)

include hv in
theorem forall_mkQ_eq_zero_iff_mem_range_one (x : M) :
    (∀ i, ¬p i → (A i).mkQ x = 0) ↔ e x ∈ range
      (sectionsRestrictionLinear E (homOfLE (inf_le_right : U ≤ D(1)))) := by
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using
    (hv x).trans (L.mem_chart_iff_mem_range 1 x)

local notation "h₀" => forall_mkQ_eq_zero_iff_mem_range_zero L A p hu
local notation "h₁" => forall_mkQ_eq_zero_iff_mem_range_one L A p hv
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

local notation "hδ" => @projectiveLine.mayerVietorisBoundaryLinear_surjective R _ E
  (isQuasicoherent_of_isFiniteLocallyFree E (ObjectProperty.FullSubcategory.property (bundle L)))

variable (su : Surjective (LinearMap.pi fun i : Subtype p ↦ (A i.val).mkQ))
    (sv : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (A i.val).mkQ))

/-- The obstruction to simultaneous approximation is first cohomology. -/
def cokernelEquivCohomologyOne :
    ((∀ i, M ⧸ A i) ⧸ range Δ) ≃ₗ[R] Cohomology E 1 :=
  cokernelPiEquivCohomologyOne hU e a p h₀ h₁ hδ su sv

theorem cokernelEquivCohomologyOne_mk (w z : M) (y : ∀ i, M ⧸ A i)
    (hw : ∀ i, p i → (A i).mkQ w = y i) (hz : ∀ i, ¬p i → (A i).mkQ z = y i) :
    L.cokernelEquivCohomologyOne A p hu hv su sv (Submodule.Quotient.mk y) =
      mayerVietorisBoundaryLinear E D(0) D(1) hU (L.gluedLaurentEquiv.symm (z - w)) := by
  rw [cokernelEquivCohomologyOne, cokernelPiEquivCohomologyOne_mk hU e a p h₀ h₁
    hδ su sv w z y hw hz, gluedBaseEquiv_symm_apply]

theorem cokernelEquivCohomologyOne_symm_apply (s : Cohomology E 1) :
    (L.cokernelEquivCohomologyOne A p hu hv su sv).symm s =
      cohomologyOneToCokernelPi hU e a p h₀ h₁ hδ s := by
  rw [cokernelEquivCohomologyOne, cokernelPiEquivCohomologyOne_symm_apply]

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
  rw [surjective_pi_iff_cohomologyOne hU e a p h₀ h₁ hδ,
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
    (fun x ↦ (hv x).trans (L.mem_chart_iff_mem_range 1 x)) hinj hδ,
    and_iff_right su, and_iff_right sv]

end

open Submodule

variable {ι : Type*} (F : ι → ℤ → Submodule R M) (c : ι → ℤ) (p : ι → Prop)
    (hu : ∀ x, (∀ i, p i → x ∈ F i (c i)) ↔ x ∈ L.chart 0)
    (hv : ∀ x, (∀ i, ¬p i → x ∈ F i (c i)) ↔ x ∈ L.chart 1)

local notation "A" => fun i ↦ F i (c i)

/-- When the chart conditions are given by a cut, global sections form
the intersection of its steps. No surjectivity is needed. -/
def cohomologyZeroEquivIntersectionStep :
    Cohomology E 0 ≃ₗ[R] intersectionStep F c :=
  L.cohomologyZeroEquivKer A p hu hv ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [← filtrationDiagonal_def F, ker_filtrationDiagonal])

theorem cohomologyZeroEquivIntersectionStep_def :
    L.cohomologyZeroEquivIntersectionStep F c p hu hv =
      L.cohomologyZeroEquivKer A p hu hv ≪≫ₗ
        LinearEquiv.ofEq _ _ (by rw [← filtrationDiagonal_def F, ker_filtrationDiagonal]) := by rfl

@[simp] theorem cohomologyZeroEquivIntersectionStep_apply (s : Cohomology E 0) :
    (L.cohomologyZeroEquivIntersectionStep F c p hu hv s).val =
      L.gluedLaurentEquiv ((E).presheaf.map (U).leTop.op (cohomologyZeroEquiv E s)) :=
  L.cohomologyZeroEquivKer_apply A p hu hv s

@[simp] theorem cohomologyZeroEquivIntersectionStep_symm_apply (w : intersectionStep F c) :
    (E).presheaf.map (U).leTop.op (cohomologyZeroEquiv E
      ((L.cohomologyZeroEquivIntersectionStep F c p hu hv).symm w)) =
        L.gluedLaurentEquiv.symm w.val := by
  rw [LinearEquiv.eq_symm_apply, ← cohomologyZeroEquivIntersectionStep_apply L F c p hu hv,
    LinearEquiv.apply_symm_apply]

variable (su : Surjective (LinearMap.pi fun i : Subtype p ↦ (F i (c i)).mkQ))
    (sv : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (F i (c i)).mkQ))

/-- When the chart conditions are given by a cut, the cokernel of the
filtration diagonal is first cohomology. -/
def cokernelFiltrationDiagonalEquivCohomologyOne :
    ((∀ i, M ⧸ F i (c i)) ⧸ range (filtrationDiagonal F c)) ≃ₗ[R] Cohomology E 1 :=
  Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (filtrationDiagonal_def F c)) ≪≫ₗ
    L.cokernelEquivCohomologyOne A p hu hv su sv

theorem cokernelFiltrationDiagonalEquivCohomologyOne_def :
    L.cokernelFiltrationDiagonalEquivCohomologyOne F c p hu hv su sv =
      Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (filtrationDiagonal_def F c)) ≪≫ₗ
        L.cokernelEquivCohomologyOne A p hu hv su sv := by rfl

theorem cokernelFiltrationDiagonalEquivCohomologyOne_mk (w z : M) (y : ∀ i, M ⧸ F i (c i))
    (hw : ∀ i, p i → (F i (c i)).mkQ w = y i) (hz : ∀ i, ¬p i → (F i (c i)).mkQ z = y i) :
    L.cokernelFiltrationDiagonalEquivCohomologyOne F c p hu hv su sv (Submodule.Quotient.mk y) =
      mayerVietorisBoundaryLinear E D(0) D(1) hU (L.gluedLaurentEquiv.symm (z - w)) := by
  rw [cokernelFiltrationDiagonalEquivCohomologyOne_def, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk]
  exact L.cokernelEquivCohomologyOne_mk A p hu hv su sv w z y hw hz

@[simp] theorem cokernelFiltrationDiagonalEquivCohomologyOne_symm_boundary
    [DecidablePred p] (s : Γ(E, U)) :
    (L.cokernelFiltrationDiagonalEquivCohomologyOne F c p hu hv su sv).symm
      (mayerVietorisBoundaryLinear E D(0) D(1) hU s) =
        Submodule.Quotient.mk (fun i ↦
          if p i then 0 else (F i (c i)).mkQ (L.gluedLaurentEquiv s)) := by
  rw [cokernelFiltrationDiagonalEquivCohomologyOne_def, LinearEquiv.symm_trans_apply,
    cokernelEquivCohomologyOne_symm_boundary, toCokernelPi_apply,
    LinearEquiv.symm_apply_eq, Submodule.quotEquivOfEq_mk]

include hu hv su sv in
/-- The filtration diagonal is surjective exactly when first cohomology vanishes. -/
theorem surjective_filtrationDiagonal_iff_subsingleton_cohomologyOne :
    Surjective (filtrationDiagonal F c) ↔ Subsingleton (Cohomology E 1) := by
  rw [filtrationDiagonal_def]
  exact L.surjective_iff_subsingleton_cohomologyOne A p hu hv su sv

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine
