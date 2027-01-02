/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.BaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Polynomial
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite
import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic
import TauCeti.RingTheory.Flat.Pi

/-! # Principal parts of polynomial lattices after arbitrary base change -/

public noncomputable section

open CategoryTheory Function LinearMap Submodule TensorProduct LaurentPolynomial
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] (L : PolynomialLattices R M)
    (S : Type u) [CommRing S] [Algebra R S]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord S i)
local notation "U" => D(0) ⊓ D(1)
local notation "V" => Functor.obj (pullback (baseChangeProjection R S))
  (ObjectProperty.FullSubcategory.obj (bundle L))

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule Submodule.extendedGroup

/-- On the overlap, sections of the pullback are the scalar extension
of the Laurent module, without choosing coordinates on that extension. -/
def tensorEquivPullbackLaurent : S ⊗[R] M ≃ₗ[S] Γ(V, U) := by
  let := Module.compHom Γ(V, U) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(V, U)
  exact (L.isBaseChange_pullbackLaurent S).equiv

local notation "e" => tensorEquivPullbackLaurent L S

@[simp] theorem tensorEquivPullbackLaurent_tmul (s : S) (m : M) :
    e (s ⊗ₜ[R] m) = s • L.pullbackLaurent S m := by
  let := Module.compHom Γ(V, U) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(V, U)
  exact (L.isBaseChange_pullbackLaurent S).equiv_tmul s m

@[simp] theorem tensorEquivPullbackLaurent_symm_apply (m : M) :
    (e).symm (L.pullbackLaurent S m) = 1 ⊗ₜ[R] m := by
  rw [LinearEquiv.symm_apply_eq, tensorEquivPullbackLaurent_tmul, one_smul]

/-- Chart membership on the pullback uses the image of the tensor of
the original chart, even when the coefficient extension is not flat. -/
theorem mem_baseChange_baseChart_iff (j : Fin 2) (x : S ⊗[R] M) :
    x ∈ (L.baseChart j).baseChange S ↔ e x ∈ range
      (sectionsRestrictionLinear V (homOfLE (inf_basicOpen_coord_le S j))) := by
  let := Module.compHom Γ(V, U) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(V, U)
  simp only [LinearMap.mem_range, sectionsRestrictionLinear_apply]
  change _ ↔ e x ∈ chartRange S V j
  rw [chartRange_pullback_eq_span_pullbackLaurent, ← coe_baseChart,
    (L.isBaseChange_pullbackLaurent S).span_image_eq_map_baseChange]
  change _ ↔ e x ∈ Submodule.map (e).toLinearMap _
  rw [mem_map_equiv, LinearEquiv.symm_apply_apply]

variable {ι : Type*} (A : ι → Submodule R M) (p : ι → Prop)
    (hu : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart 0)
    (hv : ∀ x, (∀ i, ¬p i → x ∈ A i) ↔ x ∈ L.chart 1)
    (su : Surjective (LinearMap.pi fun i : Subtype p ↦ (A i.val).mkQ))
    (sv : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (A i.val).mkQ))

local notation "a" => fun i ↦ Submodule.mkQ (Submodule.baseChange S (A i))
local notation "Δ" => LinearMap.pi a

private theorem baseChart_eq_iInf (j : Fin 2)
    (hj : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart j) :
    L.baseChart j = ⨅ i : Subtype p, A i.val := by
  ext y
  simp only [mem_baseChart, mem_iInf, Subtype.forall, hj]

/-- A surjective presentation of one polynomial chart by principal parts
automatically has flat target. Purity comes from the polynomial lattice. -/
theorem flat_pi_quotient_of_chart (j : Fin 2)
    (hj : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart j)
    (hs : Surjective (LinearMap.pi fun i : Subtype p ↦ (A i.val).mkQ)) :
    Module.Flat R (∀ i : Subtype p, M ⧸ A i.val) := by
  have := L.finite_projective_laurent.2
  have : Module.Flat R M := Module.Flat.trans R R[T;T⁻¹] M
  have hi : (⨅ i : Subtype p, A i.val).subtype.IsPure := by
    rw [← L.baseChart_eq_iInf A p j hj, L.baseChart_eq_restrictScalars]
    exact L.isPure_chart_subtype j
  exact hi.flat_of_exact (exact_subtype_pi_mkQ _) hs

include hu hv su sv in
/-- The diagonal target is flat even if simultaneous approximation fails
across the two charts. No finiteness of the row set is needed here. -/
theorem flat_pi_quotient : Module.Flat R (∀ i, M ⧸ A i) := by
  classical
  have := L.flat_pi_quotient_of_chart A p 0 hu su
  have := L.flat_pi_quotient_of_chart A (fun i ↦ ¬p i) 1 hv sv
  exact Module.Flat.of_linearEquiv (LinearEquiv.piEquivPiSubtypeProd R p
    (fun i ↦ M ⧸ A i))

/-- The extension test by simultaneous principal parts survives any
scalar extension when the block of principal parts is onto. -/
theorem forall_mkQ_baseChange_eq_zero_iff_mem_range [Finite (Subtype p)] (j : Fin 2)
    (hj : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart j)
    (hs : Surjective (LinearMap.pi fun i : Subtype p ↦ (A i.val).mkQ)) (x : S ⊗[R] M) :
    (∀ i, p i → (a) i x = 0) ↔ e x ∈ range
      (sectionsRestrictionLinear V (homOfLE (inf_basicOpen_coord_le S j))) := by
  rw [← mem_baseChange_baseChart_iff, L.baseChart_eq_iInf A p j hj,
    baseChange_iInf_of_surjective_pi_mkQ S _ hs]
  simp only [mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_iInf, Subtype.forall]

variable [Finite ι]

local notation "hU" => basicOpen_coord_sup_eq_top S
local notation "h₀" => forall_mkQ_baseChange_eq_zero_iff_mem_range L S A p 0 hu su
local notation "h₁" => forall_mkQ_baseChange_eq_zero_iff_mem_range L S A (fun i ↦ ¬p i) 1 hv sv
local notation "fl" => isFiniteLocallyFree_pullback (baseChangeProjection R S)
  (ObjectProperty.FullSubcategory.property (bundle L))
local notation "hi" => injective_restrict_top_torus S
  (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree S fl)
local notation "hδ" => @projectiveLine.mayerVietorisBoundaryLinear_surjective S _ V
  (isQuasicoherent_of_isFiniteLocallyFree V fl)
local notation "s₀" => surjective_pi_mkQ_baseChange S (fun i : Subtype p ↦ A i.val) su
local notation "s₁" => surjective_pi_mkQ_baseChange S (fun i : {i // ¬p i} ↦ A i.val) sv

/-- Global sections of the pullback are the kernel of the diagonal
formed from the images of the rows after extension of scalars. -/
def cohomologyZeroPullbackEquivKer :
    Cohomology V 0 ≃ₗ[S] ker Δ :=
  cohomologyZeroEquivKerPi (M := V) hU e a p h₀ h₁ hi

@[simp] theorem cohomologyZeroPullbackEquivKer_apply (y : Cohomology V 0) :
    (L.cohomologyZeroPullbackEquivKer S A p hu hv su sv y).val =
      (e).symm ((V).presheaf.map (U).leTop.op (cohomologyZeroEquiv V y)) :=
  cohomologyZeroEquivKerPi_apply hU e a p h₀ h₁ hi y

@[simp] theorem cohomologyZeroPullbackEquivKer_symm_apply (w : ker Δ) :
    (V).presheaf.map (U).leTop.op (cohomologyZeroEquiv V
      ((L.cohomologyZeroPullbackEquivKer S A p hu hv su sv).symm w)) = e w.val :=
  cohomologyZeroEquivKerPi_symm_apply hU e a p h₀ h₁ hi w

/-- First cohomology of the pullback is the cokernel of the new diagonal.
The two original blocks need to be onto separately, not jointly. -/
def cokernelEquivCohomologyOnePullback :
    ((∀ i, (S ⊗[R] M) ⧸ (A i).baseChange S) ⧸ range Δ) ≃ₗ[S] Cohomology V 1 :=
  cokernelPiEquivCohomologyOne (M := V) hU e a p h₀ h₁ hδ s₀ s₁

theorem cokernelEquivCohomologyOnePullback_mk (w z : S ⊗[R] M)
    (y : ∀ i, (S ⊗[R] M) ⧸ (A i).baseChange S)
    (hw : ∀ i, p i → (a) i w = y i) (hz : ∀ i, ¬p i → (a) i z = y i) :
    L.cokernelEquivCohomologyOnePullback S A p hu hv su sv (Submodule.Quotient.mk y) =
      mayerVietorisBoundaryLinear V D(0) D(1) hU (e (z - w)) :=
  cokernelPiEquivCohomologyOne_mk hU e a p h₀ h₁ hδ s₀ s₁ w z y hw hz

@[simp] theorem cokernelEquivCohomologyOnePullback_symm_boundary (s : Γ(V, U)) :
    (L.cokernelEquivCohomologyOnePullback S A p hu hv su sv).symm
      (mayerVietorisBoundaryLinear V D(0) D(1) hU s) =
        toCokernelPi a p ((e).symm s) :=
  cokernelPiEquivCohomologyOne_symm_boundary hU e a p h₀ h₁ hδ s₀ s₁ s

include hu hv su sv in
/-- The rank test on the pulled-back bundle uses the recomputed
intersection and the recomputed obstruction module. -/
theorem hasDiagonalRank_baseChange_iff (r : ℕ) :
    HasDiagonalRank (fun i ↦ (A i).baseChange S) r ↔ Subsingleton (Cohomology V 1) ∧
      Module.Finite S (Cohomology V 0) ∧ Module.Projective S (Cohomology V 0) ∧
        ∀ q : PrimeSpectrum S, Module.rankAtStalk (Cohomology V 0) q = r := by
  rw [hasDiagonalRank_iff_cohomology hU e (fun i ↦ (A i).baseChange S) p
    (fun x ↦ by simpa [mkQ_apply] using h₀ x)
    (fun x ↦ by simpa [mkQ_apply] using h₁ x) hi hδ, and_iff_right s₀, and_iff_right s₁]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
