/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Restriction
public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.Exact
import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.Polynomial
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.DisjointSupport

/-! # Quotients of bundles agreeing on the torus

A map of bundles on the relative projective line which is an isomorphism
on the torus is injective. Its cokernel on either chart is killed by
a power of the chart coordinate and is finite projective over the base.
Globally the two contributions add and formation of sections commutes
with arbitrary base change.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)

variable {M N : (projectiveLine R).Modules} (f : M ⟶ N)

section

variable [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- On a chart where the map is injective between projective modules and has
finite cokernel, the cokernel is finite projective over the base and supported
on a finite thickening of the origin. -/
theorem finite_projective_sections_cokernel_of_surjective_app_inf
    (hf : Function.Surjective (f.app (D(0) ⊓ D(1)))) (i : Fin 2)
    [Module.Projective Γ(P, D(i)) Γ(M, D(i))] [Module.Projective Γ(P, D(i)) Γ(N, D(i))]
    [Module.Finite Γ(P, D(i)) Γ(cokernel f, D(i))]
    (hi : Function.Injective (f.app D(i))) :
    let Q := ((sectionsBasePresheafFunctor R).obj (cokernel f)).obj (op D(i))
    (∃ n : ℕ, Module.IsTorsionBy Γ(P, D(i)) Γ(cokernel f, D(i)) (affineCoordinate R i ^ n)) ∧
      Module.Finite R Q ∧ Module.Projective R Q := by
  rw [← affineCoordinateAlgEquiv_X]
  apply f.finite_projective_sections_cokernel_of_monic (isAffineOpen_basicOpen_coord R i)
    (affineCoordinateAlgEquiv R i) Polynomial.monic_X hi
  rwa [affineCoordinateAlgEquiv_X, basicOpen_affineCoordinate, Proj.basicOpen_mul]

/-- When the map is surjective on the torus, restriction identifies degree-zero
cohomology of its cokernel with the pair of chart sections over the base. -/
noncomputable def cokernelCohomologyZeroProdEquiv
    (hf : Function.Surjective (f.app (D(0) ⊓ D(1)))) :
    Cohomology (cokernel f) 0 ≃ₗ[R]
      (((sectionsBasePresheafFunctor R).obj (cokernel f)).obj (op D(0))) ×
      (((sectionsBasePresheafFunctor R).obj (cokernel f)).obj (op D(1))) := by
  let Q := cokernel f
  let : ∀ W, Algebra R Γ(P, W) := (P).algebraOfOver R
  let : ∀ W, Module R Γ(Q, W) := sectionsBaseModule R Q
  have := isScalarTower_sections R Q
  have := isScalarTower_cohomology R P Q 0
  have h := (f.subsingleton_cokernel_iff_surjective_app
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))).mpr hf
  exact (cohomologyZeroProdEquivOfSubsingletonInf Q
    (basicOpen_coord_sup_eq_top R) h).restrictScalars R

/-- The forward map restricts the global section to both charts. -/
@[simp] theorem cokernelCohomologyZeroProdEquiv_apply
    (hf : Function.Surjective (f.app (D(0) ⊓ D(1)))) (x : Cohomology (cokernel f) 0) :
    cokernelCohomologyZeroProdEquiv R f hf x =
      ((cokernel f).presheaf.map D(0).leTop.op (cohomologyZeroLinearEquiv (cokernel f) x),
       (cokernel f).presheaf.map D(1).leTop.op (cohomologyZeroLinearEquiv (cokernel f) x)) := by
  exact cohomologyZeroProdEquivOfSubsingletonInf_apply (cokernel f)
    (basicOpen_coord_sup_eq_top R) ((f.subsingleton_cokernel_iff_surjective_app
      ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))).mpr hf) x

/-- Restricting the glued section to chart 0 recovers its first component. -/
@[simp] theorem cokernelCohomologyZeroProdEquiv_symm_left
    (hf : Function.Surjective (f.app (D(0) ⊓ D(1))))
    (p : Γ(cokernel f, D(0)) × Γ(cokernel f, D(1))) :
    (cokernel f).presheaf.map D(0).leTop.op (cohomologyZeroEquiv (cokernel f)
      ((cokernelCohomologyZeroProdEquiv R f hf).symm p)) = p.1 := by
  exact cohomologyZeroProdEquivOfSubsingletonInf_symm_left (cokernel f)
    (basicOpen_coord_sup_eq_top R) ((f.subsingleton_cokernel_iff_surjective_app
      ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))).mpr hf) p

/-- Restricting the glued section to chart 1 recovers its second component. -/
@[simp] theorem cokernelCohomologyZeroProdEquiv_symm_right
    (hf : Function.Surjective (f.app (D(0) ⊓ D(1))))
    (p : Γ(cokernel f, D(0)) × Γ(cokernel f, D(1))) :
    (cokernel f).presheaf.map D(1).leTop.op (cohomologyZeroEquiv (cokernel f)
      ((cokernelCohomologyZeroProdEquiv R f hf).symm p)) = p.2 := by
  exact cohomologyZeroProdEquivOfSubsingletonInf_symm_right (cokernel f)
    (basicOpen_coord_sup_eq_top R) ((f.subsingleton_cokernel_iff_surjective_app
      ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))).mpr hf) p

end

variable (hm : isFiniteLocallyFree (projectiveLine R) M)
  (hn : isFiniteLocallyFree (projectiveLine R) N)

include hm hn in
/-- Two bundles identified over the torus by a bundle map give a short
exact sequence with a relatively flat quotient. Its sections are finite
projective, commute with arbitrary change of coefficients, and its first
cohomology vanishes. -/
theorem shortExact_cokernelSequence_and_baseChange_of_bijective_app_inf
    (hf : Function.Bijective (f.app (D(0) ⊓ D(1)))) :
    (ShortComplex.cokernelSequence f).ShortExact ∧
      (cokernel f).IsFlatOver (P ↘ Spec (.of R)) ∧
      Module.Finite R (Cohomology (cokernel f) 0) ∧
      Module.Projective R (Cohomology (cokernel f) 0) ∧
      Subsingleton (Cohomology (cokernel f) 1) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        Function.Bijective (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
          (cokernel f) 0) := by
  have := hm.2
  have := hn.2
  have : Mono f := mono_of_injective_app_inf R f (fun i ↦ by
    obtain ⟨_, hp⟩ := (M.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hm) _
      (isAffineOpen_basicOpen_coord R i)
    exact (isRegular_affineCoordinate R i).isSMulRegular) hf.1
  have hc := fun i ↦ by
    have hD := isAffineOpen_basicOpen_coord R i
    obtain ⟨_, hm'⟩ := (M.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hm) _ hD
    obtain ⟨hfin, hn'⟩ := (N.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hn) _ hD
    have := Module.Finite.of_surjective ((cokernel.π f).appₗ _)
      ((cokernel.π f).appₗ_surjective_of_epi_of_isAffineOpen _ hD)
    exact finite_projective_sections_cokernel_of_surjective_app_inf R f hf.2 i
      (f.app_injective_of_mono _)
  let Q := cokernel f
  refine ⟨TauCeti.cokernelSequence_shortExact f, ?_, ?_⟩
  · rw [isFlatOver_over_iff]
    intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ ⨆ i, D(i) by rw [iSup_basicOpen_coord_eq_top]; trivial)
    let : Module R Γ(Q, D(i)) := sectionsBaseModule R Q _
    have : Module.Projective R Γ(Q, D(i)) := (hc i).2.2
    exact flat_stalk_of_flat_sections R Q (isAffineOpen_basicOpen_coord R i) ⟨x, hi⟩
  have hU := isAffineOpen_basicOpen_coord R 0
  have hV := isAffineOpen_basicOpen_coord R 1
  have h := (f.subsingleton_cokernel_iff_surjective_app (hU.inf hV)).mpr hf.2
  have hUV := basicOpen_coord_sup_eq_top R
  let e := cokernelCohomologyZeroProdEquiv R f hf.2
  obtain ⟨_, h₀, h₁⟩ := hc 0
  obtain ⟨_, h₂, h₃⟩ := hc 1
  have hv := TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ Q hUV 0
    (Q.cohomologyOnZeroEquiv _).injective.subsingleton
    (subsingleton_cohomologyOn_succ_of_isAffineOpen Q hU 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen Q hV 0)
  refine ⟨.equiv e.symm, .of_equiv e.symm, hv, fun S _ _ ↦ ?_⟩
  have : Subsingleton (((sectionsBasePresheafFunctor R).obj Q).obj (op (D(0) ⊓ D(1)))) := h
  exact bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
    (isPullback_baseChangeProjection R S) Q hU hV (hU.inf hV) hUV

end TauCeti.AlgebraicGeometry.projectiveLine
