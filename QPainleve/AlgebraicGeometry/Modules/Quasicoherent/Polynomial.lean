/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.Punctured
import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import QPainleve.RingTheory.Polynomial.Projective

/-! # Cokernels of bundle injections on affine-line charts -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u
open Polynomial

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {U : X.Opens} {M N : X.Modules}
  {R : Type u} [CommRing R] [X.Over (Spec (.of R))]

attribute [local instance] Scheme.algebraOfOver

/-- On an affine-line chart a bundle injection surjective away from a
monic polynomial has finite projective cokernel over the base, killed by
a power of the polynomial. -/
theorem Hom.finite_projective_sections_cokernel_of_monic
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    [Module.Projective Γ(X, U) Γ(M, U)] [Module.Projective Γ(X, U) Γ(N, U)]
    [Module.Finite Γ(X, U) Γ(cokernel f, U)]
    (hU : IsAffineOpen U) (e : R[X] ≃ₐ[R] Γ(X, U)) {p : R[X]} (hp : p.Monic)
    (hi : Function.Injective (f.app U))
    (hs : Function.Surjective (f.app (X.basicOpen (e p)))) :
    let Q := ((sectionsBasePresheafFunctor R).obj (cokernel f)).obj (op U)
    (∃ n : ℕ, Module.IsTorsionBy Γ(X, U) Γ(cokernel f, U) (e p ^ n)) ∧
      Module.Finite R Q ∧ Module.Projective R Q := by
  have hc := (cokernel.π f).appₗ_surjective_of_epi_of_isAffineOpen U hU
  have ht := exists_isTorsionBy_pow_of_subsingleton_basicOpen (cokernel f) hU.isCompact (e p)
    ((f.subsingleton_cokernel_iff_surjective_app (hU.basicOpen _)).mpr hs)
  refine ⟨ht, ?_⟩
  obtain ⟨n, ht⟩ := ht
  rw [← map_pow] at ht
  have he : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).Exact :=
    ShortComplex.cokernelSequence_exact f
  let : Module R Γ(cokernel f, U) := sectionsBaseModule R (cokernel f) U
  have : IsScalarTower R Γ(X, U) Γ(cokernel f, U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra R[X] Γ(X, U) := e.toAlgHom.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom e.toAlgHom
  let b := LinearEquiv.ofBijective (Algebra.linearMap R[X] Γ(X, U)) e.bijective
  have := Module.Finite.equiv b
  have := Module.Projective.of_equiv b
  have h := (f.appₗ U).finite_projective_of_monic_annihilator (R := R) ((cokernel.π f).appₗ U)
    (by rwa [Hom.coe_appₗ]) hc (by
      rw [Hom.coe_appₗ, Hom.coe_appₗ]
      exact exact_app_of_isAffineOpen he U hU) (hp.pow n) ht
  exact h

end AlgebraicGeometry.Scheme.Modules
