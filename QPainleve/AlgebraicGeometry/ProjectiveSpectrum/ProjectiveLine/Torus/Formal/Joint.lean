/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Completion
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Joint

/-!
# Simultaneously completing the bounds at one end

When the product of the bounds spans the joint image in finitely many factors,
inclusion of the joint preimage into the individual preimages induces
an isomorphism from its completion to the product of their completions.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Polynomial
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable {M : (projectiveLine R).Modules} (i : Fin 2)

variable {ι : Type*} {A : ι → Type*} [∀ a, AddCommGroup (A a)] [∀ a, Module R⟦X⟧ (A a)]
    [∀ a, Module R⸨X⸩ (A a)] [∀ a, IsScalarTower R⟦X⟧ R⸨X⸩ (A a)]
    (π : ∀ a, torusExpansionModule R M i →ₗ[R⸨X⸩] A a) (L : ∀ a, Submodule R⟦X⟧ (A a))

local notation "I" => Ideal.span {(Polynomial.X : R[X])}
local notation "C(" a ")" => torusLatticePreimage R i (π a) (L a)
local notation "J" => torusLatticePreimage R i (LinearMap.pi π) (Submodule.pi Set.univ L)

/-- The simultaneous condition is the preimage of the product. -/
theorem torusLatticePreimage_pi :
    letI := torusPolynomialModuleAt R M i
    J = ⨅ a, C(a) := by
  let := torusPolynomialModuleAt R M i
  ext x
  simp [Submodule.mem_pi]

theorem torusLatticePreimage_pi_le (a : ι) :
    letI := torusPolynomialModuleAt R M i
    J ≤ C(a) := by
  let := torusPolynomialModuleAt R M i
  rw [torusLatticePreimage_pi]
  exact iInf_le _ a

variable {π L} [Finite ι]
    (hL : span R⸨X⸩ (Submodule.pi Set.univ L : Set (∀ a, A a)) = LinearMap.range (LinearMap.pi π))

attribute [local instance] QPainleve.laurentPolynomial_isScalarTower_of_laurentSeries

-- Transport the equivalence and its action together along both preimage equalities.
private def torusLatticePreimageCompletionPiEquivWithApply
    (hL : span R⸨X⸩ (Submodule.pi Set.univ L : Set (∀ a, A a)) = LinearMap.range (LinearMap.pi π)) :
    letI := torusPolynomialModuleAt R M i
    {e : AdicCompletion I (J) ≃ₗ[R[X]] ∀ a, AdicCompletion I C(a) //
      ∀ x a, e x a =
        AdicCompletion.map I (inclusion (torusLatticePreimage_pi_le R i π L a)) x} := by
  let := torusPolynomialModuleAt R M i
  let := laurentModuleAt R M i
  have := isScalarTower_torusPolynomialModuleAt R M i
  let (a : ι) := Module.compHom (A a) (algebraMap R[T;T⁻¹] R⸨X⸩)
  let (a : ι) := Module.compHom (A a) (algebraMap R[X] R⟦X⟧)
  have (a : ι) := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ (A a)
  have (a : ι) := IsScalarTower.of_compHom R[X] R⟦X⟧ (A a)
  let f := fun a ↦ ((π a).restrictScalars R[T;T⁻¹]).comp (torusExpansion R M i)
  have hs : span R⸨X⸩ (Submodule.pi Set.univ L : Set (∀ a, A a)) =
      span R⸨X⸩ (Set.range (LinearMap.pi f)) := span_eq_span_projected R i hL
  let split (P : Submodule R[X] Γ(M, U)) (Q : ι → Submodule R[X] Γ(M, U)) :=
    ∀ h : ∀ a, P ≤ Q a, {e : AdicCompletion I P ≃ₗ[R[X]] ∀ a, AdicCompletion I (Q a) //
      ∀ x a, e x a = AdicCompletion.map I (inclusion (h a)) x}
  suffices split (J) (fun a ↦ C(a)) from this (torusLatticePreimage_pi_le R i π L)
  have hJ : J = ((Submodule.pi Set.univ L).restrictScalars R[X]).comap
      ((LinearMap.pi f).restrictScalars R[X]) := by
    ext x
    rw [mem_torusLatticePreimage]
    rfl
  have hC : (fun a ↦ C(a)) = fun a ↦ ((L a).restrictScalars R[X]).comap
      ((f a).restrictScalars R[X]) := by
    funext a
    ext x
    rw [mem_torusLatticePreimage]
    rfl
  rw [hJ, hC]
  exact fun _ ↦ ⟨LinearMap.laurentPreimageCompletionPiEquiv f hs,
    LinearMap.laurentPreimageCompletionPiEquiv_apply f hs⟩

/-- The completed intersection splits into the product of the completed bounds. -/
def torusLatticePreimageCompletionPiEquiv
    (hL : span R⸨X⸩ (Submodule.pi Set.univ L : Set (∀ a, A a)) = LinearMap.range (LinearMap.pi π)) :
    letI := torusPolynomialModuleAt R M i
    AdicCompletion I (J) ≃ₗ[R[X]] ∀ a, AdicCompletion I C(a) :=
  (torusLatticePreimageCompletionPiEquivWithApply R i hL).val

@[simp] theorem torusLatticePreimageCompletionPiEquiv_apply :
    letI := torusPolynomialModuleAt R M i
    ∀ x a, torusLatticePreimageCompletionPiEquiv R i hL x a =
      AdicCompletion.map I (inclusion (torusLatticePreimage_pi_le R i π L a)) x :=
  (torusLatticePreimageCompletionPiEquivWithApply R i hL).property

include hL in
/-- When the bounds span the joint image, the actual maps
induced by the inclusions split the completed intersection into its factors. -/
theorem bijective_pi_adicCompletion_map_inclusion_torusLatticePreimage :
    letI := torusPolynomialModuleAt R M i
    Function.Bijective (fun x : AdicCompletion I (J) ↦
      fun a ↦ AdicCompletion.map I (inclusion (torusLatticePreimage_pi_le R i π L a)) x) := by
  let := torusPolynomialModuleAt R M i
  simp only [← torusLatticePreimageCompletionPiEquiv_apply R i hL]
  exact (torusLatticePreimageCompletionPiEquiv R i hL).bijective

end TauCeti.AlgebraicGeometry.projectiveLine
