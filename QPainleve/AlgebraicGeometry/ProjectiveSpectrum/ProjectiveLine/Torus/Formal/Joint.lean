/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Completion
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Simultaneously completing the bounds at one end

For a finite family of factors covered by the punctured expansion,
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

local notation "P" => projectiveLine R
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

variable {π L} [Finite ι] (hp : Function.Surjective (LinearMap.pi π))
    (hL : ∀ a, span R⸨X⸩ (L a : Set (A a)) = ⊤)
    [∀ a, IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (L a)]

include hp hL

/-- Under joint surjectivity on the punctured modules, the actual maps
induced by the inclusions split the completed intersection into its factors. -/
theorem bijective_pi_map_inclusion_torusLatticePreimage :
    letI := torusPolynomialModuleAt R M i
    Function.Bijective (fun x : AdicCompletion I (J) ↦
      fun a ↦ AdicCompletion.map I (inclusion (torusLatticePreimage_pi_le R i π L a)) x) := by
  let := torusPolynomialModuleAt R M i
  have : IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (Submodule.pi Set.univ L) :=
    IsAdicComplete.of_linearEquiv (Submodule.piEquiv L).symm
  have hs (a : ι) : Function.Surjective (π a) :=
    (LinearMap.proj_surjective (R := R⸨X⸩) a).comp hp
  let e := Equiv.piCongrRight fun a ↦ (torusLatticeCompletionEquiv R i (hs a) (hL a)).toEquiv
  apply (e.bijective.of_comp_iff' _).mp
  let d := torusLatticeCompletionEquiv R i hp (Submodule.span_pi_eq_top hL)
  convert ((Submodule.piEquiv L).bijective.comp d.bijective) using 1
  funext x a
  apply Subtype.ext
  rw [Function.comp_apply, Function.comp_apply, coe_piEquiv_apply]
  exact torusLatticeCompletionEquiv_map R i hp (Submodule.span_pi_eq_top hL) (hs a) (hL a)
    (LinearMap.proj a) (fun _ hx ↦ mem_pi.mp hx a (Set.mem_univ _))
    (inclusion (torusLatticePreimage_pi_le R i π L a)) (fun _ ↦ rfl) x

end TauCeti.AlgebraicGeometry.projectiveLine
