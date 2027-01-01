/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Completion
import TauCeti.LinearAlgebra.Pi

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

include hL

/-- When the bounds span the joint image, the actual maps
induced by the inclusions split the completed intersection into its factors. -/
theorem bijective_pi_adicCompletion_map_inclusion_torusLatticePreimage :
    letI := torusPolynomialModuleAt R M i
    Function.Bijective (fun x : AdicCompletion I (J) ↦
      fun a ↦ AdicCompletion.map I (inclusion (torusLatticePreimage_pi_le R i π L a)) x) := by
  let := torusPolynomialModuleAt R M i
  classical
  let := Fintype.ofFinite ι
  let (a : ι) := Module.compHom ↥(L a) (algebraMap R[X] R⟦X⟧)
  let := Module.compHom ↥(Submodule.pi Set.univ L) (algebraMap R[X] R⟦X⟧)
  have (a : ι) := IsScalarTower.of_compHom R[X] R⟦X⟧ ↥(L a)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ ↥(Submodule.pi Set.univ L)
  let g := fun a ↦ AdicCompletion.map I (torusLatticeMap R i (π a) (L a))
  have hg (a : ι) : Function.Bijective (g a) := by
    apply bijective_adicCompletion_map_torusLatticeMap
    let e : (∀ a, A a) →ₗ[R⸨X⸩] A a := LinearMap.proj a
    have he : e '' (Submodule.pi Set.univ L : Set (∀ a, A a)) = (L a : Set (A a)) := by
      rw [coe_pi]
      exact Set.eval_image_univ_pi (i := a) ⟨0, fun j _ ↦ (L j).zero_mem⟩
    rw [← he, ← Submodule.map_span, hL, ← LinearMap.range_comp]
    rfl
  have hb := bijective_adicCompletion_map_torusLatticeMap R i hL
  let e : Submodule.pi Set.univ L ≃ₗ[R[X]] ∀ a, L a :=
    (Submodule.piEquiv L).restrictScalars R[X]
  let d := AdicCompletion.piEquivOfFintype I (fun a ↦ ↥(L a))
  apply ((Function.Bijective.piMap hg).of_comp_iff' _).mp
  convert d.bijective.comp ((AdicCompletion.congr I e).bijective.comp hb) using 1
  funext x a
  change g a (AdicCompletion.map I _ x) = d (AdicCompletion.congr I e
    (AdicCompletion.map I (torusLatticeMap R i (LinearMap.pi π) (Submodule.pi Set.univ L)) x)) a
  simp only [g, d, AdicCompletion.piEquivOfFintype_apply, AdicCompletion.pi,
    LinearMap.pi_apply, AdicCompletion.congr_apply, AdicCompletion.map_comp_apply]
  congr 2
  ext y
  simp [e, coe_piEquiv_apply]

omit hL in
/-- The completed intersection splits into the product of the completed bounds. -/
def torusLatticePreimageCompletionPiEquiv
    (hL : span R⸨X⸩ (Submodule.pi Set.univ L : Set (∀ a, A a)) = LinearMap.range (LinearMap.pi π)) :
    letI := torusPolynomialModuleAt R M i
    AdicCompletion I (J) ≃ₗ[R[X]] ∀ a, AdicCompletion I C(a) := by
  let := torusPolynomialModuleAt R M i
  exact LinearEquiv.ofBijective
    (LinearMap.pi fun a ↦ (AdicCompletion.map I
      (inclusion (torusLatticePreimage_pi_le R i π L a))).restrictScalars R[X])
    (bijective_pi_adicCompletion_map_inclusion_torusLatticePreimage R i hL)

@[simp] theorem torusLatticePreimageCompletionPiEquiv_apply :
    letI := torusPolynomialModuleAt R M i
    ∀ x a, torusLatticePreimageCompletionPiEquiv R i hL x a =
      AdicCompletion.map I (inclusion (torusLatticePreimage_pi_le R i π L a)) x := by
  intros
  rfl

end TauCeti.AlgebraicGeometry.projectiveLine
