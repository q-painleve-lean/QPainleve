/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Operators
import QPainleve.Logic.Predicate
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Recovering the maps to punctured factors from quantum torus intertwiners

At infinity the local parameter is the inverse of the global coordinate.
Consequently the multiplier of the local shift is also inverted.
The coordinate equation gives a unique linear map out of the expanded
module. The other equation is precisely horizontality of that map.
-/

public noncomputable section

open scoped LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry
open QPainleve.IntegralTorus

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "σ" => Iso.hom (qShift R q)
local notation "S(" X ")" => Functor.obj (pullback σ) X

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

open scoped TorusAtZero

variable (i : Fin 2) {M : (projectiveLine R).Modules}
    {V : Type*} [AddCommMonoid V] [Module R V] [Module R⸨X⸩ V] [IsScalarTower R R⸨X⸩ V]

local notation "ε" => ite (i = 0) (1 : ℤ) (-1)
local notation "p" => ite (i = 0) q q⁻¹
local notation "Conn(" M ")" => Γ(M, U) ≃ₗ[Γ(P, U)] Γ(S(M), U)
local notation "F(" α ")" => Subtype.val (qShiftTorusConnectionEquiv R q M M α)

/-- An intertwiner into a local quantum torus module gives a unique
horizontal map from the expanded module, without assuming the map
on sections is injective or its image spans the target. -/
theorem mem_intertwiners_torusOperatorsEquiv_ofRescale_iff (α : Conn(M))
    {G : V ≃ₗ[R] V} (hG : ∀ a : R⸨X⸩, ∀ x, G (a • x) = TauCeti.LaurentSeries.rescale p a • G x)
    (u : Γ(M, U) →ₗ[R] V) :
    u ∈ (torusOperatorsEquiv R q M α).val.intertwiners
      (Operators.ofRescale hG (s := ε) (by split <;> simp)) ↔
      ∃! π : torusExpansionModule R M i →ₗ[R⸨X⸩] V,
        (∀ x, π (torusExpansion R M i x) = u x) ∧
        Function.Semiconj π (semilinearTorusExpansion R q i F(α)) G := by
  have := isScalarTower_laurentModule R M 0
  rw [torusOperatorsEquiv_apply, Operators.mem_intertwiners_ofLaurentShift_ofRescale_iff,
    and_comm, ← existsUnique_comp_torusExpansion_iff R i u]
  refine (QPainleve.existsUnique_and_iff fun π hπ ↦ ?_).symm
  let L : V →ₛₗ[((TauCeti.LaurentSeries.rescale p).toRingEquiv : R⸨X⸩ →+* R⸨X⸩)] V :=
    { toFun := G, map_add' := map_add G, map_smul' := hG }
  refine (semiconj_semilinearTorusExpansion_iff R q i F(α) L π).trans ?_
  simp only [hπ]
  rfl

/-- The factor maps needed for the cyclic flag tests are surjective
exactly when the intertwiner has spanning image over the Laurent series. -/
theorem mem_intertwiners_torusOperatorsEquiv_and_span_eq_top_iff (α : Conn(M))
    {G : V ≃ₗ[R] V} (hG : ∀ a : R⸨X⸩, ∀ x, G (a • x) = TauCeti.LaurentSeries.rescale p a • G x)
    (u : Γ(M, U) →ₗ[R] V) :
    u ∈ (torusOperatorsEquiv R q M α).val.intertwiners
      (Operators.ofRescale hG (s := ε) (by split <;> simp)) ∧
        Submodule.span R⸨X⸩ (Set.range u) = ⊤ ↔
      ∃! π : torusExpansionModule R M i →ₗ[R⸨X⸩] V,
        ((∀ x, π (torusExpansion R M i x) = u x) ∧
          Function.Semiconj π (semilinearTorusExpansion R q i F(α)) G) ∧
        Function.Surjective π := by
  rw [mem_intertwiners_torusOperatorsEquiv_ofRescale_iff]
  refine (QPainleve.existsUnique_and_iff fun π hπ ↦ ?_).symm
  let := laurentModuleAt R M i
  have he : π ∘ torusExpansion R M i = ⇑u := funext hπ.1
  rw [← he, ← Submodule.span_range_eq_span_range_comp_of_span_eq_top
    (isBaseChange_torusExpansion R M i).span_range_eq_top π,
    ← LinearMap.coe_range, Submodule.span_eq, LinearMap.range_eq_top]

end TauCeti.AlgebraicGeometry.projectiveLine
