/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Factorization

/-!
# Detecting maps on punctured factors by Laurent sections

The projections are arbitrary quotients of the two modules of expansions
at a fixed end. A test on actual sections detects whether the formal
map descends to these quotients. In the case of direct sums this rules
out mixing the factors, without presupposing a diagonal map.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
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

variable (M : (projectiveLine R).Modules) (i : Fin 2)

open TauCeti.LaurentSeries in
/-- Multiplication by the chart parameter commutes with projected Laurent expansion
as multiplication by the local coordinate unit. -/
theorem map_torusExpansion_T_smul {M : (projectiveLine R).Modules}
    {A : Type*} [AddCommMonoid A] [Module R⸨X⸩ A]
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] A) (x : Γ(M, U)) :
    π (torusExpansion R M i (torusCoordinateAlgEquiv R i (T 1) • x)) =
      (unitX : R⸨X⸩ˣ) • π (torusExpansion R M i x) := by
  rw [torusExpansion_T_smul, zpow_one, Units.smul_def, Units.smul_def, _root_.map_smul]

variable {M} {N : (projectiveLine R).Modules}
    {A B : Type*} [AddCommGroup A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R⟦X⟧ R⸨X⸩ A] [AddCommGroup B] [Module R⟦X⟧ B] [Module R⸨X⸩ B]
    [IsScalarTower R⟦X⟧ R⸨X⸩ B]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    (ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] B)
    {L : Submodule R⟦X⟧ A} {K : Submodule R⟦X⟧ B}
    (hL : span R⸨X⸩ (L : Set A) = ⊤)
    (hK : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K)

open scoped Pointwise in
open TauCeti.LaurentSeries in
include hp hL in
/-- Detect translation by the local variable from its action on the
torus. At infinity this is the inverse global coordinate. -/
theorem unitX_smul_eq_of_torusExpansion
    (K : Submodule R⟦X⟧ A) (hx : ∀ x, π (torusExpansion R M i x) ∈ L ↔
      π (torusExpansion R M i (torusCoordinateAlgEquiv R i (T 1) • x)) ∈ K) :
    (unitX : R⸨X⸩ˣ) • (L : Set A) = K := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  let b := LinearEquiv.smulOfUnit (M := A) (unitX : R⸨X⸩ˣ)
  have he : ∀ y, π y ∈ L ↔ b (π y) ∈ K := by
    refine (LinearMap.forall_mem_iff_of_expansion_iff
      (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
      (isBaseChange_torusExpansion R M i).span_range_eq_top (π := π) hL
      (g := (b.toLinearMap.comp π).restrictScalars R⟦X⟧) (K := K)).mp ?_
    intro x
    have H := hx x
    rwa [map_torusExpansion_T_smul] at H
  ext w
  obtain ⟨y, hy⟩ := hp (b.symm w)
  rw [LinearEquiv.eq_symm_apply] at hy
  subst w
  change (unitX : R⸨X⸩ˣ) • π y ∈ (unitX : R⸨X⸩ˣ) • (L : Set A) ↔ _
  rw [Set.smul_mem_smul_set_iff]
  exact he y

include hp hL hK

/-- The bound on a single projected expansion detects a unique induced
map of punctured factors preserving the lattice. -/
theorem forall_mem_imp_torusExpansion_iff_existsUnique
    (g : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    (∀ x, π (torusExpansion R M i x) ∈ L → ρ (torusExpansion R N i (g x)) ∈ K) ↔
      ∃! c : A →ₗ[R⸨X⸩] B, c.comp π = ρ.comp (torusExpansionMap R i g) ∧ Set.MapsTo c L K := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have h := LinearMap.forall_mem_imp_of_expansion_iff_existsUniqueₛₗ
    (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
    (isBaseChange_torusExpansion R M i).span_range_eq_top hp hL hK
    (τ := RingHom.id _) (fun _ ↦ rfl) (g := ρ.comp (torusExpansionMap R i g))
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    torusExpansionMap_torusExpansion] using h

/-- When the projected expansion is surjective, identifying the two inverse
images on sections is equivalent to identifying the lattices by a unique
induced isomorphism. -/
theorem forall_mem_iff_torusExpansion_iff_existsUnique
    (hl : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L)
    (g : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U))
    (hg : Function.Surjective (ρ.comp (torusExpansionMap R i g))) :
    (∀ x, π (torusExpansion R M i x) ∈ L ↔ ρ (torusExpansion R N i (g x)) ∈ K) ↔
      ∃! e : A ≃ₗ[R⸨X⸩] B, e.toLinearMap.comp π =
        ρ.comp (torusExpansionMap R i g) ∧ Set.BijOn e L K := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have h := LinearMap.forall_mem_iff_of_expansion_iff_existsUniqueₛₗ
    (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
    (isBaseChange_torusExpansion R M i).span_range_eq_top hp hL
    (τ := RingHom.id _) (fun _ ↦ rfl) (g := ρ.comp (torusExpansionMap R i g))
    hg hl hK
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    torusExpansionMap_torusExpansion] using h

end TauCeti.AlgebraicGeometry.projectiveLine
