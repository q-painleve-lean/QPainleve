/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
import QPainleve.LinearAlgebra.Pi.Semilinear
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

section

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules) (i : Fin 2)

variable {M} {N : (projectiveLine R).Modules}
    {A B : Type*} [AddCommGroup B] [Module R⟦X⟧ B] [Module R⸨X⸩ B]
    [IsScalarTower R⟦X⟧ R⸨X⸩ B]

section

variable [AddCommMonoid A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R⟦X⟧ R⸨X⸩ A]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    (ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] B)
    {L : Submodule R⟦X⟧ A} {K : Submodule R⟦X⟧ B}
    (hL : span R⸨X⸩ (L : Set A) = ⊤)
    (hK : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K)

include hp hL in
/-- Detect an image equality of power series lattices under a surjective
semilinear map from the corresponding equivalence on torus sections. -/
theorem image_eq_of_forall_mem_torusExpansion_iff
    {S C : Type*} [Semiring S] {τ : R⟦X⟧ →+* S} [AddCommMonoid C] [Module S C]
    {K : Submodule S C} {b : A →ₛₗ[τ] C} (hb : Function.Surjective b)
    (hx : ∀ x, π (torusExpansion R M i x) ∈ L ↔ b (π (torusExpansion R M i x)) ∈ K) :
    b '' (L : Set A) = K := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have he : ∀ y, π y ∈ L ↔ b (π y) ∈ K :=
    (LinearMap.forall_mem_iff_of_expansion_iff
      (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
      (isBaseChange_torusExpansion R M i).span_range_eq_top (π := π) hL
      (g := b.comp (π.restrictScalars R⟦X⟧)) (K := K)).mp hx
  rw [show (L : Set A) = b ⁻¹' (K : Set C) from Set.ext (hp.forall.mpr he)]
  exact Set.image_preimage_eq _ hb

open scoped Pointwise in
open TauCeti.LaurentSeries in
include hp hL in
/-- Detect translation by an integer power of the local variable from its action
on the torus. At infinity the local coordinate is the inverse global coordinate. -/
theorem unitX_zpow_smul_eq_of_torusExpansion
    (K : Submodule R⟦X⟧ A) (n : ℤ) (hx : ∀ x, π (torusExpansion R M i x) ∈ L ↔
      π (torusExpansion R M i (torusCoordinateAlgEquiv R i (T n) • x)) ∈ K) :
    (unitX : R⸨X⸩ˣ) ^ n • (L : Set A) = K := by
  let := laurentModuleAt R M i
  let b := LinearEquiv.smulOfUnit (M := A) ((unitX : R⸨X⸩ˣ) ^ n)
  refine image_eq_of_forall_mem_torusExpansion_iff R i hp hL
    (b := b.toLinearMap.restrictScalars R⟦X⟧) b.surjective fun x ↦ ?_
  have H := hx x
  rwa [torusExpansion_T_smul, LinearMap.map_smul_of_tower] at H

include hp hL hK in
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

end

/-- When the projected expansion is surjective, identifying the two inverse
images on sections is equivalent to identifying the lattices by a unique
induced isomorphism. -/
theorem forall_mem_iff_torusExpansion_iff_existsUnique
    [AddCommGroup A] [Module R⟦X⟧ A] [Module R⸨X⸩ A] [IsScalarTower R⟦X⟧ R⸨X⸩ A]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    (ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] B)
    {L : Submodule R⟦X⟧ A} {K : Submodule R⟦X⟧ B}
    (hL : span R⸨X⸩ (L : Set A) = ⊤)
    (hK : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K)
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

end

section Factors

local notation "D₀(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U₀(" A ")" => D₀(A, 0) ⊓ D₀(A, 1)

/-- Given factorwise semilinear maps compatible with a section map, there is a
semilinear map between the punctured expansion modules inducing them on each
factor and intertwining the torus expansions. -/
theorem exists_map_of_factors {R S : Type u} [CommRing R] [CommRing S]
    {M : (projectiveLine R).Modules} {N : (projectiveLine S).Modules}
    {ι : Type*} {A B : ι → Type*}
    [∀ j, AddCommMonoid (A j)] [∀ j, Module R⟦X⟧ (A j)] [∀ j, Module R⸨X⸩ (A j)]
    [∀ j, IsScalarTower R⟦X⟧ R⸨X⸩ (A j)]
    [∀ j, AddCommMonoid (B j)] [∀ j, Module S⟦X⟧ (B j)] [∀ j, Module S⸨X⸩ (B j)]
    [∀ j, IsScalarTower S⟦X⟧ S⸨X⸩ (B j)]
    {i : Fin 2}
    (π : torusExpansionModule R M i ≃ₗ[R⸨X⸩] ∀ j, A j)
    (ρ : torusExpansionModule S N i ≃ₗ[S⸨X⸩] ∀ j, B j)
    {σ : R⟦X⟧ →+* S⟦X⟧} (c : ∀ j, A j →ₛₗ[σ] B j)
    {u : Γ(M, U₀(R)) → Γ(N, U₀(S))}
    (hc : ∀ x j, ρ (torusExpansion S N i (u x)) j = c j (π (torusExpansion R M i x) j)) :
    ∃ g : torusExpansionModule R M i →ₛₗ[σ] torusExpansionModule S N i,
      (∀ x j, ρ (g x) j = c j (π x j)) ∧
      ∀ x, torusExpansion S N i (u x) = g (torusExpansion R M i x) := by
  let g : torusExpansionModule R M i →ₛₗ[σ] torusExpansionModule S N i :=
    (LinearEquiv.arrowCongr (π.restrictScalars R⟦X⟧) (ρ.restrictScalars S⟦X⟧)).symm
      (LinearMap.piMapₛₗ c)
  have he (x j) : ρ (g x) j = c j (π x j) := by
    dsimp only [g, LinearEquiv.arrowCongr_symm_apply]
    change ρ (ρ.symm (LinearMap.piMapₛₗ c (π x))) j = _
    rw [LinearEquiv.apply_symm_apply, LinearMap.coe_piMapₛₗ]
    rfl
  refine ⟨g, he, fun x ↦ ρ.injective ?_⟩
  funext j
  rw [he, hc]

end Factors

end TauCeti.AlgebraicGeometry.projectiveLine
