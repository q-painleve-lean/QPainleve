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

open scoped PowerSeries LaurentSeries Pointwise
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

open TauCeti.LaurentSeries

/-- The image of torus sections is stable in both directions under
the parameter of either chart. -/
theorem unitX_smul_range_torusExpansion :
    (unitX : R⸨X⸩ˣ) • Set.range (torusExpansion R M i) = Set.range (torusExpansion R M i) := by
  let := laurentModuleAt R M i
  exact ((LinearMap.range (torusExpansion R M i)).restrictScalars R
    |>.exists_restrictScalars_laurentPolynomial_iff).mp ⟨_, rfl⟩

variable {M} {N : (projectiveLine R).Modules}
    {A B : Type*} [AddCommGroup A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R⟦X⟧ R⸨X⸩ A] [AddCommGroup B] [Module R⟦X⟧ B] [Module R⸨X⸩ B]
    [IsScalarTower R⟦X⟧ R⸨X⸩ B]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    (ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] B)
    {L : Submodule R⟦X⟧ A} {K : Submodule R⟦X⟧ B}
    (hL : span R⸨X⸩ (L : Set A) = ⊤)
    (hK : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K)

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
  have h := LinearMap.forall_mem_imp_of_expansion_iff_existsUnique
    (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
    (isBaseChange_torusExpansion R M i).span_range_eq_top hp hL hK
    (b := ρ.comp (torusExpansionMap R i g))
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    torusExpansionMap_torusExpansion] using h

/-- For an isomorphism, identifying the two inverse images on sections
is equivalent to identifying the lattices by a unique induced isomorphism. -/
theorem forall_mem_iff_torusExpansion_iff_existsUnique
    (hr : Function.Surjective ρ) (hk : span R⸨X⸩ (K : Set B) = ⊤)
    (hl : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L)
    (g : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U)) :
    (∀ x, π (torusExpansion R M i x) ∈ L ↔ ρ (torusExpansion R N i (g x)) ∈ K) ↔
      ∃! e : A ≃ₗ[R⸨X⸩] B, e.toLinearMap.comp π =
        ρ.comp (torusExpansionMap R i g.toLinearMap) ∧ Set.BijOn e L K := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have hs : Function.Surjective (torusExpansionMap R i g.toLinearMap) := by
    apply Function.RightInverse.surjective (g := torusExpansionMap R i g.symm.toLinearMap)
    intro x
    rw [← LinearMap.comp_apply, ← torusExpansionMap_comp,
      LinearEquiv.comp_symm, torusExpansionMap_id, LinearMap.id_apply]
  have h := LinearMap.forall_mem_iff_of_expansion_iff_existsUnique
    (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
    (isBaseChange_torusExpansion R M i).span_range_eq_top hp hL
    (b := ρ.comp (torusExpansionMap R i g.toLinearMap)) (hr.comp hs) hk hl hK
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    torusExpansionMap_torusExpansion, LinearEquiv.coe_toLinearMap] using h

end TauCeti.AlgebraicGeometry.projectiveLine
