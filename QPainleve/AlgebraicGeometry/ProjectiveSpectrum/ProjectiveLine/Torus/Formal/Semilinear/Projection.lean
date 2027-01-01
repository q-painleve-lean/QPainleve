/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Factorization
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Descent of the semilinear shift to punctured factors

Testing one pair of lattice cuts on torus sections detects a shift
on formal quotients. The local parameter is rescaled by the inverse
unit at infinity. The two cuts may differ even for an endomorphism.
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

open scoped TorusAtZero

variable (q : Rˣ) (i : Fin 2) {M N : (projectiveLine R).Modules}

local notation "τ₀" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "p" => ite (i = 0) q q⁻¹
local notation "ρ" => (AlgEquiv.toRingEquiv (LaurentSeries.rescale p) : R⸨X⸩ →+* R⸨X⸩)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- A semilinear operator on a quotient is determined by the intertwining
identity on torus sections, without any lattice hypotheses. -/
theorem eq_of_semiconj_torusExpansion
    {A : Type*} [AddCommMonoid A] [Module R⸨X⸩ A]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(M, U)) {E : Type*} [FunLike E A A] [AddMonoidHomClass E A A]
    {F G : E}
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = TauCeti.LaurentSeries.rescale p c • F x)
    (hG : ∀ c : R⸨X⸩, ∀ x, G (c • x) = TauCeti.LaurentSeries.rescale p c • G x)
    (hf : Function.Semiconj (π ∘ torusExpansion R M i) g F)
    (hg : Function.Semiconj (π ∘ torusExpansion R M i) g G) : F = G := by
  let f : A →ₛₗ[ρ] A := { toFun := F, map_add' := map_add F, map_smul' := hF }
  let u : A →ₛₗ[ρ] A := { toFun := G, map_add' := map_add G, map_smul' := hG }
  have he := (comp_semilinearTorusExpansion_eq_iff R q i g f π π).mpr hf
  have hu := (comp_semilinearTorusExpansion_eq_iff R q i g u π π).mpr hg
  exact DFunLike.ext F G fun x ↦ LinearMap.congr_fun
    ((LinearMap.cancel_right hp).mp (he.symm.trans hu)) x

variable {A B : Type*} [AddCommGroup A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R⟦X⟧ R⸨X⸩ A] [AddCommGroup B] [Module R⟦X⟧ B] [Module R⸨X⸩ B]
    [IsScalarTower R⟦X⟧ R⸨X⸩ B]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    (ψ : torusExpansionModule R N i →ₗ[R⸨X⸩] B)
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
      (g := b.toLinearMap.comp π) (K := K)
      (τ := RingHom.id _) (fun _ ↦ rfl)).mp ?_
    intro x
    have H := hx x
    rw [torusExpansion_T_smul, zpow_one, Units.smul_def, _root_.map_smul] at H
    exact H
  ext w
  obtain ⟨y, hy⟩ := hp (b.symm w)
  rw [LinearEquiv.eq_symm_apply] at hy
  subst w
  change (unitX : R⸨X⸩ˣ) • π y ∈ (unitX : R⸨X⸩ˣ) • (L : Set A) ↔ _
  rw [Set.smul_mem_smul_set_iff]
  exact he y

include hp hL hK

/-- A single inclusion of preimages along the shift suffices to induce
a unique semilinear map of the punctured factors. -/
theorem forall_mem_imp_semilinearTorusExpansion_iff_existsUnique
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    (∀ x, π (torusExpansion R M i x) ∈ L → ψ (torusExpansion R N i (g x)) ∈ K) ↔
      ∃! c : A →ₛₗ[ρ] B, c.comp π = ψ.comp (semilinearTorusExpansion R q i g) ∧
        Set.MapsTo c L K := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have h := LinearMap.forall_mem_imp_of_expansion_iff_existsUniqueₛₗ
    (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
    (isBaseChange_torusExpansion R M i).span_range_eq_top hp hL hK
    (τ := PowerSeries.rescale (p : Rˣ).val) (LaurentSeries.rescale_coe p)
    (g := ψ.comp (semilinearTorusExpansion R q i g))
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    semilinearTorusExpansion_torusExpansion] using h

/-- A surjective shift identifies the two lattice tests on sections
exactly when it induces an isomorphism carrying one lattice onto the other. -/
theorem forall_mem_iff_semilinearTorusExpansion_iff_existsUnique
    (hr : Function.Surjective ψ)
    (hl : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L)
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) (hg : Function.Surjective g) :
    (∀ x, π (torusExpansion R M i x) ∈ L ↔ ψ (torusExpansion R N i (g x)) ∈ K) ↔
      ∃! e : A ≃ₛₗ[ρ] B, e.toLinearMap.comp π = ψ.comp (semilinearTorusExpansion R q i g) ∧
        Set.BijOn e L K := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  let := laurentModuleAt R N i
  have hs := (semilinearTorusExpansion R q i g).surjective_of_span_range_eq_top
    (isBaseChange_torusExpansion R N i).span_range_eq_top (fun y ↦ by
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨_, semilinearTorusExpansion_torusExpansion R q i g x⟩)
  have h := LinearMap.forall_mem_iff_of_expansion_iff_existsUniqueₛₗ
    (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
    (isBaseChange_torusExpansion R M i).span_range_eq_top hp hL
    (τ := PowerSeries.rescale (p : Rˣ).val) (LaurentSeries.rescale_coe p)
    (g := ψ.comp (semilinearTorusExpansion R q i g)) (hr.comp hs) hl hK
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    semilinearTorusExpansion_torusExpansion] using h

end TauCeti.AlgebraicGeometry.projectiveLine
