/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift
public import QPainleve.RingTheory.LaurentSeries.ScalarTower
public import TauCeti.Algebra.Module.ProjectiveLattice
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Factorization
import QPainleve.Logic.Predicate
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.RingTheory.AdicCompletion.Finite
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

section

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

/-- If the expansion followed by the target projection is surjective, the two
section tests agree exactly when the induced map identifies the lattices. -/
theorem forall_mem_iff_semilinearTorusExpansion_iff_existsUnique
    (hl : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L)
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(N, U))
    (hg : Function.Surjective (ψ.comp (semilinearTorusExpansion R q i g))) :
    (∀ x, π (torusExpansion R M i x) ∈ L ↔ ψ (torusExpansion R N i (g x)) ∈ K) ↔
      ∃! e : A ≃ₛₗ[ρ] B, e.toLinearMap.comp π = ψ.comp (semilinearTorusExpansion R q i g) ∧
        Set.BijOn e L K := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have h := LinearMap.forall_mem_iff_of_expansion_iff_existsUniqueₛₗ
    (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
    (isBaseChange_torusExpansion R M i).span_range_eq_top hp hL
    (τ := PowerSeries.rescale (p : Rˣ).val) (LaurentSeries.rescale_coe p)
    (g := ψ.comp (semilinearTorusExpansion R q i g)) hg hl hK
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    semilinearTorusExpansion_torusExpansion] using h

end

section

open scoped Pointwise
open TauCeti QPainleve.LaurentSeries

attribute [local instance] isScalarTower_of_powerSeries

variable [Module R A] [IsScalarTower R R⟦X⟧ A]
    (L : ℤ → ProjectiveLattice R⟦X⟧ R⸨X⸩ A) {a : ℤ}

local notation "j" => π ∘ torusExpansion R M i
local notation "cut(" n ")" =>
  Submodule.restrictScalars R (ProjectiveLattice.toSubmodule (L n))

include hp in
/-- There is a unique semilinear shift on the projected factor.
It carries all cuts by the prescribed degree and is expressed over
the base ring so it can be used in the cyclic flag equations. -/
theorem existsUnique_semiconj_of_torusExpansion
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(M, U)) (hg : Function.Surjective g)
    (h : ∀ n x, j x ∈ L n ↔ j (g x) ∈ L (n + a)) :
    ∃! F : A ≃ₗ[R] A, (∀ c : R⸨X⸩, ∀ x, F (c • x) = TauCeti.LaurentSeries.rescale p c • F x) ∧
      Function.Semiconj j g F ∧ ∀ n, F • cut(n) = cut(n + a) := by
  let := laurentModuleAt R M i
  have hsurj := (semilinearTorusExpansion R q i g).surjective_of_span_range_eq_top
    (isBaseChange_torusExpansion R M i).span_range_eq_top (fun y ↦ by
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨_, semilinearTorusExpansion_torusExpansion R q i g x⟩)
  have hs (n : ℤ) := (IsAdicComplete.of_finite_projective
    (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (L n).toSubmodule).toIsHausdorff
  have ht (n : ℤ) := (forall_mem_iff_semilinearTorusExpansion_iff_existsUnique
    R q i hp π (L n).span_eq_top (hs (n + a)) (hs n) g (hp.comp hsurj)).mp (h n)
  obtain ⟨e, ⟨he, he'⟩, _⟩ := QPainleve.existsUnique_forall_of_subsingleton
    (fun _ _ h₁ h₂ ↦ LinearEquiv.toLinearMap_injective
      ((LinearMap.cancel_right hp).mp (h₁.trans h₂.symm))) (fun n ↦ (ht n).exists)
  let F : A ≃ₗ[R] A := { e.toAddEquiv with
    map_smul' := e.toLinearMap.map_smulₛₗ_of_tower_of_map_algebraMap
      (τ := RingHom.id R) (fun c ↦ by
        rw [TauCeti.LaurentSeries.algebraMap_eq_C]
        exact TauCeti.LaurentSeries.rescale_C p c) }
  have hF (c : R⸨X⸩) (x : A) : F (c • x) = TauCeti.LaurentSeries.rescale p c • F x :=
    e.map_smulₛₗ c x
  have hc : Function.Semiconj j g F :=
    (comp_semilinearTorusExpansion_eq_iff R q i g e.toLinearMap π π).mp he.symm
  refine ⟨F, ⟨hF, hc, ?_⟩, fun _ h ↦
    eq_of_comp_torusExpansion_eq R i (σ := ρ) hp h.1 hF
      (fun x ↦ (h.2.1 x).symm.trans (hc x))⟩
  intro n
  apply SetLike.coe_injective
  rw [coe_pointwise_smul, ← Set.image_smul]
  exact (he' n).image_eq

end

end TauCeti.AlgebraicGeometry.projectiveLine
