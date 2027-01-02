/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift
public import QPainleve.RingTheory.LaurentSeries.ScalarTower
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Factorization
import TauCeti.Algebra.Module.Equiv.RestrictScalars.OfAlgEquiv
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-!
# Descent of the semilinear shift to punctured factors

Equality of two lattice tests on torus sections detects a shift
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

section

include hp hL hK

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
    (L : ℤ → Submodule R⟦X⟧ A)
    (hspan : ∀ n, span R⸨X⸩ (L n : Set A) = ⊤) {a : ℤ}

local notation "j" => π ∘ torusExpansion R M i
local notation "cut(" n ")" =>
  Submodule.restrictScalars R (L n)

include hp hspan in
/-- There is a unique semilinear shift on the projected factor.
It carries all cuts by the prescribed degree and is expressed over
the base ring so it can be used in the cyclic flag equations.
Separation is only needed at a single pair `k`, `k + a`. -/
theorem existsUnique_semiconj_of_torusExpansion
    (k : ℤ)
    (hk : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (L k))
    (hka : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (L (k + a)))
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(M, U))
    (hg : Function.Surjective (π.comp (semilinearTorusExpansion R q i g)))
    (h : ∀ n x, j x ∈ L n ↔ j (g x) ∈ L (n + a)) :
    ∃! F : A ≃ₗ[R] A, (∀ c : R⸨X⸩, ∀ x, F (c • x) = TauCeti.LaurentSeries.rescale p c • F x) ∧
      Function.Semiconj j g F ∧ ∀ n, F • cut(n) = cut(n + a) := by
  obtain ⟨e, ⟨he, _⟩, _⟩ := (forall_mem_iff_semilinearTorusExpansion_iff_existsUnique
    R q i hp π (hspan k) hka hk g hg).mp (h k)
  let : Algebra R R⸨X⸩ := HahnSeries.instAlgebra
  let F : A ≃ₗ[R] A := e.restrictScalarsOfAlgEquiv
  have hFe : ⇑F = ⇑e := LinearEquiv.coe_restrictScalarsOfAlgEquiv e
  have hF (c : R⸨X⸩) (x : A) : F (c • x) = TauCeti.LaurentSeries.rescale p c • F x := by
    rw [hFe]
    exact e.map_smulₛₗ c x
  have hc : Function.Semiconj j g F := by
    rw [Function.Semiconj, hFe]
    exact (comp_semilinearTorusExpansion_eq_iff R q i g e.toLinearMap π π).mp he.symm
  refine ⟨F, ⟨hF, hc, ?_⟩, fun _ h ↦
    eq_of_comp_torusExpansion_eq R i (σ := ρ) hp h.1 hF
      (fun x ↦ (h.2.1 x).symm.trans (hc x))⟩
  intro n
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  let e' := (e.toLinearMap.comp π).restrictScalarsₛₗ
    (τ := PowerSeries.rescale (p : Rˣ).val) (LaurentSeries.rescale_coe p)
  have he' (y) : e' y = e (π y) :=
    LinearMap.restrictScalarsₛₗ_apply (LaurentSeries.rescale_coe p) (e.toLinearMap.comp π) y
  have hen : ∀ y, π y ∈ L n ↔ e (π y) ∈ L (n + a) := by
    have H := (LinearMap.forall_mem_iff_of_expansion_iff
      (f := (torusExpansion R M i).restrictScalars R) (unitX_smul_range_torusExpansion R M i)
      (isBaseChange_torusExpansion R M i).span_range_eq_top (π := π) (hspan n)
      (g := e') (K := L (n + a))).mp
    intro y
    rw [← he']
    refine H (fun x ↦ ?_) y
    rw [he', LinearMap.restrictScalars_apply, ← hFe]
    have hx := h n x
    rw [hc x] at hx
    exact hx
  apply SetLike.coe_injective
  rw [coe_pointwise_smul, ← Set.image_smul]
  change ⇑F '' (L n : Set A) = (L (n + a) : Set A)
  rw [hFe]
  exact (Set.eq_preimage_iff_image_eq e.bijective).mp (Set.ext (hp.forall.mpr hen))

end

end TauCeti.AlgebraicGeometry.projectiveLine
