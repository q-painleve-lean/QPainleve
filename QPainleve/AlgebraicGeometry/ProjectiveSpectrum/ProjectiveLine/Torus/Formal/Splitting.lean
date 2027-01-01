/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
import QPainleve.RingTheory.LaurentSeries.Polynomial.Submodule
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Separation
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Testing torus sections by the factors of one punctured expansion

One end suffices for joint separation after tensoring by any coefficient
module. The tests may run over a different cofinal family in each factor.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti.LaurentSeries

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable {M : (projectiveLine R).Modules} (i : Fin 2)
    {ι : Type*} {A : ι → Type*} [∀ a, AddCommGroup (A a)] [∀ a, Module R (A a)]
    [∀ a, Module R⸨X⸩ (A a)] [∀ a, IsScalarTower R R⸨X⸩ (A a)]
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] ∀ a, A a)

/-- Coefficient-linear expansion of torus sections into formal factors. -/
def torusExpansionComponents :
    letI := sectionsBaseModule R M U
    Γ(M, U) →ₗ[R] ∀ a, A a := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  exact (π.restrictScalars R).comp ((torusExpansion R M i).restrictScalars R)

@[simp] theorem torusExpansionComponents_apply (x : Γ(M, U)) :
    torusExpansionComponents R i π x = π (torusExpansion R M i x) := by rfl

local notation "act" => fun a ↦ Module.compHom (A a) (algebraMap R[T;T⁻¹] R⸨X⸩)
local notation "J" => LinearMap.comp (LinearMap.restrictScalars R[T;T⁻¹] π)
  (torusExpansion R M i)

/-- The coefficient image is stable under the local variable in both directions. -/
@[simp] theorem unitX_smul_range_torusExpansionComponents :
    (unitX : R⸨X⸩ˣ) • Set.range (torusExpansionComponents R i π) =
      Set.range (torusExpansionComponents R i π) := by
  let := laurentModuleAt R M i
  let : ∀ a, Module R[T;T⁻¹] (A a) := act
  have (a : ι) := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ (A a)
  have (a : ι) := IsScalarTower.to₁₂₄ R R[T;T⁻¹] R⸨X⸩ (A a)
  exact ((LinearMap.range (J)).restrictScalars R
    |>.exists_restrictScalars_laurentPolynomial_iff).mp ⟨_, rfl⟩

/-- The Laurent series span of the components is exactly the image
of the punctured module, also for a proper image. -/
@[simp] theorem span_range_torusExpansionComponents :
    span R⸨X⸩ (Set.range (torusExpansionComponents R i π)) = LinearMap.range π := by
  let := laurentModuleAt R M i
  rw [← Submodule.span_eq (LinearMap.range π), LinearMap.coe_range,
    span_range_eq_span_range_comp_of_span_eq_top
      (isBaseChange_torusExpansion R M i).span_range_eq_top π]
  rfl

variable {π}

variable [Finite ι] [∀ a, Module R⟦X⟧ (A a)] [∀ a, IsScalarTower R⟦X⟧ R⸨X⸩ (A a)]
    {L : ∀ a, Submodule R⟦X⟧ (A a)} {K : ι → Type*}

/-- If the expansion covers all factors faithfully, membership tests
reaching arbitrarily deep in each factor detect tensors with arbitrary
coefficients. The individual projections may have kernels. -/
theorem iInf_iInf_range_lTensor_eq_bot_of_torusExpansion
    (hm : letI := laurentModuleAt R M i
      Module.Projective R[T;T⁻¹] Γ(M, U)) (hp : Function.Bijective π)
    (hL : ∀ a, (L a).FG) :
    letI := sectionsBaseModule R M U
    ∀ C : ∀ a, K a → Submodule R Γ(M, U),
      (∀ a (n : ℤ), ∃ k, ∀ x ∈ C a k,
        torusExpansionComponents R i π x a ∈ (unitX : R⸨X⸩ˣ) ^ n • L a) →
      ∀ (V : Type*) [AddCommMonoid V] [Module R V],
        ⨅ a, ⨅ k, LinearMap.range ((C a k).subtype.lTensor V) = ⊥ := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have : Module.Projective R[T;T⁻¹] Γ(M, U) := hm
  let : ∀ a, Module R[T;T⁻¹] (A a) := act
  have (a : ι) := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ (A a)
  have hj : IsBaseChange R⸨X⸩ (J) := by
    refine IsBaseChange.of_equiv (LinearEquiv.ofBijective π hp) fun x ↦ ?_
    rw [LinearEquiv.ofBijective_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      torusExpansion_apply]
  intro C hc V _ _
  exact hj.iInf_iInf_range_lTensor_eq_bot_of_laurentSeries hL C hc V

end TauCeti.AlgebraicGeometry.projectiveLine
