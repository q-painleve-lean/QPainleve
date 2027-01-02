/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Expanding torus sections into formal factors at one end

Composing the punctured formal expansion at one end with a Laurent-series
linear map preserves shift stability, spans the image over Laurent series,
and realizes any bijective comparison as a Laurent-polynomial base change.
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
    {N : Type*} [AddCommGroup N] [Module R N] [Module R⸨X⸩ N] [IsScalarTower R R⸨X⸩ N]
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] N)

/-- Coefficient-linear expansion of torus sections into formal factors. -/
def torusExpansionComponents :
    letI := sectionsBaseModule R M U
    Γ(M, U) →ₗ[R] N := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  exact (π.restrictScalars R).comp ((torusExpansion R M i).restrictScalars R)

@[simp] theorem torusExpansionComponents_apply (x : Γ(M, U)) :
    torusExpansionComponents R i π x = π (torusExpansion R M i x) := by rfl

/-- The coefficient image is stable under the local variable in both directions. -/
@[simp] theorem unitX_smul_range_torusExpansionComponents :
    (unitX : R⸨X⸩ˣ) • Set.range (torusExpansionComponents R i π) =
      Set.range (torusExpansionComponents R i π) := by
  let := laurentModuleAt R M i
  rw [show Set.range (torusExpansionComponents R i π) = π '' Set.range (torusExpansion R M i)
    from Set.range_comp π (torusExpansion R M i),
    ← Set.image_smul_comm π _ _ (fun x ↦ π.map_smul_of_tower _ x),
    unitX_smul_range_torusExpansion]

/-- The Laurent series span of the components is exactly the image
of the punctured module, also for a proper image. -/
@[simp] theorem span_range_torusExpansionComponents :
    span R⸨X⸩ (Set.range (torusExpansionComponents R i π)) = LinearMap.range π := by
  let := laurentModuleAt R M i
  rw [← Submodule.span_eq (LinearMap.range π), LinearMap.coe_range,
    span_range_eq_span_range_comp_of_span_eq_top
      (isBaseChange_torusExpansion R M i).span_range_eq_top π]
  rfl

/-- A bijective Laurent-series comparison of the punctured expansion makes
`torusExpansionComponents` the restriction of a Laurent-polynomial base change. -/
theorem exists_isBaseChange_torusExpansionComponents
    [Module R[T;T⁻¹] N] [IsScalarTower R R[T;T⁻¹] N] [IsScalarTower R[T;T⁻¹] R⸨X⸩ N]
    (hp : Function.Bijective π) :
    letI := laurentModuleAt R M i
    letI := sectionsBaseModule R M U
    letI := isScalarTower_laurentModule R M i
    ∃ f : Γ(M, U) →ₗ[R[T;T⁻¹]] N,
      IsBaseChange R⸨X⸩ f ∧ torusExpansionComponents R i π = f.restrictScalars R := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  let f := (π.restrictScalars R[T;T⁻¹]).comp (torusExpansion R M i)
  refine ⟨f, ((isBaseChange_torusExpansion R M i).bijective_iff_of_comp_eq π
    (g := f) (fun _ ↦ rfl)).mp hp, ?_⟩
  exact LinearMap.ext fun x ↦ torusExpansionComponents_apply R i π x

/-- Expanding torus sections into the factors at one end spans their product
over Laurent series, even when the end predicate reindexes the fibre. -/
theorem span_range_pi_torusExpansionComponents {ι : Fin 2 → Type*}
    {A : ∀ k, ι k → Type*} [∀ k j, AddCommGroup (A k j)]
    [∀ k j, Module R (A k j)] [∀ k j, Module R⸨X⸩ (A k j)]
    [∀ k j, IsScalarTower R R⸨X⸩ (A k j)]
    {M : (projectiveLine R).Modules} (i : Fin 2)
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] ∀ j, A i j)
    (hπ : Function.Surjective π) {p : (Σ k, ι k) → Prop} (hp : ∀ b, p b ↔ b.1 = i)
    (f : ∀ b : Subtype p, letI := sectionsBaseModule R M U; Γ(M, U) →ₗ[R] A b.val.1 b.val.2)
    (hf : ∀ (j : ι i) (x : Γ(M, U)),
      f ⟨⟨i, j⟩, (hp ⟨i, j⟩).mpr rfl⟩ x = π (torusExpansion R M i x) j) :
    letI := sectionsBaseModule R M U
    span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun b : Subtype p ↦ A b.val.1 b.val.2) f)) = ⊤ := by
  let := sectionsBaseModule R M U
  let e : ι i ≃ Subtype p := (Equiv.sigmaSubtype i).symm.trans
    (Equiv.subtypeEquivRight fun b ↦ (hp b).symm)
  let g := LinearEquiv.piCongrLeft R⸨X⸩ (fun b : Subtype p ↦ A b.val.1 b.val.2) e
  apply Submodule.map_injective_of_injective g.symm.injective
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr g.symm.surjective,
    Submodule.map_span, ← Set.range_comp]
  refine Eq.trans ?_ ((span_range_torusExpansionComponents R i π).trans
    (LinearMap.range_eq_top.mpr hπ))
  congr 2
  funext x j
  exact hf j x

end TauCeti.AlgebraicGeometry.projectiveLine
