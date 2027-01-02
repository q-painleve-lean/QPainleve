/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Shift.Basic
public import QPainleve.RingTheory.LaurentSeries.Rescale.Expansion

/-!
# Semilinear maps on the two punctured discs

The input uses the Laurent coordinate at zero. At each end its expansion
is semilinear in the local parameter, with multipliers `q` and `q⁻¹`.
The construction applies to all sheaves of modules.
-/

public noncomputable section

open scoped LaurentSeries TensorProduct
open AlgebraicGeometry CategoryTheory LaurentPolynomial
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

/-- Scalar extension in the local coordinate along the inclusion of Laurent
polynomials into Laurent series. -/
def semilinearTorusExpansion (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    torusExpansionModule R M i →ₛₗ[ρ] torusExpansionModule R N i := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  exact (semilinearTorusMapAt R q i f).baseChangeₛₗ (τ := ρ)
    (LaurentSeries.rescale_algebraMap_laurentPolynomial p)

@[simp↓] theorem semilinearTorusExpansion_tmul (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U))
    (a : R⸨X⸩) (x : Γ(M, U)) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt R N i
    semilinearTorusExpansion R q i f (a ⊗ₜ[R[T;T⁻¹]] x) =
      LaurentSeries.rescale p a ⊗ₜ[R[T;T⁻¹]] f x := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  rw [← semilinearTorusMapAt_apply R q i f]
  exact LinearMap.baseChangeₛₗ_tmul (τ := ρ) (semilinearTorusMapAt R q i f)
    (LaurentSeries.rescale_algebraMap_laurentPolynomial p) a x

@[simp↓] theorem semilinearTorusExpansion_torusExpansion (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U))
    (x : Γ(M, U)) :
    semilinearTorusExpansion R q i f (torusExpansion R M i x) = torusExpansion R N i (f x) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  rw [torusExpansion_apply, torusExpansion_apply, semilinearTorusExpansion_tmul, map_one]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- A bijection on Laurent sections gives a bijection on either punctured disc. -/
theorem bijective_semilinearTorusExpansion {f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)}
    (hf : Function.Bijective f) : Function.Bijective (semilinearTorusExpansion R q i f) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  have hb : Function.Bijective (semilinearTorusMapAt R q i f) := by
    rwa [funext (semilinearTorusMapAt_apply R q i f)]
  let e := LinearEquiv.ofBijective _ hb
  have he : e.toLinearMap = semilinearTorusMapAt R q i f := by ext; rfl
  rw [semilinearTorusExpansion, ← he]
  erw [← LinearEquiv.coe_baseChangeₛₗ, LinearEquiv.coe_toLinearMap]
  exact LinearEquiv.bijective _

/-- Characterization by compatibility with expansion of sections. -/
theorem eq_semilinearTorusExpansion_iff (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U))
    (g : torusExpansionModule R M i →ₛₗ[ρ] torusExpansionModule R N i) :
    g = semilinearTorusExpansion R q i f ↔
      ∀ x, g (torusExpansion R M i x) = torusExpansion R N i (f x) := by
  rw [eq_iff_comp_torusExpansion]
  simp only [semilinearTorusExpansion_torusExpansion]

section

variable {V : Type*} [AddCommMonoid V] [Module R⸨X⸩ V]

/-- A semilinear square between two punctured factors commutes exactly
when it commutes on the expansions of all torus sections. -/
theorem comp_semilinearTorusExpansion_eq_iff
    {W : Type*} [AddCommMonoid W] [Module R⸨X⸩ W]
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) (G : V →ₛₗ[ρ] W)
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] V)
    (ψ : torusExpansionModule R N i →ₗ[R⸨X⸩] W) :
    ψ.comp (semilinearTorusExpansion R q i f) = G.comp π ↔
      ∀ x, ψ (torusExpansion R N i (f x)) = G (π (torusExpansion R M i x)) := by
  rw [eq_iff_comp_torusExpansion]
  simp only [LinearMap.comp_apply, semilinearTorusExpansion_torusExpansion]

/-- Semiconjugacy on a punctured factor can be tested on sections. -/
theorem semiconj_semilinearTorusExpansion_iff (f : Γ(M, U) →ₛₗ[τ₀] Γ(M, U))
    (G : V →ₛₗ[ρ] V) (π : torusExpansionModule R M i →ₗ[R⸨X⸩] V) :
    Function.Semiconj π (semilinearTorusExpansion R q i f) G ↔
      ∀ x, π (torusExpansion R M i (f x)) = G (π (torusExpansion R M i x)) := by
  rw [← comp_semilinearTorusExpansion_eq_iff R q i f G π π, LinearMap.ext_iff]
  rfl

end

@[simp] theorem semilinearTorusExpansion_zero :
    semilinearTorusExpansion R q i (0 : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) = 0 := by
  rw [eq_comm, eq_semilinearTorusExpansion_iff]
  intro x
  simp only [LinearMap.zero_apply, map_zero]

@[simp] theorem semilinearTorusExpansion_add (f g : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    semilinearTorusExpansion R q i (f + g) =
      semilinearTorusExpansion R q i f + semilinearTorusExpansion R q i g := by
  rw [eq_comm, eq_semilinearTorusExpansion_iff]
  intro x
  simp only [semilinearTorusExpansion_torusExpansion, LinearMap.add_apply, map_add]

/-- The expanded operator factors through pullback followed by the expansion of
the linearization, with no change of frame. -/
theorem semilinearTorusExpansion_eq_comp (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    semilinearTorusExpansion R q i f =
      (torusExpansionMap R i (qShiftTorusLinearization R q f)).comp
        (semilinearTorusExpansion R q i (qShiftTorusSections R q M)) := by
  symm
  rw [eq_semilinearTorusExpansion_iff]
  intro x
  simp only [LinearMap.comp_apply, semilinearTorusExpansion_torusExpansion,
    torusExpansionMap_torusExpansion, qShiftTorusLinearization_apply]

/-- A commuting square of Laurent maps gives a commuting square on either disc. -/
theorem torusExpansionMap_comp_semilinearTorusExpansion
    {M' N' : (projectiveLine R).Modules}
    {f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)} {g : Γ(M', U) →ₛₗ[τ₀] Γ(N', U)}
    {u : Γ(M, U) →ₗ[Γ(P, U)] Γ(M', U)} {v : Γ(N, U) →ₗ[Γ(P, U)] Γ(N', U)}
    (h : ∀ x, v (f x) = g (u x)) :
    (torusExpansionMap R i v).comp (semilinearTorusExpansion R q i f) =
      (semilinearTorusExpansion R q i g).comp (torusExpansionMap R i u) := by
  rw [comp_semilinearTorusExpansion_eq_iff]
  intro x
  rw [torusExpansionMap_torusExpansion, torusExpansionMap_torusExpansion,
    semilinearTorusExpansion_torusExpansion, h]

/-- A commuting square can be checked at one end if expansion into the
final target is injective there. -/
theorem torusExpansionMap_comp_semilinearTorusExpansion_eq_iff
    {M' N' : (projectiveLine R).Modules}
    (hn : Function.Injective (torusExpansion R N' i))
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) (g : Γ(M', U) →ₛₗ[τ₀] Γ(N', U))
    (u : Γ(M, U) →ₗ[Γ(P, U)] Γ(M', U)) (v : Γ(N, U) →ₗ[Γ(P, U)] Γ(N', U)) :
    (torusExpansionMap R i v).comp (semilinearTorusExpansion R q i f) =
      (semilinearTorusExpansion R q i g).comp (torusExpansionMap R i u) ↔
      ∀ x, v (f x) = g (u x) := by
  refine ⟨fun h x ↦ hn ?_,
    torusExpansionMap_comp_semilinearTorusExpansion R q i⟩
  simpa only [LinearMap.comp_apply, semilinearTorusExpansion_torusExpansion,
    torusExpansionMap_torusExpansion] using DFunLike.congr_fun h (torusExpansion R M i x)

end TauCeti.AlgebraicGeometry.projectiveLine
