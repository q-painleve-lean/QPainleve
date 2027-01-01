/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart

/-!
# Intertwining semilinear shifts on punctured factors

If the source projection is onto, the shift equation on a map of factors
can be read off from the images of actual torus sections.
-/

public section

open scoped LaurentSeries
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver

variable {M N : (projectiveLine R).Modules} (i : Fin 2)
    {A B : Type*} [AddCommMonoid A] [Module R⸨X⸩ A]
    [AddCommMonoid B] [Module R⸨X⸩ B]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A}
    {ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] B}

/-- Once the source shift is known on sections, a map induced on the
punctured factors is horizontal precisely when the projected target
sections satisfy the corresponding equation. -/
theorem semiconj_iff_of_comp_torusExpansionMap
    (hp : Function.Surjective π)
    {σ : R⸨X⸩ →+* R⸨X⸩} (F : A →ₛₗ[σ] A) (G : B →ₛₗ[σ] B)
    {shift : Γ(M, U(R)) → Γ(M, U(R))}
    (hF : ∀ x, π (torusExpansion R M i (shift x)) = F (π (torusExpansion R M i x)))
    {f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))}
    {c : A →ₗ[R⸨X⸩] B} (hc : c.comp π = ρ.comp (torusExpansionMap R i f)) :
    Function.Semiconj c F G ↔ ∀ x,
      ρ (torusExpansion R N i (f (shift x))) = G (ρ (torusExpansion R N i (f x))) := by
  have he (x : Γ(M, U(R))) :
      c (π (torusExpansion R M i x)) = ρ (torusExpansion R N i (f x)) := by
    rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply, torusExpansionMap_torusExpansion]
  refine (show Function.Semiconj c F G ↔ c.comp F = G.comp c by
    rw [LinearMap.ext_iff]; rfl).trans ?_
  rw [← LinearMap.cancel_right hp, eq_iff_comp_torusExpansion]
  simp only [LinearMap.comp_apply, ← hF, he]

end TauCeti.AlgebraicGeometry.projectiveLine
