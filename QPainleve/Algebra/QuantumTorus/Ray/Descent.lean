/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.RingTheory.Flat.ModuleDescent.Hom
public import QPainleve.RingTheory.Flat.ModuleDescent.Submodule
import QPainleve.RingTheory.Flat.ModuleDescent.Filtered

/-! # Descent of equivariant ray rows -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2}

section

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {q : Sˣ}
    [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    {D : ModuleDescent R S M} {ρ : OrientedTorus o h q →ₐ[S] Module.End S M} {w : N}
    {U : ℤ → Submodule S M} (H : IsRayEquivariant ρ w U)

include H

/-- Stability under a coaction propagates along any character whose monomial
operator is compatible with the descent datum, even when the ray is not primitive. -/
theorem IsRayEquivariant.stable_add {n : ℤ} (hn : D.Stable (U n)) (χ : Dual ℤ N)
    (hχ : D.CompatibleHom D (ρ (of (ofAdd χ)))) : D.Stable (U (n + χ w)) := by
  rw [← (isRayEquivariant_def _ _ _).mp H χ n]
  exact hχ.stable_map hn

/-- On a primitive ray, checking one cut suffices for stability of the row
whenever every monomial operator is compatible with the descent datum. -/
theorem IsRayEquivariant.stable_of_apply (hw : IsPrimitive w)
    (hρ : ∀ χ : Dual ℤ N, D.CompatibleHom D (ρ (of (ofAdd χ)))) {n : ℤ}
    (hn : D.Stable (U n)) (k : ℤ) : D.Stable (U k) := by
  obtain ⟨χ, hχ⟩ := isPrimitive_def.mp hw
  simpa only [LinearMap.smul_apply, hχ, smul_eq_mul, mul_one, add_sub_cancel] using
    H.stable_add hn ((k - n) • χ) (hρ ((k - n) • χ))

end

end QPainleve.IntegralTorus
