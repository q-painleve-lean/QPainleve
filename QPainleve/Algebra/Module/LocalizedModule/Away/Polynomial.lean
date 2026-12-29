/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Module.AEval
public import QPainleve.Algebra.Module.LocalizedModule.Away.Submodule
import TauCeti.Algebra.Module.LocalizedModule.Map

/-! # Localizing a polynomial evaluation module at the variable -/

public section

open Polynomial Module

variable {K R M N : Type*} [CommSemiring K]

variable [CommSemiring R] [Algebra K R]
    [AddCommMonoid M] [AddCommMonoid N] [Module K M] [Module K N]
    [Module R M] [Module R N] [IsScalarTower K R M] [IsScalarTower K R N]

/-- Localization at a scalar can be computed over the polynomial ring by
inverting the variable. The ground algebra need not be a field. -/
theorem IsLocalizedModule.away_X_iff_of_aeval (r : R) {s : End K M} {t : End K N}
    (hs : s = Algebra.lsmul K K M r) (ht : t = Algebra.lsmul K K N r)
    (f : AEval' s →ₗ[K[X]] AEval' t) (g : M →ₗ[R] N)
    (h : ∀ x, f (AEval'.of s x) = AEval'.of t (g x)) :
    IsLocalizedModule.Away X f ↔ IsLocalizedModule.Away r g := by
  have he := IsLocalizedModule.iff_of_bijective_semilinearMap (.powers X) f g
    (AEval'.ofSymmSemilinear r hs) (AEval'.ofSymmSemilinear r ht)
    (by
      rw [funext (AEval'.ofSymmSemilinear_apply r hs)]
      exact (AEval'.of s).symm.bijective)
    (by
      rw [funext (AEval'.ofSymmSemilinear_apply r ht)]
      exact (AEval'.of t).symm.bijective)
    (fun x ↦ by
      rw [AEval'.ofSymmSemilinear_apply, AEval'.ofSymmSemilinear_apply]
      exact congrArg (AEval'.of t).symm (h ((AEval'.of s).symm x)))
  rw [Submonoid.map_powers, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X] at he
  exact he

/-- Membership of an original element in the localization of a polynomial
submodule is eventual membership under iteration of the endomorphism. -/
theorem LinearMap.mem_localized₀_iff_of_aeval {K M N : Type*} [CommSemiring K]
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K[X] N] {s : End K M}
    (f : AEval' s →ₗ[K[X]] N) [IsLocalizedModule.Away X f]
    (P : Submodule K[X] (AEval' s)) (x : M) :
    f (AEval'.of s x) ∈ P.localized₀ (.powers X) f ↔
      ∃ n : ℕ, AEval'.of s ((s ^ n) x) ∈ P := by
  rw [f.mem_localized₀_iff_of_away]
  simp only [AEval'.X_pow_smul_of, Module.End.smul_def]
