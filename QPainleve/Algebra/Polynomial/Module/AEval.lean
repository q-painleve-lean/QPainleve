/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Maps between polynomial evaluation modules

An intertwiner of endomorphisms induces a polynomial-linear map with the
same underlying function.
-/

public section

open Polynomial

namespace Module.AEval'

variable {R L M N : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {s : End R L} {t : End R M} {u : End R N}

/-- Regard an intertwiner as a linear map over the polynomial ring. -/
@[expose] noncomputable def map (f : L →ₗ[R] M) (hf : f ∘ₗ s = t ∘ₗ f) :
    AEval' s →ₗ[R[X]] AEval' t :=
  LinearMap.ofAEval s ((AEval'.of t).toLinearMap ∘ₗ f) fun x ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AEval'.X_smul_of]
    exact congrArg (AEval'.of t) (DFunLike.congr_fun hf x)

@[simp] theorem map_apply_of (f : L →ₗ[R] M) (hf : f ∘ₗ s = t ∘ₗ f) (x : L) :
    map f hf (of s x) = of t (f x) := rfl

@[simp] theorem map_id (s : End R L) :
    map (s := s) (t := s) LinearMap.id (by rw [LinearMap.id_comp, LinearMap.comp_id]) =
      LinearMap.id := rfl

theorem map_comp (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : f ∘ₗ s = t ∘ₗ f) (hg : g ∘ₗ t = u ∘ₗ g) :
    map (s := s) (t := u) (g ∘ₗ f)
      (by rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]) =
      map g hg ∘ₗ map f hf := rfl

end Module.AEval'

open Module

variable {K R M : Type*} [CommSemiring K] [Semiring R] [Algebra K R]
    [AddCommMonoid M] [Module K M] [Module R M] [IsScalarTower K R M]

/-- Forgetting the polynomial module structure is semilinear over evaluation
when the endomorphism is multiplication by a scalar. -/
@[expose] noncomputable def Module.AEval'.ofSymmSemilinear (r : R) {s : End K M}
    (hs : s = Algebra.lsmul K K M r) :
    AEval' s →ₛₗ[(aeval (R := K) r).toRingHom] M where
  toAddHom := (AEval'.of s).symm.toLinearMap.toAddHom
  map_smul' p x := by
    change (AEval'.of s).symm (p • x) = aeval r p • _
    rw [AEval'.of, AEval.of_symm_smul, hs, aeval_algHom_apply]
    rfl

@[simp] theorem Module.AEval'.ofSymmSemilinear_apply (r : R) {s : End K M}
    (hs : s = Algebra.lsmul K K M r) (x : AEval' s) :
    ofSymmSemilinear r hs x = (AEval'.of s).symm x := rfl
