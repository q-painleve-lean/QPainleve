/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Filtered.Map
public import QPainleve.Algebra.Module.LinearMap.Rescale

/-!
# Rescaling the parameter on a completed module

A coefficient-linear map rescaling the parameter preserves the principal
filtration. Its extension satisfies the same rescaling rule, even if
the operator is not invertible on the original module.
-/

public noncomputable section

open AdicCompletion

namespace LinearMap

variable {R S T M N : Type*} [Semiring R] [CommRing S] [CommRing T] [SMul R S] [SMul R T]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    {I : Ideal S} {J : Ideal T} {z : S} {w : T} {c : R} {f : M →ₗ[R] N}

/-- The extension obeys the same rescaling rule on the formal modules.
Neither parameter has to generate its ideal of definition. -/
theorem mapFiltered_smul_of_rescale
    (hf : ∀ n : ℕ, ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x ∈ (J ^ n • ⊤ : Submodule T N))
    (h : ∀ x, f (z • x) = c • w • f x) (x : AdicCompletion I M) :
    mapFiltered f hf (z • x) = c • w • mapFiltered f hf x := by
  apply AdicCompletion.ext_of_val_mk x
  intro n y hy
  have he : (z • x).val n = Submodule.Quotient.mk (z • y) := by
    rw [val_smul_apply, Submodule.Quotient.mk_smul, hy]
  rw [val_mapFiltered_of_eq _ _ he, val_smul_apply, val_smul_apply,
    val_mapFiltered_of_eq _ _ hy, h, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]

end LinearMap
