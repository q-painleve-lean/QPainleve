/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.FilteredMap
public import QPainleve.Algebra.Module.LinearMap.Rescale
import TauCeti.Algebra.Group.Action.Basic

/-!
# Rescaling the parameter on a completed module

A coefficient-linear map rescaling the parameter preserves the principal
filtration. Its extension satisfies the same rescaling rule, even if
the operator is not invertible on the original module.
-/

public noncomputable section

open AdicCompletion

namespace LinearMap

variable {R S M N : Type*} [Semiring R] [CommRing S] [SMul R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {z : S} {c : R}

local instance : SMulCommClass S R N := TauCeti.smulCommClass_of_isScalarTower S

local notation "I" => Ideal.span (singleton z : Set S)

variable {f : M →ₗ[R] N} (h : ∀ x, f (z • x) = c • z • f x)

include h

/-- The extension obeys the same rescaling rule on the formal module. -/
theorem mapFiltered_smul_of_rescale (x : AdicCompletion I M) :
    mapFiltered f (LinearMap.mem_pow_smul_top_of_rescale h) (z • x) =
      c • z • mapFiltered f (LinearMap.mem_pow_smul_top_of_rescale h) x := by
  apply AdicCompletion.ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have he : (z • x).val n = Submodule.Quotient.mk (z • y) := by
    rw [val_smul_apply, Submodule.Quotient.mk_smul, hy]
  rw [val_mapFiltered_of_eq _ _ he, val_smul_apply, val_smul_apply,
    val_mapFiltered_of_eq _ _ hy.symm, h, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]

end LinearMap
