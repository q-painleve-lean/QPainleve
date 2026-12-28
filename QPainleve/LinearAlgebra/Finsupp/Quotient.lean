/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Projection

/-! # Quotienting finitely supported functions by a support condition -/

public noncomputable section

open Submodule

namespace Finsupp

variable {ι R M : Type*}

/-- A partition of the coordinates splits the module of finitely supported functions. -/
theorem isCompl_supported_of_isCompl [Semiring R] [AddCommMonoid M] [Module R M]
    {s t : Set ι} (h : IsCompl s t) :
    IsCompl (supported M R s) (supported M R t) :=
  ⟨disjoint_supported_supported h.disjoint, codisjoint_supported_supported h.codisjoint⟩

variable [Ring R] [AddCommGroup M] [Module R M] {s t : Set ι}

/-- The quotient by the functions supported in the first part of a partition
is the module of finitely supported functions on the second part. -/
def quotientSupportedEquiv (h : IsCompl s t) :
    ((ι →₀ M) ⧸ supported M R s) ≃ₗ[R] (t →₀ M) :=
  quotientEquivOfIsCompl _ _ (isCompl_supported_of_isCompl h) ≪≫ₗ supportedEquivFinsupp t

@[simp] theorem quotientSupportedEquiv_mk_apply (h : IsCompl s t) (x : ι →₀ M) (i : t) :
    quotientSupportedEquiv (R := R) h (Submodule.Quotient.mk x) i = x i := by
  let e := quotientEquivOfIsCompl (supported M R s) (supported M R t)
    (isCompl_supported_of_isCompl h)
  let y := e (Submodule.Quotient.mk x)
  have he : (y.val - x) ∈ supported M R s :=
    (Submodule.Quotient.eq _).mp
      (mk_quotientEquivOfIsCompl_apply (isCompl_supported_of_isCompl h) _)
  have hz := (mem_supported' R _).mp he i.val (fun hi ↦ Set.disjoint_left.mp h.disjoint hi i.prop)
  exact sub_eq_zero.mp hz

@[simp] theorem quotientSupportedEquiv_symm_apply (h : IsCompl s t) [DecidablePred (· ∈ t)]
    (x : t →₀ M) :
    (quotientSupportedEquiv (R := R) h).symm x = Submodule.Quotient.mk x.extendDomain := by
  apply (quotientSupportedEquiv (R := R) h).symm_apply_eq.mpr
  ext i
  rw [quotientSupportedEquiv_mk_apply, extendDomain_apply, dite_eq_left i.property]

end Finsupp
