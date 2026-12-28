/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-! # Shifting the operator on an interval by a scalar -/

public section

open LinearMap Module

namespace Submodule.Subquotient

/-- Restrict a distributive scalar action to the numerator to obtain
the induced action on a subquotient. -/
scoped instance (priority := low) distribSMulOfTower {R M S : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [SMul S R] [DistribSMul S M] [IsScalarTower S R M]
    (V : Submodule R M) : DistribSMul S V :=
  Function.Injective.distribSMul V.subtype.toAddMonoidHom V.subtype_injective fun _ _ ↦ rfl

variable {R M S : Type*} [Ring R] [AddCommGroup M] [Module R M] [SMul S R]
    [DistribSMul S M] [IsScalarTower S R M] [SMulCommClass R S M] {T : End R M}
    {U V : Submodule R M} (hv : V ≤ V.comap T) (hu : U ≤ U.comap T) (a : S)

/-- The shifted endomorphism induces the shift of the induced endomorphism. -/
theorem map_sub_smul_one :
    Subquotient.map (p := V) (q := U) (p' := V) (q' := U) (T - a • 1)
      (fun _ hx ↦ V.sub_mem (hv hx) (V.smul_of_tower_mem a hx))
      (fun _ hx ↦ U.sub_mem (hu hx) (U.smul_of_tower_mem a hx)) =
      Subquotient.map T hv hu - a • 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    map_mk, ← Quotient.mk_smul, ← Quotient.mk_sub]
  rfl

end Submodule.Subquotient
