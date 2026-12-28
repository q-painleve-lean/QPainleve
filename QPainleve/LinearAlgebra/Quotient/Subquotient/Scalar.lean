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

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {U V : Submodule R M} (hv : V ≤ V.comap T) (hu : U ≤ U.comap T) (a : R)

include hv in
/-- Stability is preserved by subtracting a scalar operator. -/
theorem le_comap_sub_smul_one : V ≤ V.comap (T - a • 1) :=
  fun _ hx ↦ V.sub_mem (hv hx) (V.smul_mem a hx)

namespace Subquotient

/-- The shifted endomorphism induces the shift of the induced endomorphism. -/
theorem map_sub_smul_one :
    Subquotient.map (T - a • 1) (le_comap_sub_smul_one hv a) (le_comap_sub_smul_one hu a) =
      Subquotient.map T hv hu - a • 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    map_mk, ← Quotient.mk_smul, ← Quotient.mk_sub]
  rfl

end Subquotient

end Submodule
