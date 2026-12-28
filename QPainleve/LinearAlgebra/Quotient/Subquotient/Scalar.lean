/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.End.Basic

/-! # Shifting the operator on an interval by a scalar -/

public section

open LinearMap Module

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {U V : Submodule R M} (hv : V ≤ V.comap T) (hu : U ≤ U.comap T) (a : R)

namespace Subquotient

/-- The shifted endomorphism induces the shift of the induced endomorphism. -/
theorem map_sub_smul_one :
    Subquotient.map (T - a • 1)
      (by simpa only [Algebra.algebraMap_eq_smul_one] using le_comap_sub_algebraMap hv a)
      (by simpa only [Algebra.algebraMap_eq_smul_one] using le_comap_sub_algebraMap hu a) =
      Subquotient.map T hv hu - a • 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    map_mk, ← Quotient.mk_smul, ← Quotient.mk_sub]
  rfl

end Subquotient

end Submodule
