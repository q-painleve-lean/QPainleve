/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-! # Restriction of exact pairs to a middle submodule -/

public section

open LinearMap

namespace Function.Exact

variable {R M N D : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid D] [Module R M] [Module R N] [Module R D]
    {T : D →ₗ[R] M} {f : M →ₗ[R] N} (he : Function.Exact T f)

include he

/-- Restricting the middle term of an exact pair to a submodule restricts
the left term to its full preimage. -/
theorem restrict_of_comap_eq {P : Submodule R D} {Q : Submodule R M} (h : Q.comap T = P) :
    Function.Exact (T.restrict (p := P) (q := Q) fun _ hx ↦ h.ge hx) (f.comp Q.subtype) := by
  rw [LinearMap.exact_iff, ker_comp, he.linearMap_ker_eq, range_restrict,
    ← h, Submodule.map_comap_eq, Submodule.comap_inf]
  simp

end Function.Exact
