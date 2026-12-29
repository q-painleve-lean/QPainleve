/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-! # Membership in a submodule localized away from a scalar -/

public section

/-- An original element lies in the localized submodule precisely when
some power of the inverted scalar carries it into the submodule. -/
theorem LinearMap.mem_localized₀_iff_of_away {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {r : R} (f : M →ₗ[R] N) [IsLocalizedModule.Away r f] (P : Submodule R M) (x : M) :
    f x ∈ P.localized₀ (.powers r) f ↔ ∃ n : ℕ, r ^ n • x ∈ P := by
  rw [← IsLocalizedModule.mk'_one (.powers r) f, Submodule.mk'_mem_localized₀_iff]
  exact Set.exists_subtype_range_iff (f := fun n : ℕ ↦ r ^ n) (p := fun z ↦ z.val • x ∈ P)
