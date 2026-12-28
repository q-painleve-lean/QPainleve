/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range

/-! # Mapping a submodule into the range -/

public section

namespace LinearMap

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] {P : Submodule R M} {Q : Submodule R N}

/-- The range restriction sends the source step into the induced target
step precisely when the original map preserves those steps. -/
@[simp] theorem map_rangeRestrict_le_comap_subtype_iff (f : M →ₗ[R] N) :
    P.map f.rangeRestrict ≤ Q.comap (range f).subtype ↔ P.map f ≤ Q := by
  rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp]
  rfl

end LinearMap
