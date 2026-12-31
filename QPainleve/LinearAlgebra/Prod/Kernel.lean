/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-! # Restricting paired maps to a kernel -/

public section

namespace LinearMap

/-- On the kernel of the first component, a pair factors through the second inclusion. -/
theorem inr_comp_restrict_ker {R M P Q : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] (f : M →ₗ[R] P) (g : M →ₗ[R] Q) :
    (inr R P Q).comp (g.comp f.ker.subtype) = (f.prod g).comp f.ker.subtype :=
  LinearMap.ext fun x ↦ Prod.ext (mem_ker.mp x.prop).symm rfl

end LinearMap
