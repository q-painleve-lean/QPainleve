/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range

/-! # Splitting a submodule by two intersections -/

public section

namespace Submodule

/-- Two steps induced on a submodule span it precisely when the two
intersections span it in the ambient module. -/
theorem sup_comap_subtype_eq_top_iff {R N : Type*} [Semiring R] [AddCommMonoid N]
    [Module R N] {S P Q : Submodule R N} :
    P.comap S.subtype ⊔ Q.comap S.subtype = ⊤ ↔ S ⊓ P ⊔ S ⊓ Q = S := by
  rw [← (map_injective_of_injective S.injective_subtype).eq_iff, map_sup,
    map_comap_subtype, map_comap_subtype, map_top, range_subtype]

end Submodule
