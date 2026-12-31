/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Splitting a submodule by two intersections -/

public section

open Module

namespace Submodule

/-- Two steps induced on a submodule span it precisely when the two
intersections span it in the ambient module. -/
theorem sup_comap_subtype_eq_top_iff {R N : Type*} [Semiring R] [AddCommMonoid N]
    [Module R N] {S P Q : Submodule R N} :
    P.comap S.subtype ⊔ Q.comap S.subtype = ⊤ ↔ S ⊓ P ⊔ S ⊓ Q = S := by
  rw [← (map_injective_of_injective S.injective_subtype).eq_iff, map_sup,
    map_comap_subtype, map_comap_subtype, map_top, range_subtype]

/-- Vanishing of the dimension correction for a pair of induced steps. -/
theorem finrank_quotient_sup_comap_subtype_eq_zero_iff {K N : Type*}
    [Ring K] [IsDomain K] [StrongRankCondition K] [AddCommGroup N] [Module K N]
    {S P Q : Submodule K N}
    [Module.Finite K (S ⧸ (P.comap S.subtype ⊔ Q.comap S.subtype))]
    [Module.IsTorsionFree K (S ⧸ (P.comap S.subtype ⊔ Q.comap S.subtype))] :
    finrank K (S ⧸ (P.comap S.subtype ⊔ Q.comap S.subtype)) = 0 ↔
      S ⊓ P ⊔ S ⊓ Q = S := by
  rw [finrank_zero_iff, Quotient.subsingleton_iff, sup_comap_subtype_eq_top_iff]

end Submodule
