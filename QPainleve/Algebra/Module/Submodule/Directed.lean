/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Set.Finite.Lattice

/-! # Common bounds for finitely many increasing families of submodules -/

public section

namespace Submodule

variable {R M I J : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Finite I] [Preorder J] [IsDirectedOrder J] [Nonempty J]

/-- A directed union commutes with the intersection of finitely many increasing families.
The same upper bound works for every factor of the intersection. -/
theorem iSup_iInf_eq_iInf_iSup_of_monotone {P : J → I → Submodule R M} (h : Monotone P) :
    (⨆ j, ⨅ i, P j i) = ⨅ i, ⨆ j, P j i := by
  refine le_antisymm (iSup_iInf_le_iInf_iSup P) fun x hx ↦ ?_
  have he (i : I) : ∃ j, x ∈ P j i :=
    (mem_iSup_of_directed _ (show Monotone fun j ↦ P j i from fun _ _ e ↦ h e i).directed_le).mp
      ((mem_iInf _).mp hx i)
  choose j hj using he
  obtain ⟨b, hb⟩ := (Set.finite_range j).bddAbove
  exact mem_iSup_of_mem b ((mem_iInf _).mpr fun i ↦ h (hb (Set.mem_range_self i)) i (hj i))

end Submodule
