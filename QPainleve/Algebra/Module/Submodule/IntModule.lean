/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.NatInt

/-! # Additive inverses in submodules over semirings -/

public section

namespace Submodule

variable {R W : Type*} [Semiring R] [AddCommGroup W] [Module R W]
    (S : Submodule R W) [Module ℤ S]

/-- A semiring submodule need not be closed under negation. An integer action
on its additive monoid suffices. Use the inherited operations so the usual
group structure on a submodule over a ring agrees definitionally. -/
abbrev addCommGroupOfIntModule : AddCommGroup S := by
  letI : AddCommGroup S := Module.addCommMonoidToAddCommGroup ℤ
  let A : AddSubgroup W :=
    { S.toAddSubmonoid with
      neg_mem' := fun {x} hx ↦ by
        let y : S := ⟨x, hx⟩
        change -S.subtype y ∈ S
        rw [← map_neg]
        exact (-y).property }
  exact A.toAddCommGroup

end Submodule
