/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic

/-! # Primitive characters of reflexive integer modules -/

public section

open Module TauCeti

/-- On a reflexive integer module, a primitive character takes the value one,
and conversely. -/
theorem Module.Dual.isPrimitive_iff_exists_apply_eq_one {M : Type*} [AddCommGroup M]
    [IsReflexive ℤ M] {x : Dual ℤ M} : IsPrimitive x ↔ ∃ w, x w = 1 := by
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := isPrimitive_def.mp hx
    exact ⟨(evalEquiv ℤ M).symm f, by simpa using hf⟩
  · rintro ⟨w, hw⟩
    exact isPrimitive_def.mpr ⟨Dual.eval ℤ M w, hw⟩
