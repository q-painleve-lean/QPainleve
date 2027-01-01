/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Primitive
import QPainleve.LinearAlgebra.Dual.HalfSpace

/-! # A primitive integral character transverse to a finite family -/

public section

open TauCeti

namespace Module.Dual

/-- One primitive character is nonzero on every member of any finite
family of nonzero vectors. This also covers the empty family. -/
theorem exists_isPrimitive_forall_apply_ne_zero {ι M : Type*} [Finite ι] [AddCommGroup M]
    [Nontrivial M] [Module.Projective ℤ M] {v : ι → M} (hv : ∀ i, v i ≠ 0) :
    ∃ x : Dual ℤ M, IsPrimitive x ∧ ∀ i, x (v i) ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let w : Option ι → M := (Option.elim · m v)
  have hw : ∀ i, w i ≠ 0
    | none => hm
    | some i => hv i
  obtain ⟨x, hx⟩ := exists_forall_apply_ne_zero_of_projective ℤ hw
  obtain ⟨d, y, hy, rfl⟩ := exists_eq_smul_isPrimitive
    (show x ≠ 0 from fun h ↦ hx none (by rw [h]; rfl))
  refine ⟨y, hy, fun i h ↦ hx (some i) ?_⟩
  change d • y (v i) = 0
  rw [h, smul_zero]

end Module.Dual
