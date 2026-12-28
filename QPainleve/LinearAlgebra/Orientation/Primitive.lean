/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Orientation.RayBasis

/-! # Primitive vectors in the kernel of an integral character -/

public section

open Module TauCeti

namespace Orientation

/-- The two primitive rays in the kernel of a primitive character. -/
theorem eq_transverse_or_neg_of_apply_eq_zero {N : Type*} [AddCommGroup N] [Free ℤ N]
    (o : Orientation ℤ N (Fin 2)) (h : finrank ℤ N = 2)
    {x : Dual ℤ N} {w v : N} (hw : x w = 1) (hv : IsPrimitive v) (hx : x v = 0) :
    v = o.transverse h x ∨ v = -o.transverse h x := by
  have he := o.intersectionForm_smul_eq_sub w (o.transverse h x) v
  rw [o.intersectionForm_transverse, hw, one_smul, o.intersectionForm_transverse, hx,
    zero_smul, zero_sub, ← neg_smul] at he
  obtain ⟨s, hs⟩ := o.exists_intersectionForm_eq_one h hv
  rw [he, map_smul, smul_eq_mul] at hs
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hs with hh | hh
  · left
    rwa [hh.1, one_smul] at he
  · right
    rwa [hh.1, neg_one_smul] at he

end Orientation
