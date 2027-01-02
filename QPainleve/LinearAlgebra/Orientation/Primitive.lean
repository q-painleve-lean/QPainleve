/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Orientation.RayBasis
import TauCeti.LowDimTopology.DehnSurgery.Distance

/-! # Primitive vectors in the kernel of an integral character -/

public section

open Module TauCeti

namespace Orientation

/-- Two primitive vectors in an oriented rank-two lattice with zero intersection
number agree up to sign. -/
theorem eq_or_eq_neg_of_intersectionForm_eq_zero {N : Type*} [AddCommGroup N] [Free ℤ N]
    (o : Orientation ℤ N (Fin 2)) (h : finrank ℤ N = 2)
    {v w : N} (hv : IsPrimitive v) (hw : IsPrimitive w)
    (h0 : o.intersectionForm v w = 0) : v = w ∨ v = -w := by
  apply (Slope.mk_eq_mk_iff hv hw).mp
  rw [← Slope.distance_eq_zero_iff h, o.slope_distance_mk_mk, h0, Int.natAbs_zero]

/-- The two primitive rays in the kernel of a primitive character. -/
theorem eq_transverse_or_neg_of_apply_eq_zero {N : Type*} [AddCommGroup N] [Free ℤ N]
    (o : Orientation ℤ N (Fin 2)) (h : finrank ℤ N = 2)
    {x : Dual ℤ N} {w v : N} (hw : x w = 1) (hv : IsPrimitive v) (hx : x v = 0) :
    v = o.transverse h x ∨ v = -o.transverse h x := by
  have ht := o.isPrimitive_of_intersectionForm_eq_one_right
    ((o.intersectionForm_transverse h x w).trans hw)
  exact o.eq_or_eq_neg_of_intersectionForm_eq_zero h hv ht
    ((o.intersectionForm_transverse h x v).trans hx)

/-- A vector primitive when in the kernel has nonzero character value
if it lies on neither of the two transverse rays. -/
theorem apply_ne_zero_of_ne_transverse_of_ne_neg_transverse {N : Type*}
    [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2)) (h : finrank ℤ N = 2)
    {x : Dual ℤ N} {w v : N} (hw : x w = 1) (hv : x v = 0 → IsPrimitive v)
    (hi : v ≠ o.transverse h x) (hi' : v ≠ -o.transverse h x) : x v ≠ 0 :=
  fun h0 ↦ (o.eq_transverse_or_neg_of_apply_eq_zero h hw (hv h0) h0).elim hi hi'

end Orientation
