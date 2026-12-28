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

/-- The two primitive rays in the kernel of a primitive character. -/
theorem eq_transverse_or_neg_of_apply_eq_zero {N : Type*} [AddCommGroup N] [Free ℤ N]
    (o : Orientation ℤ N (Fin 2)) (h : finrank ℤ N = 2)
    {x : Dual ℤ N} {w v : N} (hw : x w = 1) (hv : IsPrimitive v) (hx : x v = 0) :
    v = o.transverse h x ∨ v = -o.transverse h x := by
  have ht := o.isPrimitive_of_intersectionForm_eq_one_right
    ((o.intersectionForm_transverse h x w).trans hw)
  apply (Slope.mk_eq_mk_iff hv ht).mp
  rw [← Slope.distance_eq_zero_iff h, o.slope_distance_mk_mk, o.intersectionForm_transverse,
    hx, Int.natAbs_zero]

end Orientation
