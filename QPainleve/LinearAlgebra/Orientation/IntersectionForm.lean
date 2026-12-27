/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Basis
public import TauCeti.LinearAlgebra.Orientation.IntersectionForm

/-!
# Duality of an oriented rank-two lattice

The intersection form represents every integral character by a unique lattice vector.
-/

public noncomputable section

open Module

namespace Orientation

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2)

/-- The determinant identifies the lattice with its dual. -/
def intersectionFormEquiv : N ≃ₗ[ℤ] Dual ℤ N :=
  LinearEquiv.ofBijective o.intersectionForm (o.bijective_intersectionForm h)

@[simp] theorem intersectionFormEquiv_apply (v : N) :
    intersectionFormEquiv o h v = o.intersectionForm v := by
  rw [intersectionFormEquiv, LinearEquiv.ofBijective_apply]

@[simp] theorem intersectionForm_intersectionFormEquiv_symm (m : Dual ℤ N) :
    o.intersectionForm ((o.intersectionFormEquiv h).symm m) = m := by
  rw [← intersectionFormEquiv_apply o h, LinearEquiv.apply_symm_apply]

@[simp] theorem intersectionFormEquiv_symm_intersectionForm (v : N) :
    (o.intersectionFormEquiv h).symm (o.intersectionForm v) = v := by
  rw [← intersectionFormEquiv_apply o h, LinearEquiv.symm_apply_apply]

end Orientation

namespace Module.Basis

variable {N : Type*} [AddCommGroup N] {o : Orientation ℤ N (Fin 2)} {b : Basis (Fin 2) ℤ N}

/-- The coordinates of the boundary character have the signs dictated by the orientation. -/
theorem characterCoordinates_boundary (hb : b.orientation = o) (v : N) :
    characterCoordinates b (o.intersectionForm v) = (-b.repr v 1, b.repr v 0) := by
  simp [o.intersectionForm_apply_of_orientation_eq hb]

end Module.Basis
