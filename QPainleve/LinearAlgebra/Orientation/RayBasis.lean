/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Orientation.IntersectionForm

/-! # Coordinates adapted to a ray and a degree-one functional -/

public noncomputable section

open Module

namespace Orientation

variable {N : Type*} [AddCommGroup N] (o : Orientation ℤ N (Fin 2)) {v w : N}

/-- Two elements pairing to one form a positive integral basis, without any
separate freeness or rank assumption. -/
theorem exists_basis_of_intersectionForm_eq_one (hw : o.intersectionForm v w = 1) :
    ∃ b : Basis (Fin 2) ℤ N, b.orientation = o ∧ b 0 = v ∧ b 1 = w := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ N) with h | h
  · simp [o.intersectionForm_of_isEmpty h] at hw
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq h
  rw [o.intersectionForm_apply_eq_det he] at hw
  have hb := (e.is_basis_iff_det (v := ![v, w])).mpr (hw.symm ▸ isUnit_one)
  let b := Basis.mk hb.1 hb.2.ge
  have heq : ⇑b = ![v, w] := Basis.coe_mk _ _
  refine ⟨b, ?_, by rw [heq]; rfl, by rw [heq]; rfl⟩
  rw [← he, eq_comm, Basis.orientation_eq_iff_det_pos, heq, hw]
  exact zero_lt_one

variable [Free ℤ N] (h : finrank ℤ N = 2) {m : Dual ℤ N}

/-- The vector dual to the boundary character in coordinates with first
coordinate m. The sign is forced by the order of the determinant. -/
def transverse (m : Dual ℤ N) : N := -(o.intersectionFormEquiv h).symm m

@[simp] theorem intersectionForm_transverse (m : Dual ℤ N) (v : N) :
    o.intersectionForm v (o.transverse h m) = m v := by
  rw [transverse, map_neg, o.intersectionForm_swap _ v,
    o.intersectionForm_intersectionFormEquiv_symm, neg_neg]

@[simp] theorem apply_transverse (m : Dual ℤ N) : m (o.transverse h m) = 0 := by
  rw [← o.intersectionForm_transverse h m (o.transverse h m), o.intersectionForm_self]

/-- The second coordinate of a positive basis is a degree-one
complement to the first coordinate in the transverse construction. -/
theorem coord_one_transverse_coord_zero {b : Basis (Fin 2) ℤ N}
    (hb : b.orientation = o) : b.coord 1 (o.transverse h (b.coord 0)) = 1 := by
  have he := o.intersectionForm_transverse h (b.coord 0) (b 0)
  rw [o.intersectionForm_apply_of_orientation_eq hb] at he
  simpa [Basis.coord_apply] using he

/-- Evaluating a character on the dual of another character agrees with
evaluating the second character on the transverse vector of the first. -/
theorem apply_intersectionFormEquiv_symm (x y : Dual ℤ N) :
    x ((o.intersectionFormEquiv h).symm y) = y (o.transverse h x) := by
  rw [← o.intersectionForm_transverse h x, o.intersectionForm_intersectionFormEquiv_symm]

/-- A character taking value one on the transverse vector is the intersection
form of a vector on which the original character takes value one. -/
theorem exists_apply_eq_one_and_intersectionForm_eq {x y : Dual ℤ N}
    (hy : y (o.transverse h x) = 1) :
    ∃ w : N, x w = 1 ∧ o.intersectionForm w = y :=
  ⟨(o.intersectionFormEquiv h).symm y, (o.apply_intersectionFormEquiv_symm h x y).trans hy,
    o.intersectionForm_intersectionFormEquiv_symm h y⟩

/-- A character whose transverse vector admits a degree-one dual functional is primitive. -/
theorem isPrimitive_of_apply_transverse_eq_one {x y : Dual ℤ N}
    (hy : y (o.transverse h x) = 1) : TauCeti.IsPrimitive x :=
  TauCeti.isPrimitive_def.mpr
    ⟨Dual.eval ℤ N ((o.intersectionFormEquiv h).symm y),
      (o.apply_intersectionFormEquiv_symm h x y).trans hy⟩

/-- Ray and transverse vector, dual to the degree-one and boundary characters. -/
def rayBasis (hm : m v = 1) : Basis (Fin 2) ℤ N :=
  (o.exists_basis_of_intersectionForm_eq_one
    ((o.intersectionForm_transverse h m v).trans hm)).choose

private theorem rayBasis_spec (hm : m v = 1) :
    (o.rayBasis h hm).orientation = o ∧ o.rayBasis h hm 0 = v ∧
      o.rayBasis h hm 1 = o.transverse h m :=
  (o.exists_basis_of_intersectionForm_eq_one
    ((o.intersectionForm_transverse h m v).trans hm)).choose_spec

@[simp] theorem rayBasis_orientation (hm : m v = 1) : (o.rayBasis h hm).orientation = o :=
  (o.rayBasis_spec h hm).1

@[simp] theorem rayBasis_zero (hm : m v = 1) : o.rayBasis h hm 0 = v :=
  (o.rayBasis_spec h hm).2.1

@[simp] theorem rayBasis_one (hm : m v = 1) : o.rayBasis h hm 1 = o.transverse h m :=
  (o.rayBasis_spec h hm).2.2

theorem dual_decomposition (hm : m v = 1) (n : Dual ℤ N) :
    n = n v • m + n (o.transverse h m) • o.intersectionForm v := by
  apply (Basis.characterCoordinates (o.rayBasis h hm)).injective
  simp [hm]

include h in
/-- All characters with the same value on the ray form a single free
orbit of the boundary lattice. -/
theorem existsUnique_boundary_shift (hm : m v = 1) (a b : Dual ℤ N) (hab : a v = b v) :
    ∃! k : ℤ, b = a + k • o.intersectionForm v := by
  refine ⟨b (o.transverse h m) - a (o.transverse h m), ?_, ?_⟩
  · have eq := o.dual_decomposition h hm (b - a)
    simp only [LinearMap.sub_apply, hab, sub_self, zero_smul, zero_add] at eq
    exact (sub_eq_iff_eq_add'.mp eq)
  · intro k hk
    simp [hk, hm]

end Orientation
