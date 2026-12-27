/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import QPainleve.LinearAlgebra.Determinant.Dual
import TauCeti.LinearAlgebra.Determinant.Dual
import TauCeti.LinearAlgebra.Alternating.TopDegree

/-!
# Signed coordinates in a positive dual pair

For a pair of characters of determinant one the determinant functional of a vector
has the two signed evaluations as its coordinates. This gives a coprimality test
for primitive vectors and a sign test on the kernel of the first character.
-/

public section

open Module TauCeti

namespace Module.Basis

variable {N : Type*} [AddCommGroup N]

section Coordinates

variable {R : Type*} [CommRing R] [Module R N] (e : Basis (Fin 2) R N)
    {x y : Dual R N}

/-- All positive complements of the same base character differ by a multiple of it. -/
theorem exists_eq_add_smul_of_dual_det_one (h : e.dualBasis.det ![x, y] = 1)
    {z : Dual R N} (hz : e.dualBasis.det ![x, z] = 1) :
    ∃ n : R, z = y + n • x := by
  let := Module.Free.of_basis e.dualBasis
  obtain hR | hR := subsingleton_or_nontrivial R
  · have := Module.subsingleton R N
    exact ⟨0, Subsingleton.elim _ _⟩
  have hd : finrank R (Dual R N) = 2 := by rw [finrank_eq_card_basis e.dualBasis, Fintype.card_fin]
  have he := e.dualBasis.det.smul_add_smul_eq_smul_of_finrank_eq_two hd x y z
  rw [h, hz, one_smul, one_smul, add_comm] at he
  exact ⟨_, he.symm⟩

/-- The signed boundary character in a positive pair of coordinates. -/
theorem detDualEquiv_eq_of_dual_det_one (h : e.dualBasis.det ![x, y] = 1) (v : N) :
    e.detDualEquiv v = (-y v) • x + (x v) • y := by
  apply LinearMap.ext
  intro u
  have he := e.dualBasis_det_mul_det ![x, y] ![v, u]
  rw [h, one_mul, Matrix.det_fin_two] at he
  rw [e.detDualEquiv_apply, he]
  simp
  ring

/-- The second coordinate distinguishes vectors in the kernel of the first. -/
theorem eq_of_vertical_of_apply_eq (h : e.dualBasis.det ![x, y] = 1)
    {v w : N} (hv : x v = 0) (hw : x w = 0) (he : y v = y w) : v = w := by
  apply e.detDualEquiv.injective
  rw [e.detDualEquiv_eq_of_dual_det_one h, e.detDualEquiv_eq_of_dual_det_one h, hv, hw, he]

end Coordinates

variable (e : Basis (Fin 2) ℤ N) {x y : Dual ℤ N}

/-- A primitive ray has coprime signed coordinates, including when one coordinate vanishes. -/
theorem isCoprime_apply_of_dual_det_one (h : e.dualBasis.det ![x, y] = 1)
    {v : N} (hv : IsPrimitive v) : IsCoprime (x v) (y v) := by
  obtain ⟨u, hu⟩ := e.surjective_detDualEquiv_of_isPrimitive hv 1
  refine ⟨y u, -x u, ?_⟩
  rw [e.detDualEquiv_eq_of_dual_det_one h] at hu
  simp at hu
  linear_combination hu

/-- A primitive vertical ray has one of the two allowed signs. -/
theorem eq_one_or_neg_one_of_vertical (h : e.dualBasis.det ![x, y] = 1)
    {v : N} (hv : IsPrimitive v) (hx : x v = 0) : y v = 1 ∨ y v = -1 := by
  have hc := e.isCoprime_apply_of_dual_det_one h hv
  rwa [hx, isCoprime_zero_left, Int.isUnit_iff] at hc

/-- Every primitive base character admits a positive complement. -/
theorem exists_dual_det_one (hx : IsPrimitive x) : ∃ y : Dual ℤ N, e.dualBasis.det ![x, y] = 1 := by
  obtain ⟨y, hy⟩ := e.dualBasis.surjective_detDualEquiv_of_isPrimitive hx 1
  exact ⟨y, (e.dualBasis.detDualEquiv_apply x y).symm.trans hy⟩

end Module.Basis
