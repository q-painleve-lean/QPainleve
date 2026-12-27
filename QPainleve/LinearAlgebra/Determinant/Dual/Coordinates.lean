/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import QPainleve.LinearAlgebra.Determinant.Dual.Basic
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

/-- Complements with the same unit determinant differ by a shear. -/
theorem dual_det_eq_iff_exists_eq_add_smul (h : IsUnit (e.dualBasis.det ![x, y]))
    (z : Dual R N) : e.dualBasis.det ![x, z] = e.dualBasis.det ![x, y] ↔
      ∃ n : R, z = y + n • x := by
  constructor
  · intro hz
    let := Module.Free.of_basis e.dualBasis
    obtain hR | hR := subsingleton_or_nontrivial R
    · have := Module.subsingleton R N
      exact ⟨0, Subsingleton.elim _ _⟩
    have hd : finrank R (Dual R N) = 2 := by
      rw [finrank_eq_card_basis e.dualBasis, Fintype.card_fin]
    have he := e.dualBasis.det.smul_add_smul_eq_smul_of_finrank_eq_two hd x y z
    obtain ⟨u, hu⟩ := h
    refine ⟨(u⁻¹ : Rˣ) * e.dualBasis.det ![z, y], ?_⟩
    rw [hz, ← hu, add_comm] at he
    rw [← u.isUnit.smul_left_cancel, smul_add, ← he, ← mul_smul, Units.mul_inv_cancel_left]
  · rintro ⟨n, rfl⟩
    rw [← e.dualBasis.detDualEquiv_apply, map_add, map_smul, e.dualBasis.detDualEquiv_self,
      smul_zero, add_zero, e.dualBasis.detDualEquiv_apply]

/-- The determinant times the signed boundary functional in any two coordinates. -/
theorem dual_det_smul_detDualEquiv (x y : Dual R N) (v : N) :
    e.dualBasis.det ![x, y] • e.detDualEquiv v = (-y v) • x + (x v) • y := by
  apply LinearMap.ext
  intro u
  have he := e.dualBasis_det_mul_det ![x, y] ![v, u]
  rw [Matrix.det_fin_two] at he
  rw [LinearMap.smul_apply, smul_eq_mul, e.detDualEquiv_apply, he]
  simp
  ring

/-- In a positive character pair the signed boundary character has coordinates `(-a,b)`. -/
theorem detDualEquiv_eq_of_dual_det_one (h : e.dualBasis.det ![x, y] = 1) (v : N) :
    e.detDualEquiv v = (-y v) • x + (x v) • y := by
  rw [← e.dual_det_smul_detDualEquiv x y v, h, one_smul]

/-- The second coordinate distinguishes vectors in the kernel of the first. -/
theorem eq_of_vertical_of_apply_eq (h : IsUnit (e.dualBasis.det ![x, y]))
    {v w : N} (hv : x v = 0) (hw : x w = 0) (he : y v = y w) : v = w := by
  apply e.detDualEquiv.injective
  rw [← h.smul_left_cancel, e.dual_det_smul_detDualEquiv, e.dual_det_smul_detDualEquiv,
    hv, hw, he]

end Coordinates

variable (e : Basis (Fin 2) ℤ N) {x y : Dual ℤ N}

/-- Primitivity in any unimodular character pair is coprimality of the two evaluations. -/
theorem isPrimitive_iff_isCoprime_apply (h : IsUnit (e.dualBasis.det ![x, y])) {v : N} :
    IsPrimitive v ↔ IsCoprime (x v) (y v) := by
  let := Module.Free.of_basis e
  let := Module.Finite.of_basis e
  obtain ⟨hli, hsp⟩ := e.dualBasis.is_basis_iff_det.mpr h
  let b := Basis.mk hli hsp.ge
  rw [← (Module.evalEquiv ℤ N).isPrimitive_iff, b.dualBasis.isPrimitive_iff_isCoprime_repr]
  simp [b, Module.evalEquiv_apply]

/-- A primitive vertical ray has one of the two allowed signs. -/
theorem eq_one_or_neg_one_of_vertical (h : IsUnit (e.dualBasis.det ![x, y]))
    {v : N} (hv : IsPrimitive v) (hx : x v = 0) : y v = 1 ∨ y v = -1 := by
  have hc := (e.isPrimitive_iff_isCoprime_apply h).mp hv
  rwa [hx, isCoprime_zero_left, Int.isUnit_iff] at hc

end Module.Basis
