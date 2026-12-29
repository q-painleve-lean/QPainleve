/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.Module.Primitive.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Determinant.Cons
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# The determinant pairing in rank two

The determinant in an ordered basis of size two gives a perfect alternating pairing and hence
identifies the module with its dual. The construction uses Tau Ceti's `MultilinearMap.toBilinMap`
and `Module.Basis.isPerfPair_of_isUnit_det`.
-/

public noncomputable section

namespace Module.Basis

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- The determinant in an ordered basis of size two identifies the module with its dual
by sending `h` to the linear functional `u ↦ b.det ![h, u]`. -/
def detDualEquiv (b : Basis (Fin 2) R N) : N ≃ₗ[R] Module.Dual R N := by
  let form := b.det.toMultilinearMap.toBilinMap
  have hmatrix : LinearMap.toMatrix₂ b b form = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [form, LinearMap.toMatrix₂_apply, Basis.det_apply, Basis.toMatrix_apply,
        Matrix.det_fin_two]
  letI : form.IsPerfPair := b.isPerfPair_of_isUnit_det b form (by
    simp [hmatrix, Matrix.det_fin_two_of])
  exact form.toPerfPair

@[simp]
theorem detDualEquiv_apply (b : Basis (Fin 2) R N) (h u : N) :
    b.detDualEquiv h u = b.det ![h, u] := by
  simp only [detDualEquiv, LinearMap.toPerfPair_apply, MultilinearMap.toBilinMap_apply,
    AlternatingMap.coe_multilinearMap]

/-- Two vectors with unit determinant, in the given order, form a basis. -/
theorem exists_basis_of_isUnit_detDualEquiv (b : Basis (Fin 2) R N) {x y : N}
    (h : IsUnit (b.detDualEquiv x y)) :
    ∃ c : Basis (Fin 2) R N, c 0 = x ∧ c 1 = y := by
  rw [detDualEquiv_apply] at h
  obtain ⟨hli, hspan⟩ := b.is_basis_iff_det.mpr h
  exact ⟨Basis.mk hli hspan.ge, by rw [Basis.mk_apply]; rfl, by rw [Basis.mk_apply]; rfl⟩

/-- The determinant pairing in the standard basis of the coordinate plane. -/
theorem detDualEquiv_pi_basisFun (x y : Fin 2 → R) :
    (Pi.basisFun R (Fin 2)).detDualEquiv x y = x 0 * y 1 - x 1 * y 0 := by
  rw [detDualEquiv_apply, Basis.det_apply]
  simp [Basis.toMatrix_apply, Matrix.det_fin_two, mul_comm]

/-- Applying a ring homomorphism to both vectors transports the standard determinant pairing. -/
theorem _root_.RingHom.map_detDualEquiv_pi_basisFun {S : Type*} [CommRing S]
    (f : R →+* S) (x y : Fin 2 → R) :
    (Pi.basisFun S (Fin 2)).detDualEquiv (f ∘ x) (f ∘ y) =
      f ((Pi.basisFun R (Fin 2)).detDualEquiv x y) := by
  simp only [detDualEquiv_pi_basisFun, Function.comp_apply, map_sub, map_mul]

/-- Transporting the ordered basis and both arguments preserves the determinant pairing. -/
theorem detDualEquiv_map {N' : Type*} [AddCommGroup N'] [Module R N']
    (b : Basis (Fin 2) R N) (e : N ≃ₗ[R] N') (x y : N) :
    (b.map e).detDualEquiv (e x) (e y) = b.detDualEquiv x y := by
  simp only [detDualEquiv_apply, det_map]
  congr 1
  funext j
  fin_cases j <;> simp

/-- Evaluate the determinant after taking coordinates in an ordered basis
and changing scalars along a ring homomorphism. -/
theorem detDualEquiv_map_equivFun {S : Type*} [CommRing S]
    (b : Basis (Fin 2) R N) (f : R →+* S) (x y : N) :
    (Pi.basisFun S (Fin 2)).detDualEquiv (f ∘ b.equivFun x) (f ∘ b.equivFun y) =
      f (b.detDualEquiv x y) := by
  rw [f.map_detDualEquiv_pi_basisFun,
    ← b.detDualEquiv_map b.equivFun]
  have hb : b.map b.equivFun = Pi.basisFun R (Fin 2) := by
    ext i
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [hb]

/-- The determinant pairing has value one on the ordered basis. -/
theorem detDualEquiv_apply_basis_zero_one (b : Basis (Fin 2) R N) :
    b.detDualEquiv (b 0) (b 1) = 1 := by
  have h : ![b 0, b 1] = (b : Fin 2 → N) := FinVec.etaExpand_eq b
  rw [detDualEquiv_apply, h, b.det_self]

/-- The determinant pairing is alternating. -/
theorem detDualEquiv_self (b : Basis (Fin 2) R N) (v : N) : b.detDualEquiv v v = 0 := by
  rw [detDualEquiv_apply]
  exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

/-- Interchanging the two inputs negates the determinant pairing. -/
theorem detDualEquiv_swap (b : Basis (Fin 2) R N) (v w : N) :
    b.detDualEquiv v w = -b.detDualEquiv w v := by
  have h : ![w, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, w] := by
    ext j
    fin_cases j <;> rfl
  simpa only [h, detDualEquiv_apply] using
    b.det.map_swap ![w, v] (by decide : (0 : Fin 2) ≠ 1)

/-- Splitting by the signs of the second coordinates separates the absolute determinant
into a strict same-sign term and two horizontal-axis contributions.
Both horizontal rays belong to the closed upper half-plane. -/
theorem detDualEquiv_abs_split_of_coord_sign [LinearOrder R] [IsStrictOrderedRing R]
    (b : Basis (Fin 2) R N) (x y : N) :
    (if (0 ≤ b.equivFun x 1 ↔ 0 ≤ b.equivFun y 1) then |b.detDualEquiv x y| else 0) =
      (if 0 < b.equivFun x 1 * b.equivFun y 1 then |b.detDualEquiv x y| else 0) +
      (if b.equivFun x 1 = 0 then |b.equivFun x 0| else 0) *
        (if 0 < b.equivFun y 1 then b.equivFun y 1 else 0) +
      (if b.equivFun y 1 = 0 then |b.equivFun y 0| else 0) *
        (if 0 < b.equivFun x 1 then b.equivFun x 1 else 0) := by
  have he : b.detDualEquiv x y =
      b.equivFun x 0 * b.equivFun y 1 - b.equivFun x 1 * b.equivFun y 0 := by
    simpa only [detDualEquiv_pi_basisFun, RingHom.id_apply, Function.comp_apply]
      using (b.detDualEquiv_map_equivFun (RingHom.id R) x y).symm
  rw [he]
  generalize b.equivFun x 1 = sx, b.equivFun y 1 = sy
  rcases lt_trichotomy sx 0 with hx | hx | hx <;>
    rcases lt_trichotomy sy 0 with hy | hy | hy
  · rw [ite_eq_left (mul_pos_of_neg_of_neg hx hy)]
    simp [hx.not_ge, hy.not_ge, hx.ne, hy.ne]
  · simp [hx.not_ge, hx.ne, hx.not_gt, hy]
  · rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le hy.le))]
    simp [hx.not_ge, hx.ne, hy.le, hy.ne']
  · simp [hx, hy.not_ge, hy.not_gt]
  · simp [hx, hy]
  · simp [hx, hy, hy.le, abs_mul, abs_of_pos hy]
  · rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hx.le hy.le))]
    simp [hy.not_ge, hy.ne, hx.le, hx.ne']
  · simp [hy, hx, hx.le, abs_mul, abs_of_pos hx, mul_comm]
  · rw [ite_eq_left (mul_pos hx hy)]
    simp [hx.le, hy.le, hx.ne', hy.ne']

/-- If the determinant pairing with `v` takes the value one, its kernel
consists precisely of multiples of `v`, even over rings with zero divisors. -/
theorem detDualEquiv_apply_eq_zero_iff (b : Basis (Fin 2) R N) {v u : N}
    (h : b.detDualEquiv v u = 1) (g : N) :
    b.detDualEquiv v g = 0 ↔ ∃ k : R, k • v = g := by
  constructor
  · intro hg
    have he := b.det_vecCons_fin_two_smul_eq_sub v u g
    simp only [← detDualEquiv_apply, b.detDualEquiv_swap g v, h, hg, neg_zero,
      one_smul, zero_smul, sub_zero] at he
    exact ⟨_, he.symm⟩
  · rintro ⟨k, rfl⟩
    rw [map_smul, detDualEquiv_self, smul_zero]

/-- Swapping the two basis vectors negates the determinant functional. -/
@[simp]
theorem detDualEquiv_reindex_swap (b : Basis (Fin 2) R N) (v : N) :
    (b.reindex (Equiv.swap 0 1)).detDualEquiv v = -b.detDualEquiv v := by
  ext w
  simpa only [LinearMap.neg_apply, detDualEquiv_apply, det_reindex] using
    b.det.map_swap ![v, w] (by decide : (0 : Fin 2) ≠ 1)

end Module.Basis

namespace Module.Basis

variable {N : Type*} [AddCommGroup N]

/-- An integral vector pairing to one with another vector is primitive. -/
theorem isPrimitive_of_detDualEquiv_eq_one (b : Basis (Fin 2) ℤ N) {x y : N}
    (h : b.detDualEquiv x y = 1) : TauCeti.IsPrimitive x :=
  TauCeti.isPrimitive_def.mpr ⟨-b.detDualEquiv y, by
    rw [LinearMap.neg_apply, detDualEquiv_swap, h, neg_neg]⟩

/-- The determinant functional of a primitive vector takes every integral value. -/
theorem surjective_detDualEquiv_of_isPrimitive (b : Basis (Fin 2) ℤ N) {v : N}
    (hv : TauCeti.IsPrimitive v) : Function.Surjective (b.detDualEquiv v) := by
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp hv
  have h : b.detDualEquiv v (b.detDualEquiv.symm f) = -1 := by
    rw [detDualEquiv_swap, b.detDualEquiv.apply_symm_apply, hf]
  intro z
  refine ⟨(-z) • b.detDualEquiv.symm f, ?_⟩
  rw [map_smul, h]
  simp

end Module.Basis
