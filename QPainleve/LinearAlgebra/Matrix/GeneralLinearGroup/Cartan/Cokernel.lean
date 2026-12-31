/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.Cokernel.Annihilator
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Cartan exponents of a matrix with integral entries

For an integral matrix invertible over the fraction field, the length of
the cokernel measures the sum of the exponents. The powers of a uniformizer
annihilating it detect all upper bounds for the exponents.
-/

public section

open IsDiscreteValuationRing

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}
    (g : GL (Fin n) K) {A : Matrix (Fin n) (Fin n) R} (hA : A.map (algebraMap R K) = g.val)

include hA

/-- An integral representative gives nonnegative Cartan exponents. -/
theorem cartanExponents_nonneg_of_map_eq (i : Fin n) : 0 ≤ g.cartanExponents R i :=
  (cartanExponents_nonneg_iff g).mpr (fun j k ↦ ⟨A j k, congrFun (congrFun hA j) k⟩) i

/-- The order of the determinant of an integral representative is the sum
of the exponents, including repeated and zero exponents. -/
theorem addVal_det_eq_sum_cartanExponents :
    addVal R A.det = ((∑ i, g.cartanExponents R i).toNat : ℕ∞) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨u, hu⟩ := exists_unit_det_eq_mul_zpow_sum_cartanExponents hϖ hπ g
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ ↦ g.cartanExponents_nonneg_of_map_eq hA i)
  have he : A.det = u.val * ϖ ^ (∑ i, g.cartanExponents R i).toNat := by
    apply IsFractionRing.injective R K
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, hu, map_mul, map_pow, hπ,
      ← zpow_natCast, Int.toNat_of_nonneg hn]
  rw [he, addVal_mul, addVal_eq_zero_iff.mpr u.isUnit, zero_add, addVal_pow,
    addVal_uniformizer hϖ, nsmul_one]

/-- The sum of the Cartan exponents counts the length of the quotient
of the standard lattice by the column lattice. -/
theorem length_coker_mulVecLin_eq_sum_cartanExponents :
    Module.length R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) =
      ((∑ i, g.cartanExponents R i).toNat : ℕ∞) := by
  rw [Matrix.range_mulVecLin, ← Matrix.row_transpose,
    Matrix.length_quotient_span_range_eq_addVal_det,
    Matrix.det_transpose, g.addVal_det_eq_sum_cartanExponents hA]

/-- A power of a uniformizer kills the cokernel exactly when its exponent
bounds every Cartan exponent. -/
theorem pow_mem_annihilator_coker_mulVecLin_iff {ϖ : R} (hϖ : Irreducible ϖ) (m : ℕ) :
    ϖ ^ m ∈ Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) ↔
      ∀ i, g.cartanExponents R i ≤ m := by
  have hn : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  rw [A.mem_annihilator_coker_mulVecLin_iff_mul_mem_range (IsFractionRing.injective R K) hA,
    forall_cartanExponents_le_iff hϖ (π := Units.mk0 _ hn) rfl]
  simp [mul_comm]

end Matrix.GeneralLinearGroup
