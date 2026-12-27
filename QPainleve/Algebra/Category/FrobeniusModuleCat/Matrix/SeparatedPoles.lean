/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.FramingUniqueness

/-!
# Horizontal matrices with separated singular positions

A pole of a rational intertwiner needs one singular step before the first
pole and another at the last pole of a dilation orbit. The two steps use
different sides of the horizontal equation. When the defects of the two
systems occupy at most one position per orbit, the matrix is therefore
regular on the punctured line.
-/

public section

open scoped RatFunc
open Matrix TauCeti TauCeti.RationalSpecialization

namespace TauCeti.MatrixDifferenceSystem

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {q x : Kˣ} {A : GL n (RatFunc K)} {B : Matrix m m (RatFunc K)}
  {H : Matrix m n (RatFunc K)}

/-- Regularity at a point follows by forward transport from a sufficiently
distant negative translate. Only the strict backward half-orbit is needed. -/
theorem mem_matrix_regularSubring_of_horizontal_of_backward (hq : ¬IsOfFinOrder q)
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hA : ∀ k : ℕ, (A⁻¹).val ∈ (regularSubring ((q⁻¹).val ^ (k + 1) * x.val) : Set _).matrix)
    (hB : ∀ k : ℕ, B ∈ (regularSubring ((q⁻¹).val ^ (k + 1) * x.val) : Set _).matrix) :
    H ∈ (regularSubring x.val : Set _).matrix := by
  let z (k : ℕ) := ((q⁻¹ : Kˣ) ^ k * x).val
  have hinf : (Set.range z).Infinite := Set.infinite_range_of_injective
    (by simpa [z] using (q⁻¹).injective_pow_mul_of_not_isOfFinOrder (z₀ := x) (by simpa using hq))
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
    hinf.exists_notMem_finite (finite_setOf_notMem_matrix_regularSubring H)
  have hreg : H ∈ (regularSubring (z k) : Set _).matrix := not_not.mp hk
  clear hk
  induction k with
  | zero => simpa [z] using hreg
  | succ k ih =>
    apply ih
    have hz : z k = q.val * z (k + 1) := by
      simp only [z, ← Units.val_mul, pow_succ', mul_assoc]
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [hz]
    exact mem_matrix_regularSubring_mul_of_horizontal hH (hA k) (hB k) hreg

variable [DecidableEq m] {B' : GL m (RatFunc K)}

/-- A horizontal matrix between two systems has no poles on the punctured
line if a failure of forward transport is never followed strictly later by
a failure of backward transport on the same orbit. In particular the union
of the singular supports may meet each orbit in one point. -/
theorem mem_matrix_regularSubring_of_horizontal_of_separated (hq : ¬IsOfFinOrder q)
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B'.val * H)
    (hsep : ∀ t : Kˣ, ∀ l : ℕ, 0 < l →
      ((A⁻¹).val ∈ (regularSubring t.val : Set _).matrix ∧
        B'.val ∈ (regularSubring t.val : Set _).matrix) ∨
      (A.val ∈ (regularSubring (q.val ^ l * t.val) : Set _).matrix ∧
        (B'⁻¹).val ∈ (regularSubring (q.val ^ l * t.val) : Set _).matrix)) (x : Kˣ) :
    H ∈ (regularSubring x.val : Set _).matrix := by
  by_cases hf : ∀ k : ℕ, A.val ∈ (regularSubring (q.val ^ k * x.val) : Set _).matrix ∧
      (B'⁻¹).val ∈ (regularSubring (q.val ^ k * x.val) : Set _).matrix
  · exact mem_matrix_regularSubring_of_horizontal hq hH (fun k ↦ (hf k).1) (fun k ↦ (hf k).2)
  push Not at hf
  obtain ⟨k, hk⟩ := hf
  have hb (j : ℕ) : (A⁻¹).val ∈ (regularSubring ((q⁻¹).val ^ (j + 1) * x.val) : Set _).matrix ∧
      B'.val ∈ (regularSubring ((q⁻¹).val ^ (j + 1) * x.val) : Set _).matrix := by
    have ht := hsep (q⁻¹ ^ (j + 1) * x) (k + (j + 1)) (by omega)
    have hz : (q : K) ^ (k + (j + 1)) * ↑(q⁻¹ ^ (j + 1) * x) = q.val ^ k * x.val := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, pow_add, mul_assoc,
        inv_pow, mul_inv_cancel_left, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [hz] at ht
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using
      ht.resolve_right fun hh ↦ hk hh.1 hh.2
  exact mem_matrix_regularSubring_of_horizontal_of_backward hq hH (fun k ↦ (hb k).1)
    (fun k ↦ (hb k).2)

end TauCeti.MatrixDifferenceSystem
