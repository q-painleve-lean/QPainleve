/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Matrix
import TauCeti.Algebra.Polynomial.Splits

/-!
# Clearing a matrix denominator on the punctured line

For a finite matrix with split denominators, absence of nonzero finite poles
is equivalent to a common power of the coordinate clearing all denominators.
-/

public section

open scoped RatFunc
open Polynomial TauCeti.RationalSpecialization

namespace Matrix

variable {K : Type*} [Field K] {m n : Type*}

/-- A common power of the coordinate clearing the denominators ensures
regularity at every nonzero point, even for an infinite matrix. -/
theorem mem_matrix_regularSubring_of_X_pow_smul_eq_map
    {H : Matrix m n (RatFunc K)} {l : ℕ} {M : Matrix m n K[X]}
    (h : (RatFunc.X : RatFunc K) ^ l • H = M.map (algebraMap K[X] (RatFunc K)))
    (x : Kˣ) : H ∈ (regularSubring x.val : Set _).matrix := by
  intro i j
  have hi : (RatFunc.X : RatFunc K)⁻¹ ∈ regularSubring x.val := by
    rw [← RatFunc.algebraMap_X, inv_algebraMap_mem_regularSubring_iff X_ne_zero, eval_X]
    exact x.ne_zero
  have hx := congrArg (fun A ↦ A i j) h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hx
  rw [← inv_mul_cancel_left₀ (pow_ne_zero l RatFunc.X_ne_zero) (H i j), hx, ← inv_pow]
  exact mul_mem (pow_mem hi l) (algebraMap_mem_regularSubring _ _)

variable [Finite m] [Finite n]

/-- An entrywise regular rational matrix on the punctured line can be written
as a polynomial matrix divided by one power of the coordinate, provided all
reduced denominators split over the ground field. -/
theorem forall_mem_matrix_regularSubring_iff_exists_X_pow_smul_eq_map
    (H : Matrix m n (RatFunc K)) (hsp : ∀ i j, (H i j).denom.Splits) :
    (∀ x : Kˣ, H ∈ (regularSubring x.val : Set _).matrix) ↔
    ∃ (l : ℕ) (M : Matrix m n K[X]),
      (RatFunc.X : RatFunc K) ^ l • H = M.map (algebraMap K[X] (RatFunc K)) := by
  refine ⟨?_, fun ⟨_, _, h⟩ ↦ mem_matrix_regularSubring_of_X_pow_smul_eq_map h⟩
  intro hreg
  let d (i : m) (j : n) := (H i j).denom.natDegree
  have hd (i : m) (j : n) : (H i j).denom = X ^ d i j := by
    have hroots : ∀ t ∈ (H i j).denom.roots, t = 0 := by
      intro t ht
      by_contra ht0
      exact mem_regularSubring_iff.mp (hreg (Units.mk0 t ht0) i j)
        ((mem_roots (RatFunc.denom_ne_zero _)).mp ht)
    simpa [d] using (hsp i j).eq_X_sub_C_pow_of_forall_mem_roots (RatFunc.monic_denom _) hroots
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  let l := Finset.univ.sup (fun p : m × n ↦ d p.1 p.2)
  refine ⟨l, Matrix.of (fun i j ↦ X ^ (l - d i j) * (H i j).num), ?_⟩
  ext i j
  have hle : d i j ≤ l := Finset.le_sup (f := fun p : m × n ↦ d p.1 p.2)
    (Finset.mem_univ (i, j))
  have he := RatFunc.num_div_denom (H i j)
  rw [hd, map_pow, RatFunc.algebraMap_X, div_eq_iff (pow_ne_zero _ RatFunc.X_ne_zero)] at he
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
    RatFunc.algebraMap_X, he, mul_left_comm, ← pow_add, Nat.sub_add_cancel hle, mul_comm]

end Matrix
