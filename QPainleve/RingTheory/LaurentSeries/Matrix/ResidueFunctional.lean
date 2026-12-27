/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.ResidueFunctional
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weighted trace representatives of local functionals

A functional on Laurent matrices vanishing on a sufficiently deep lattice is a
trace residue against a unique matrix of the opposite shape. A unit weight can
encode a change of differential, including the logarithmic differential.
-/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]

/-- Matrix units detect the transpose entries of a trace residue. -/
theorem coeff_trace_single_mul [DecidableEq m] [DecidableEq n] (w : R⸨X⸩) (i : m) (j : n) (x : R⸨X⸩)
    (G : Matrix n m R⸨X⸩) :
    (w * (Matrix.single i j x * G).trace).coeff (-1) = residueForm R (w * G j i) x := by
  rw [trace_single_mul, smul_eq_mul, residueForm_apply, mul_assoc, mul_comm x]

/-- A functional on a rectangular Laurent matrix space vanishing on an entrywise
lattice is represented by a unique trace residue with any prescribed unit weight. -/
theorem existsUnique_coeff_trace_mul_eq_of_matrix_le_ker {a : ℤ} (w : R⸨X⸩ˣ)
    (φ : Module.Dual R (Matrix m n R⸨X⸩))
    (hφ : (lattice R R a).matrix ≤ LinearMap.ker φ) :
    ∃! G : Matrix n m R⸨X⸩, ∀ F, (w.val * (F * G).trace).coeff (-1) = φ F := by
  classical
  have he (i : m) (j : n) := existsUnique_residueForm_eq_of_lattice_le_ker
    (a := a) (φ.comp (singleLinearMap R i j)) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, singleLinearMap_apply]
      apply LinearMap.mem_ker.mp
      apply hφ
      intro k l
      rw [Matrix.single_apply]
      split
      · exact hx
      · exact zero_mem _)
  choose g hg using fun i j ↦ (he i j).exists
  let G := Matrix.of fun j i ↦ (↑w⁻¹ : R⸨X⸩) * g i j
  refine ⟨G, ?_, ?_⟩
  · intro F
    have hc (i : m) (j : n) (x : R⸨X⸩) :
        (w.val * (Matrix.single i j x * G).trace).coeff (-1) = φ (Matrix.single i j x) := by
      rw [coeff_trace_single_mul, show G j i = ↑w⁻¹ * g i j from rfl,
        Units.mul_inv_cancel_left, hg]
      rfl
    conv_lhs => rw [matrix_eq_sum_single F]
    simp only [Matrix.sum_mul, trace_sum, Finset.mul_sum, coeff_sum, hc]
    simpa only [map_sum] using (congrArg φ (matrix_eq_sum_single F)).symm
  intro Y hy
  ext j i : 1
  apply_fun (w.val * ·) using w.isUnit.mul_right_injective
  change w.val * Y j i = w.val * (↑w⁻¹ * g i j)
  rw [Units.mul_inv_cancel_left]
  apply (he i j).unique _ (hg i j)
  exact LinearMap.ext fun x ↦ (coeff_trace_single_mul w.val i j x Y).symm.trans (hy _)

end TauCeti.LaurentSeries
