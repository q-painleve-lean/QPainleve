/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Entrywise dimensions and trace pairings

A scalar bilinear form induces a form on square matrices by contracting
transposed entries. The annihilator of an entrywise condition is the
corresponding matrix space for the scalar annihilator, with no freeness
assumption on the coefficient module. For a functional on a coefficient
algebra applied to multiplication, the resulting form is the functional
applied to the trace of the product.
-/

public noncomputable section

open Matrix

namespace LinearMap.BilinForm

variable {R M n : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype n]
    (B : LinearMap.BilinForm R M)

/-- Contract the `ij` entry of the first matrix with the `ji` entry of the second.
For multiplication on an algebra this is the usual trace pairing. -/
def matrixTrace (n : Type*) [Fintype n] : LinearMap.BilinForm R (Matrix n n M) :=
  ∑ i, ∑ j, B.comp (entryLinearMap R M i j) (entryLinearMap R M j i)

theorem matrixTrace_apply (F G : Matrix n n M) :
    B.matrixTrace n F G = ∑ i, ∑ j, B (F i j) (G j i) := by
  simp [matrixTrace]

@[simp]
theorem matrixTrace_single_left [DecidableEq n] (i j : n) (x : M) (G : Matrix n n M) :
    B.matrixTrace n (Matrix.single i j x) G = B x (G j i) := by
  rw [matrixTrace_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · simp

@[simp]
theorem matrixTrace_single_right [DecidableEq n] (F : Matrix n n M) (i j : n) (x : M) :
    B.matrixTrace n F (Matrix.single i j x) = B (F j i) x := by
  simp [matrixTrace_apply, Matrix.single_apply, ite_and, apply_ite]

/-- Passing to the trace pairing preserves symmetry. -/
theorem IsSymm.matrixTrace {B : LinearMap.BilinForm R M} (h : B.IsSymm) (n : Type*) [Fintype n] :
    (B.matrixTrace n).IsSymm := by
  refine ⟨fun F G ↦ ?_⟩
  rw [matrixTrace_apply, matrixTrace_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ h.eq _ _

/-- A nonzero matrix is detected by pairing with a single entry on the right
whenever the scalar form separates on the left. -/
theorem _root_.LinearMap.SeparatingLeft.matrixTrace {B : LinearMap.BilinForm R M}
    (h : B.SeparatingLeft) (n : Type*) [Fintype n] : (B.matrixTrace n).SeparatingLeft := by
  classical
  intro F hF
  ext i j
  exact h _ fun x ↦ by simpa using hF (Matrix.single j i x)

/-- A nonzero matrix is detected by pairing with a single entry on the left
whenever the scalar form separates on the right. -/
theorem _root_.LinearMap.SeparatingRight.matrixTrace {B : LinearMap.BilinForm R M}
    (h : B.SeparatingRight) (n : Type*) [Fintype n] : (B.matrixTrace n).SeparatingRight := by
  classical
  intro F hF
  ext i j
  exact h _ fun x ↦ by simpa using hF (Matrix.single j i x)

/-- Nondegeneracy passes to all finite matrix sizes, including size zero. -/
theorem Nondegenerate.matrixTrace {B : LinearMap.BilinForm R M} (h : B.Nondegenerate)
    (n : Type*) [Fintype n] : (B.matrixTrace n).Nondegenerate :=
  ⟨h.1.matrixTrace n, h.2.matrixTrace n⟩

/-- Taking a matrix space commutes with the right orthogonal operation
for the trace pairing. The test matrices may have just one nonzero entry. -/
@[simp] theorem matrixTrace_orthogonal_matrix (n : Type*) [Fintype n] (L : Submodule R M) :
    (B.matrixTrace n).orthogonal L.matrix = (B.orthogonal L).matrix := by
  classical
  ext G
  rw [mem_orthogonal_iff]
  change _ ↔ ∀ i j, G i j ∈ B.orthogonal L
  constructor
  · intro h i j
    rw [mem_orthogonal_iff]
    intro x hx
    simpa using h _ ((Matrix.single_mem_matrix (S := (L : Set M)) L.zero_mem
      (i := j) (j := i)).mpr hx)
  · intro h F hF
    rw [matrixTrace_apply]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      mem_orthogonal_iff.mp (h j i) _ (hF i j)

/-- If a scalar form is a linear functional of multiplication, its matrix form
is the same functional of the trace of the product. -/
theorem matrixTrace_eq_trace_mul {S : Type*} [NonUnitalNonAssocSemiring S] [Module R S]
    {B : LinearMap.BilinForm R S} (ℓ : S →ₗ[R] R) (h : ∀ a b, B a b = ℓ (a * b))
    (F G : Matrix n n S) : B.matrixTrace n F G = ℓ (F * G).trace := by
  simp [matrixTrace_apply, h, trace, Matrix.mul_apply]

section TraceDual

variable {S : Type*} [NonUnitalCommSemiring S] [Module R S] [SMulCommClass R S S]
    [IsScalarTower R S S] {B : LinearMap.BilinForm R S} (ℓ : S →ₗ[R] R)
    (h : ∀ a b, B a b = ℓ (a * b))

include h

omit [SMulCommClass R S S] [IsScalarTower R S S] in
/-- Left and right multiplication are adjoint to right and left multiplication
in reverse order under a trace pairing. Invertibility is unnecessary. -/
theorem matrixTrace_mulLeftRight (P Q F G : Matrix n n S) :
    B.matrixTrace n (P * F * Q) G = B.matrixTrace n F (Q * G * P) := by
  rw [matrixTrace_eq_trace_mul ℓ h, matrixTrace_eq_trace_mul ℓ h, mul_assoc P F,
    mul_assoc P, Matrix.trace_mul_comm P]
  simp only [mul_assoc]

/-- A two-sided image condition dualises into a two-sided inverse-image
condition with the two factors exchanged. -/
theorem matrixTrace_orthogonal_map_mulLeftRight (P Q : Matrix n n S)
    (L : Submodule R (Matrix n n S)) :
    (B.matrixTrace n).orthogonal (L.map (LinearMap.mulLeftRight R (P, Q))) =
      ((B.matrixTrace n).orthogonal L).comap (LinearMap.mulLeftRight R (Q, P)) := by
  exact Submodule.orthogonalBilin_map_eq_comap_orthogonalBilin
    (fun F G ↦ by simpa only [LinearMap.mulLeftRight_apply] using
      matrixTrace_mulLeftRight ℓ h P Q F G) L

end TraceDual

end LinearMap.BilinForm
