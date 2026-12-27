/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Matrix.AdjointTransport
public import QPainleve.LinearAlgebra.Matrix.Trace.Orthogonal
public import TauCeti.RingTheory.LaurentSeries.CoefficientDuality

/-!
# Local matrix residue duality

The form at a puncture sends a pair of matrices to the residue of their
trace product against `w dX`. A regular invertible differential makes the
regular matrices self-dual. A logarithmic differential shifts the dual
bound by one. The two formulae are valid even over nonreduced coefficients.
-/

public noncomputable section

open scoped LaurentSeries
open Matrix HahnSeries LinearMap

namespace TauCeti.LaurentSeries

variable {R n : Type*} [CommSemiring R] [Fintype n]

/-- Trace followed by the residue with respect to `w dX`. -/
def traceResidue (w : R⸨X⸩) (n : Type*) [Fintype n] :
    LinearMap.BilinForm R (Matrix n n R⸨X⸩) :=
  ((residueForm R).comp .id (LinearMap.mulLeft R w)).matrixTrace n

private theorem residueForm_comp_mulLeft_apply (w a b : R⸨X⸩) :
    ((residueForm R).comp .id (LinearMap.mulLeft R w)) a b =
      ((HahnSeries.coeff.linearMap (-1)).comp (LinearMap.mulLeft R w)) (a * b) := by
  simp [mul_left_comm]

theorem traceResidue_apply (w : R⸨X⸩) (F G : Matrix n n R⸨X⸩) :
    traceResidue w n F G = (w * (F * G).trace).coeff (-1) := by
  exact LinearMap.BilinForm.matrixTrace_eq_trace_mul _ (residueForm_comp_mulLeft_apply w) F G

/-- The adjoint of two-sided multiplication exchanges the two factors for
every residue weight, including weights that are not units. -/
theorem traceResidue_mulLeftRight (w : R⸨X⸩) (P Q F G : Matrix n n R⸨X⸩) :
    traceResidue w n (P * F * Q) G = traceResidue w n F (Q * G * P) := by
  exact LinearMap.BilinForm.matrixTrace_mulLeftRight _ (residueForm_comp_mulLeft_apply w) P Q F G

/-- The residue annihilator of the two-sided image is the inverse image
under multiplication by the exchanged factors. -/
@[simp] theorem traceResidue_orthogonal_map_mulLeftRight (w : R⸨X⸩) (P Q : Matrix n n R⸨X⸩)
    (L : Submodule R (Matrix n n R⸨X⸩)) :
    (traceResidue w n).orthogonal (L.map (LinearMap.mulLeftRight R (P, Q))) =
      ((traceResidue w n).orthogonal L).comap (LinearMap.mulLeftRight R (Q, P)) := by
  exact LinearMap.BilinForm.matrixTrace_orthogonal_map_mulLeftRight _
    (residueForm_comp_mulLeft_apply w) P Q L

/-- The weighted trace pairing is symmetric for every differential. -/
theorem traceResidue_isSymm (w : R⸨X⸩) (n : Type*) [Fintype n] :
    (traceResidue w n).IsSymm :=
  ⟨fun F G ↦ by rw [traceResidue_apply, traceResidue_apply, Matrix.trace_mul_comm]⟩

/-- An invertible differential gives a nondegenerate pairing over the coefficient ring. -/
theorem traceResidue_nondegenerate (w : R⸨X⸩ˣ) (n : Type*) [Fintype n] :
    (traceResidue w.val n).Nondegenerate := by
  refine LinearMap.BilinForm.Nondegenerate.matrixTrace ?_ n
  constructor
  · intro a ha
    apply (residueForm_nondegenerate (R := R)).1
    intro b
    simpa [LinearMap.BilinForm.comp_apply] using ha (↑w⁻¹ * b)
  · intro b hb
    apply w.isUnit.mul_right_inj.mp
    rw [mul_zero]
    exact (residueForm_nondegenerate (R := R)).2 _ hb

/-- A differential of order `k` dualises the entrywise bound `a` into `−a − k`.
The two lattice bounds on the weight express its order without a domain hypothesis. -/
theorem traceResidue_orthogonal_matrix_lattice (n : Type*) [Fintype n] {w : R⸨X⸩ˣ}
    {k : ℤ} (hw : w.val ∈ lattice R R k) (hinv : (↑w⁻¹ : R⸨X⸩) ∈ lattice R R (-k)) (a : ℤ) :
    (traceResidue w.val n).orthogonal (lattice R R a).matrix =
      (lattice R R (-a - k)).matrix := by
  rw [traceResidue, LinearMap.BilinForm.matrixTrace_orthogonal_matrix]
  congr 1
  ext g
  have he : g ∈ ((residueForm R).comp .id (LinearMap.mulLeft R w.val)).orthogonal
      (lattice R R a) ↔ w.val * g ∈ (residueForm R).orthogonal (lattice R R a) := Iff.rfl
  rw [he, residueForm_orthogonal_lattice]
  constructor
  · intro hg
    simpa [sub_eq_add_neg, add_comm] using mul_mem_lattice hinv hg
  · intro hg
    rw [mul_comm]
    simpa using mul_mem_lattice hg hw

/-- Two local endomorphism conditions dualise to two simultaneous bounds.
The frame factors are reversed and a sum of allowed variations becomes
an intersection. -/
theorem mem_traceResidue_orthogonal_lattice_sup_map {w : R⸨X⸩ˣ} {k : ℤ}
    (hw : w.val ∈ lattice R R k) (hinv : (↑w⁻¹ : R⸨X⸩) ∈ lattice R R (-k)) (a b : ℤ)
    (P Q F : Matrix n n R⸨X⸩) :
    F ∈ (traceResidue w.val n).orthogonal
      ((lattice R R a).matrix ⊔ ((lattice R R b).matrix).map
        (LinearMap.mulLeftRight R (P, Q))) ↔
      (∀ i j, F i j ∈ lattice R R (-a - k)) ∧
        ∀ i j, (Q * F * P) i j ∈ lattice R R (-b - k) := by
  change F ∈ Submodule.orthogonalBilin (traceResidue w.val n) _ ↔ _
  rw [Submodule.orthogonalBilin_sup, Submodule.mem_inf]
  change F ∈ (traceResidue w.val n).orthogonal (lattice R R a).matrix ∧
    F ∈ (traceResidue w.val n).orthogonal _ ↔ _
  rw [traceResidue_orthogonal_matrix_lattice _ hw hinv, traceResidue_orthogonal_map_mulLeftRight,
    Submodule.mem_comap, traceResidue_orthogonal_matrix_lattice _ hw hinv]
  rfl

/-- At the two ends of the scaling chart the differential is logarithmic,
so the residue reads off the constant coefficient. -/
@[simp]
theorem traceResidue_single_neg_one (F G : Matrix n n R⸨X⸩) :
    traceResidue (HahnSeries.single (-1) (1 : R)) n F G = (F * G).trace.coeff 0 := by
  rw [traceResidue_apply]
  simpa using
    (coeff_single_mul_add (r := (1 : R)) (x := (F * G).trace) (b := -1) (a := 0))

/-- At a logarithmic puncture, the trace residue form is preserved by the
combined change of coordinate and change of frame. -/
theorem traceResidue_localAdjointTransport [DecidableEq n] (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ)
    (F G : Matrix n n R⸨X⸩) :
    traceResidue ((unitX : R⸨X⸩ˣ)⁻¹).val n
        (localAdjointTransport q A F) (localAdjointTransport q A G) =
      traceResidue ((unitX : R⸨X⸩ˣ)⁻¹).val n F G := by
  rw [val_inv_unitX, traceResidue_single_neg_one, traceResidue_single_neg_one,
    ← map_mul, localAdjointTransport_apply, Matrix.trace_units_conj',
    ← AddMonoidHom.map_trace, coeff_rescale]
  simp

end TauCeti.LaurentSeries
