/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.GradeZero

/-! # Left and right Laurent modules of a homogeneous component -/

public noncomputable section

open Module Multiplicative TauCeti TwistedMonoidAlgebra

open QPainleve.IntegralTorus

namespace Orientation

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {R : Type*} [CommSemiring R] (q : Rˣ)

local notation "A" => OrientedTorus o h q

open LaurentPolynomial

variable (x : Dual ℤ N)

local notation "G" => projectionGrade o h q x
local notation "X" => projectionX o h q x
local notation "inc" => laurentEval (R := R) (X)

/-- The homogeneous piece as a left module over the Laurent algebra. -/
def projectionLeft (n : ℤ) :
    letI := Module.compHom (A) (inc).toRingHom
    Submodule R[T;T⁻¹] (A) :=
  letI := Module.compHom (A) (inc).toRingHom
  { (G n).toAddSubmonoid with
    smul_mem' := fun p a ha ↦ by
      change (inc) p * a ∈ G n
      simpa only [zero_add] using
        SetLike.mul_mem_graded (laurentEval_projectionX_mem_projectionGrade o h q x p) ha }

/-- The homogeneous piece with scalar action by multiplication on the right. -/
def projectionRight (n : ℤ) :
    letI := Module.compHom (A) ((inc).toRingHom.toOpposite
      (fun p r ↦ ((Commute.all p r).map (inc))))
    Submodule R[T;T⁻¹] (A) :=
  letI := Module.compHom (A) ((inc).toRingHom.toOpposite
    (fun p r ↦ ((Commute.all p r).map (inc))))
  { (G n).toAddSubmonoid with
    smul_mem' := fun p a ha ↦ by
      change a * (inc) p ∈ G n
      simpa only [add_zero] using
        SetLike.mul_mem_graded ha (laurentEval_projectionX_mem_projectionGrade o h q x p) }

local notation "L" => projectionLeft o h q x
local notation "D" => projectionRight o h q x

-- Simplify before Submodule.coe_smul hides the side of the Laurent action.
@[simp↓] theorem coe_smul_projectionLeft {n : ℤ} (p : R[T;T⁻¹]) (a : L n) :
    (↑(p • a) : A) = (inc) p * a := by rfl

@[simp↓] theorem coe_smul_projectionRight {n : ℤ} (p : R[T;T⁻¹]) (a : D n) :
    (↑(p • a) : A) = a * (inc) p := by rfl

@[simp] theorem mem_projectionLeft (n : ℤ) (a : A) : a ∈ L n ↔ a ∈ G n := by rfl

@[simp] theorem mem_projectionRight (n : ℤ) (a : A) : a ∈ D n ↔ a ∈ G n := by rfl

variable {x} {w : N} (hw : x w = 1)

local notation "E" => projectionLaurentEquiv o h q hw
local notation "Y" => Operators.F (rayOperatorEquiv o h q hw (AlgHom.id R (A)))

/-- Choosing a shift exhibits the left Laurent module as free of rank one. -/
def projectionLeftEquiv (n : ℤ) : R[T;T⁻¹] ≃ₗ[R[T;T⁻¹]] L n where
  toEquiv := (E n).toEquiv
  map_add' := map_add (E n)
  map_smul' p r := by
    apply Subtype.ext
    change (E n (p * r) : A) = (inc) p * (E n r : A)
    rw [coe_projectionLaurentEquiv, coe_projectionLaurentEquiv, map_mul, mul_assoc]

/-- On the right the same generator gives a different trivialization:
a coefficient crosses the shift by the rescaling `X ↦ qⁿ X`. -/
def projectionRightEquiv (n : ℤ) : R[T;T⁻¹] ≃ₗ[R[T;T⁻¹]] D n where
  toEquiv := ((rescaleEquiv (q ^ n)).toLinearEquiv.trans (E n)).toEquiv
  map_add' := map_add ((rescaleEquiv (q ^ n)).toLinearEquiv.trans (E n))
  map_smul' p r := by
    apply Subtype.ext
    change (E n (rescaleEquiv (q ^ n) (p * r)) : A) =
      (E n (rescaleEquiv (q ^ n) r) : A) * (inc) p
    rw [coe_projectionLaurentEquiv, coe_projectionLaurentEquiv, rescaleEquiv_apply,
      rescaleEquiv_apply,
      ← mul_laurentEval_of_mem_projectionGrade o h q (zpow_F_mem_projectionGrade o h q hw n),
      ← mul_laurentEval_of_mem_projectionGrade o h q (zpow_F_mem_projectionGrade o h q hw n),
      mul_comm p r, map_mul, mul_assoc]

local notation "eL" => projectionLeftEquiv o h q hw
local notation "eD" => projectionRightEquiv o h q hw

theorem coe_projectionLeftEquiv_eq_projectionLaurentEquiv (n : ℤ) (p : R[T;T⁻¹]) :
    (eL n p : A) = (E n p : A) := by rfl

theorem coe_projectionRightEquiv_eq_projectionLaurentEquiv_rescaleEquiv (n : ℤ) (p : R[T;T⁻¹]) :
    (eD n p : A) = E n (rescaleEquiv (q ^ n) p) := by rfl

@[simp] theorem coe_projectionLeftEquiv (n : ℤ) (p : R[T;T⁻¹]) :
    (eL n p : A) = (inc) p * ↑((Y) ^ n) := by
  rw [coe_projectionLeftEquiv_eq_projectionLaurentEquiv, coe_projectionLaurentEquiv]

@[simp] theorem coe_projectionRightEquiv (n : ℤ) (p : R[T;T⁻¹]) :
    (eD n p : A) = (↑((Y) ^ n) : A) * (inc) p := by
  rw [mul_laurentEval_of_mem_projectionGrade o h q (zpow_F_mem_projectionGrade o h q hw n),
    ← rescaleEquiv_apply]
  rw [coe_projectionRightEquiv_eq_projectionLaurentEquiv_rescaleEquiv, coe_projectionLaurentEquiv]

/-- The left coordinates in degree zero are independent of the chosen complement. -/
theorem projectionLeftEquiv_zero_eq {w' : N} (hw' : x w' = 1) :
    eL 0 = projectionLeftEquiv o h q hw' 0 := by
  refine LinearEquiv.ext fun p ↦ Subtype.ext ?_
  simp

/-- The right coordinates in degree zero are independent of the chosen complement. -/
theorem projectionRightEquiv_zero_eq {w' : N} (hw' : x w' = 1) :
    eD 0 = projectionRightEquiv o h q hw' 0 := by
  refine LinearEquiv.ext fun p ↦ Subtype.ext ?_
  simp

@[simp] theorem laurentEval_projectionLeftEquiv_symm {n : ℤ} (a : L n) :
    (inc) ((eL n).symm a) = (a : A) * ↑((Y) ^ (-n)) :=
  laurentEval_projectionLaurentEquiv_symm o h q hw a

@[simp] theorem laurentEval_projectionRightEquiv_symm {n : ℤ} (a : D n) :
    (inc) ((eD n).symm a) = (↑((Y) ^ (-n)) : A) * a := by
  obtain ⟨p, rfl⟩ := (eD n).surjective a
  rw [LinearEquiv.symm_apply_apply, coe_projectionRightEquiv, zpow_neg,
    ← mul_assoc, Units.inv_mul, one_mul]

end Orientation
