/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Laurent
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Units

/-! # The degree-zero algebra of a primitive projection -/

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
local notation "Z₀" => SetLike.GradeZero.subalgebra (G)

/-- The normalized variable as a unit in the degree-zero algebra. -/
def projectionXZero : (G 0)ˣ where
  val := ⟨X, projectionX_mem_projectionGrade o h q x⟩
  inv := ⟨↑(X)⁻¹, by simpa only [neg_zero] using
    (X).val_inv_mem_graded (projectionX_mem_projectionGrade o h q x)⟩
  val_inv := Subtype.ext (Units.mul_inv _)
  inv_val := Subtype.ext (Units.inv_mul _)

@[simp] theorem coe_projectionXZero :
    ((projectionXZero o h q x : G 0) : A) = ↑(X) := by rfl

@[simp] theorem coe_inv_projectionXZero :
    (((projectionXZero o h q x)⁻¹ : (G 0)ˣ) : G 0).val = (↑(X)⁻¹ : A) := by rfl

@[simp] theorem coe_zpow_projectionXZero (k : ℤ) :
    ((↑((projectionXZero o h q x) ^ k) : G 0) : A) = ↑((X) ^ k) := by
  let f := Units.map (Z₀).val.toMonoidHom
  have he : f (projectionXZero o h q x) = X := Units.ext rfl
  exact congrArg Units.val ((map_zpow f _ k).trans (congrArg (· ^ k) he))

/-- Laurent evaluation takes values in degree zero. -/
theorem laurentEval_projectionX_mem_projectionGrade (p : R[T;T⁻¹]) : (inc) p ∈ G 0 := by
  let f := laurentEval (R := R) (projectionXZero o h q x)
  have e : (inc) = (Z₀).val.comp f := by
    symm
    apply laurentEval_unique
    exact congrArg (Z₀).val (laurentEval_T_one (projectionXZero o h q x))
  rw [e]
  exact (f p).property

variable {x}

/-- For a primitive projection the Laurent algebra is the entire degree-zero
algebra. The isomorphism sends the variable to the normalized character. -/
def projectionGradeZeroEquiv (hx : IsPrimitive x) : R[T;T⁻¹] ≃ₐ[R] G 0 := by
  refine AlgEquiv.ofBijective ((inc).codRestrict (Z₀)
    (laurentEval_projectionX_mem_projectionGrade o h q x)) ?_
  suffices ∀ b : G 0, ∃! p, (inc) p = (b : A) by
    rw [Function.bijective_iff_existsUnique]
    intro b
    exact (existsUnique_congr (fun _ ↦ Subtype.ext_iff)).mpr (this b)
  exact fun b ↦ (mem_projectionGrade_zero_iff o h q hx b).mp b.property

variable (hx : IsPrimitive x)

@[simp] theorem coe_projectionGradeZeroEquiv (p : R[T;T⁻¹]) :
    (projectionGradeZeroEquiv o h q hx p : A) = (inc) p := by rfl

local notation "E" => projectionGradeZeroEquiv o h q hx
local notation "X₀" => projectionXZero o h q x

@[simp] theorem projectionGradeZeroEquiv_T (k : ℤ) :
    E (T k) = ↑((X₀) ^ k) :=
  AlgHom.apply_laurentPolynomial_T_of_apply_T_one (φ := (E).toAlgHom) (u := X₀)
    (Subtype.ext (laurentEval_T_one (X))) k

@[simp] theorem projectionGradeZeroEquiv_symm_coe_zpow_projectionXZero (k : ℤ) :
    (E).symm ↑((X₀) ^ k) = T k :=
  (AlgEquiv.symm_apply_eq _).mpr (projectionGradeZeroEquiv_T o h q hx k).symm

@[simp] theorem projectionGradeZeroEquiv_symm_projectionXZero :
    (E).symm ↑(X₀) = T 1 := by
  simpa only [zpow_one] using projectionGradeZeroEquiv_symm_coe_zpow_projectionXZero o h q hx 1

@[simp] theorem projectionGradeZeroEquiv_symm_coe_inv_projectionXZero :
    (E).symm ↑((X₀)⁻¹) = T (-1) := by
  simpa only [zpow_neg_one] using
    projectionGradeZeroEquiv_symm_coe_zpow_projectionXZero o h q hx (-1)

/-- The chart in degree zero agrees with the canonical algebra coordinates. -/
theorem projectionLaurentEquiv_zero {w : N} (hw : x w = 1) (p : R[T;T⁻¹]) :
    projectionLaurentEquiv o h q hw 0 p = E p := by
  apply Subtype.ext
  rw [coe_projectionLaurentEquiv, coe_projectionGradeZeroEquiv, zpow_zero,
    Units.val_one, mul_one]

@[simp] theorem laurentEval_projectionGradeZeroEquiv_symm (a : G 0) :
    (inc) ((projectionGradeZeroEquiv o h q hx).symm a) = (a : A) := by
  rw [← coe_projectionGradeZeroEquiv o h q hx, AlgEquiv.apply_symm_apply]

end Orientation
